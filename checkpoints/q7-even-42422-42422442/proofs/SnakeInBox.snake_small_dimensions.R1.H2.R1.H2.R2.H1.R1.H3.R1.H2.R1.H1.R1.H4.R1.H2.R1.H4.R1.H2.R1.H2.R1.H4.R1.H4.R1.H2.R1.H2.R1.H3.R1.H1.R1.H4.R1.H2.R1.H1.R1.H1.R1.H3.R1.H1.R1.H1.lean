import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641602578033813061672) (lf 57349) (lf 57349)) (node (lf 61026184060943) (lf 11007123492) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810635) (lf 972886377069330500) (lf 1810635) (lf 1810635)) (lf 9445872513900345131196)) (node (node (lf 1155085) (lf 7822320301741961707564) (lf 1155085) (lf 1155085)) (node (lf 1107986125593821334) (lf 1130534361642156102) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6778560549) (lf 3227943)) (node (node (lf 963870385950048390) (lf 116561655005256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940565910847266820) (lf 108860778528776) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 68726792429645) (lf 3449251)) (node (node (lf 127005875314855) (lf 1044920335097200652) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734814781461) (lf 108861718052886) (lf 46734814781461) (lf 46734814781461)) (lf 7986913395) (lf 116561118134336))) (node (node (node (lf 2483134469) (lf 9371729708147047514152) (lf 2483134469) (lf 2483134469)) (node (lf 62125695688749) (lf 891803996086911014) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832804045) (lf 135253218738246) (lf 14832804045) (lf 14832804045)) (lf 141304359002337)) (node (node (lf 10671480971) (lf 7896026214343152943150) (lf 10671480971) (lf 10671480971)) (node (lf 1548443) (lf 16846323828) (lf 1548443) (lf 1548443)) (lf 7986798631) (lf 3178821)) (node (node (lf 1302683) (lf 9372026971011221946454) (lf 1302683) (lf 1302683)) (node (lf 40136939708425) (lf 9395634188) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590605) (lf 94568603549726)) (node (node (lf 2751782921) (lf 16845488142) (lf 2751782921) (lf 2751782921)) (node (lf 1098999269854716052) (lf 1044925280483147812) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 139104664461525) (lf 138552693194836))) (node (node (node (lf 2617368583) (lf 7527172394363048755240) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 16844881968) (lf 16308953267) (lf 16308953267)) (node (lf 17114587351) (lf 135255768875116) (lf 17114587351) (lf 17114587351)) (lf 3293443)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 1130537662458789992) (lf 8389107757) (lf 8389107757)) (lf 13282160193960349040680) (lf 3359067)) (node (node (lf 15033958558) (lf 85221278351368) (lf 15033958558) (lf 15033958558)) (node (lf 1044953874296258696) (lf 972855590743572494) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 8523735087) (lf 131952670539816)) (node (node (lf 128104447385737) (lf 1130522263658627092) (lf 128104447385737) (lf 128104447385737)) (node (lf 135804250415255) (lf 140748628820006) (lf 135804250415255) (lf 135804250415255)) (lf 13798700558169410289718) (lf 7084306415907579953182))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 138003205521476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892581) (lf 3277079)) (node (node (lf 3691241495) (lf 116560447045686) (lf 3691241495) (lf 3691241495)) (node (lf 12953575599) (lf 8560027915313891016712) (lf 12953575599) (lf 12953575599)) (lf 1080992019110232232) (lf 3178857)) (node (node (lf 810742502202318980) (lf 1130538755527983112) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1062970472097464460) (lf 9932505108) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129856946281) (lf 105564793733166)) (node (node (lf 59926672416805) (lf 1044920335768289302) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510288981) (lf 13288128560) (lf 6510288981) (lf 6510288981)) (lf 1040507) (lf 6715425577628246376478)))) (node (node (node (node (lf 1106053) (lf 7822194198753371848744) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 1130522264732368932) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827019) (lf 15838576708) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 13758472331) (lf 9371864818334892130348) (lf 13758472331) (lf 13758472331)) (node (lf 532535) (lf 1130538759688732742) (lf 532535) (lf 532535)) (lf 16443613413) (lf 3391789)) (node (node (lf 188437) (lf 116561923440716) (lf 188437) (lf 188437)) (node (lf 12027736550504451858438) (lf 129751499767816) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 139104396091627) (lf 3391869)) (node (node (lf 1035927981531660455) (lf 1098963530625744908) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12544308436063486623764) (lf 130851950936086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577880275) (lf 1572928))) (node (node (node (lf 9463472261) (lf 7822230227550390878248) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 972868789379727398) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510338135) (lf 127557845188696) (lf 6510338135) (lf 6510338135)) (lf 141304224686305)) (node (node (lf 11745353871) (lf 9371765740242601426990) (lf 11745353871) (lf 11745353871)) (node (lf 1564827) (lf 2097403) (lf 1564827) (lf 1564827)) (lf 15638257863) (lf 3342661)) (node (node (lf 10551816850382935736334) (lf 138554572243056) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57730333745221) (lf 127552744914956) (lf 57730333745221) (lf 57730333745221)) (lf 9298240007368016167116) (lf 117658348077086)) (node (node (lf 26940786647049) (lf 1130534357884059662) (lf 26940786647049) (lf 26940786647049)) (node (lf 65426915254295) (lf 118758262374436) (lf 65426915254295) (lf 65426915254295)) (lf 1135041812513980628) (lf 138552827412566))) (node (node (node (lf 4765048839) (lf 8855337967672552390696) (lf 4765048839) (lf 4765048839)) (node (lf 7852171301) (lf 2056240) (lf 7852171301) (lf 7852171301)) (node (lf 193520556818520) (lf 1153055659521900632) (lf 193520556818520) (lf 193520556818520)) (lf 3482023)) (node (node (lf 1220629) (lf 7527136372163099492404) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 1130537662727225452) (lf 12685058221) (lf 12685058221)) (lf 13282160193960214593576) (lf 3539291)) (node (node (lf 10773348923201055662084) (lf 1130512367248523272) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 15772262603) (lf 118756785979406) (lf 15772262603) (lf 15772262603)) (lf 140203907735783) (lf 95669054717996)) (node (node (lf 127554691580040) (lf 738675561106538518) (lf 127554691580040) (lf 127554691580040)) (node (lf 135804116066455) (lf 127554489745446) (lf 135804116066455) (lf 135804116066455)) (lf 140204310323415) (lf 9297915704756752678942))) (node (node (node (lf 11342520453) (lf 139649252048936) (lf 11342520453) (lf 11342520453)) (node (lf 7986405415) (lf 130852286480452) (lf 7986405415) (lf 7986405415)) (lf 1990887) (lf 3440927)) (node (node (lf 47832447049751) (lf 9371909859828724056118) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 8560036922513145774088) (lf 17114325175) (lf 17114325175)) (lf 16040960235) (lf 3342697)) (node (node (lf 1026919682631049348) (lf 698140415009931276) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1504253957554880526) (lf 118757188632596) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 1657386792662171696) (lf 139649654702126)) (node (node (lf 90673421238059478307651596) (lf 1130537656955863062) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311441764553) (lf 15570108464) (lf 119311441764553) (lf 119311441764553)) (lf 2089211) (lf 100066161770526)))) (node (node (node (node (lf 1204359) (lf 9297933724652820332584) (lf 1204359) (lf 1204359)) (node (lf 855780147877691534) (lf 1071946881670430756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2056403) (lf 2097220) (lf 2056403) (lf 2056403)) (lf 141304358953199)) (node (node (lf 13758734477) (lf 9298122878036193493036) (lf 13758734477) (lf 13758734477)) (node (lf 532521) (lf 14496522328) (lf 532521) (lf 532521)) (lf 7449944167) (lf 3244337)) (node (node (lf 729111) (lf 117661971955796) (lf 729111) (lf 729111)) (node (lf 126458200129735) (lf 17180983304) (lf 126458200129735) (lf 126458200129735)) (lf 139104127639725) (lf 3506557)) (node (node (lf 1384489) (lf 738675560569667598) (lf 1384489) (lf 1384489)) (node (lf 121510599237781) (lf 1153052356557783062) (lf 121510599237781) (lf 121510599237781)) (lf 2007157) (lf 117661435084876))) (node (node (node (lf 11074117765) (lf 7084369471799921393704) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681343016) (lf 1130533259983028262) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 778327) (lf 135254426697816) (lf 778327) (lf 778327)) (lf 1157564759124345024)) (node (node (lf 9597722761) (lf 7822320302841473335342) (lf 9597722761) (lf 9597722761)) (node (lf 2056371) (lf 1130534362850115672) (lf 2056371) (lf 2056371)) (lf 16040911015) (lf 3342663)) (node (node (lf 10671546511) (lf 698134917183275016) (lf 10671546511) (lf 10671546511)) (node (lf 128107668906183) (lf 81373390077966) (lf 128107668906183) (lf 128107668906183)) (lf 9298226494919463764140) (lf 139648580960286)) (node (node (lf 57727112224777) (lf 85222083657748) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215052822) (lf 134151425392676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9298262528114529304756) (lf 138554572243056))) (node (node (node (lf 13355786375) (lf 7822338313941447966760) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 138004279394352) (lf 134702322573461) (lf 134702322573461)) (lf 17248821471) (lf 3227913)) (node (node (lf 98966046916740) (lf 117659824472116) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592287) (lf 666607514862911496) (lf 4362592287) (lf 4362592287)) (lf 132506789388489) (lf 3440993)) (node (node (lf 95119098552453) (lf 1044920334828765192) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 17181032462) (lf 1679437) (lf 1679437)) (lf 140203773452463) (lf 116559775957036)) (node (node (lf 11611234443) (lf 137998776008726) (lf 11611234443) (lf 11611234443)) (node (lf 9076770979996205891734) (lf 8560262118987189125158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1144050111280365782) (lf 7084324430306089467934))) (node (node (node (lf 1138699) (lf 9297942734051098345516) (lf 1138699) (lf 1138699)) (node (lf 135801968418983) (lf 17181139012) (lf 135801968418983) (lf 135801968418983)) (lf 7315726437) (lf 3178789)) (node (node (lf 118209782145171) (lf 7896161332227578953792) (lf 118209782145171) (lf 118209782145171)) (node (lf 9371810785588483047582) (lf 9127198728) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15772246187) (lf 3342703)) (node (node (lf 10847144912193109426215) (lf 85221546786828) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14430150867) (lf 135249863294996) (lf 14430150867) (lf 14430150867)) (lf 141303419363565) (lf 139650057355316)) (node (node (lf 846771849111306380) (lf 1130494776941264932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123159866687700) (lf 16509747248) (lf 123159866687700) (lf 123159866687700)) (lf 14020088513050675347516) (lf 9371846796239801221150)))) (node (node (node (node (lf 872488965) (lf 7379481348182792060968) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 91269867372582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956932425629850) (lf 127556637229126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099733975230)) (node (node (lf 2080497675) (lf 7084360467899201519662) (lf 2080497675) (lf 2080497675)) (node (lf 516123) (lf 15838961772) (lf 516123) (lf 516123)) (lf 7986864231) (lf 3408193)) (node (node (lf 729097) (lf 138552693194836) (lf 729097) (lf 729097)) (node (lf 126458200121478) (lf 78074720927756) (lf 126458200121478) (lf 126458200121478)) (lf 132507057823917) (lf 3408255)) (node (node (lf 57727112241189) (lf 137998239301646) (lf 57727112241189) (lf 57727112241189)) (node (lf 990910679573217428) (lf 8560036937906308562980) (lf 990910679573217428) (lf 990910679573217428)) (lf 13724904574675183108148) (lf 139651667968076))) (node (node (node (lf 1543577607) (lf 9371765736944066543656) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 1107976778201088038) (lf 12282405043) (lf 12282405043)) (node (lf 778271) (lf 135255500439656) (lf 778271) (lf 778271)) (lf 3162371)) (node (node (lf 9530605704) (lf 116559910174766) (lf 9530605704) (lf 9530605704)) (node (lf 9224227824150015983770) (lf 140754334449752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 9076870068535266164902) (lf 3457359)) (node (node (lf 1581215) (lf 738675560167014408) (lf 1581215) (lf 1581215)) (node (lf 127557845983430) (lf 91268994875406) (lf 127557845983430) (lf 127557845983430)) (lf 69826572574767) (lf 105564391079976)) (node (node (lf 7046766601) (lf 1130512368053829652) (lf 7046766601) (lf 7046766601)) (node (lf 122610110881991) (lf 1153049058962374692) (lf 122610110881991) (lf 122610110881991)) (lf 65428660084791) (lf 6346436652957855711262))) (node (node (node (lf 11208417415) (lf 116559507521576) (lf 11208417415) (lf 11208417415)) (node (lf 846776247694688404) (lf 108862053597252) (lf 846776247694688404) (lf 846776247694688404)) (lf 1153045214564942040) (lf 3244301)) (node (node (lf 116560313360516) (lf 105565330604086) (lf 116560313360516) (lf 116560313360516)) (node (lf 4228243487) (lf 82472499068936) (lf 4228243487) (lf 4228243487)) (lf 1080992019110461640) (lf 3539297)) (node (node (lf 99517413499013) (lf 1130534357481406472) (lf 99517413499013) (lf 99517413499013)) (node (lf 129757137707210) (lf 82473304375316) (lf 129757137707210) (lf 129757137707210)) (lf 1144046262788374702) (lf 1409068)) (node (node (lf 15771984011) (lf 1130512368188047382) (lf 15771984011) (lf 15771984011)) (node (lf 5973401685) (lf 108856349327408) (lf 5973401685) (lf 5973401685)) (lf 1144050110474928310) (lf 7895990176750040891422))) (node (node (node (lf 11476787339) (lf 100067101294636) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 1044943975603830854) (lf 135801968320663) (lf 135801968320663)) (lf 7315693637) (lf 3309861)) (node (node (lf 118209782145159) (lf 9372026958916594040896) (lf 118209782145159) (lf 118209782145159)) (node (lf 46734412161093) (lf 891787497708224520) (lf 46734412161093) (lf 46734412161093)) (lf 68726792478765) (lf 3162487)) (node (node (lf 100617059377319) (lf 891797947766325260) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430134419) (lf 10066722838) (lf 14430134419) (lf 14430134419)) (lf 140753663541484) (lf 117659958689846)) (node (node (lf 1062952877763625100) (lf 137999715696676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 778323) (lf 140751984590896) (lf 778323) (lf 778323)) (lf 141304224653533) (lf 131951999451166))))) (node (node (node (node (node (lf 90119) (lf 7084324435803647606824) (lf 90119) (lf 90119)) (node (lf 61026049777679) (lf 11006861348) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056413) (lf 1044943972181000260) (lf 2056413) (lf 2056413)) (lf 9445872513900345000124)) (node (node (lf 1206988890263601156) (lf 109962706092076) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1107989974220062870) (lf 1098987171132375110) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15906709733) (lf 3260711)) (node (node (lf 963870386419851398) (lf 117661166649416) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11953940565911115702276) (lf 7969885227341442498568) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 68726792233005) (lf 3187075)) (node (node (lf 100617059360903) (lf 1062934733606715404) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327403610181) (lf 118757322850326) (lf 64327403610181) (lf 64327403610181)) (lf 16577896691) (lf 117660629778496))) (node (node (node (lf 4630618117) (lf 6715425583125804515368) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622121) (lf 1130512369261789222) (lf 35737416622121) (lf 35737416622121)) (node (lf 16980353237) (lf 17181491270) (lf 16980353237) (lf 16980353237)) (lf 141304359002305)) (node (node (lf 11745222795) (lf 8855256906177794457646) (lf 11745222795) (lf 11745222795)) (node (lf 2056381) (lf 16510050422) (lf 2056381) (lf 2056381)) (lf 6912794663) (lf 3195205)) (node (node (lf 1269907) (lf 138552827412566) (lf 1269907) (lf 1269907)) (node (lf 57730333745223) (lf 9395798028) (lf 57730333745223) (lf 57730333745223)) (lf 139104127590573) (lf 98966650126366)) (node (node (lf 7046766631) (lf 972862741193359374) (lf 7046766631) (lf 7046766631)) (node (lf 1761367) (lf 140748494602276) (lf 1761367) (lf 1761367)) (lf 139104664461493) (lf 139652204838996))) (node (node (node (lf 4764852231) (lf 7822320299542938452008) (lf 4764852231) (lf 4764852231)) (node (lf 1089971177462849682) (lf 108862053597232) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14967038111) (lf 17181802604) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 12013723795) (lf 139649654702126) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 1108013062084804712) (lf 12953559221) (lf 12953559221)) (lf 108807456308923179341512744) (lf 3391835)) (node (node (lf 1351717) (lf 137997836484616) (lf 1351717) (lf 1351717)) (node (lf 127557845983368) (lf 140747018207246) (lf 127557845983368) (lf 127557845983368)) (lf 110621361578709332567834670) (lf 1376296)) (node (node (lf 92919873962120) (lf 1130531059751780372) (lf 92919873962120) (lf 92919873962120)) (node (lf 118211661586583) (lf 11140628518) (lf 118211661586583) (lf 118211661586583)) (lf 140204310421719) (lf 7379454321087469649950))) (node (node (node (lf 9740205152082650513412) (lf 131952670539816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098981675319459988) (lf 127553751547972) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1925349) (lf 3424537)) (node (node (lf 5838725143) (lf 9371900852629469298742) (lf 5838725143) (lf 5838725143)) (node (lf 17114341567) (lf 1153011673687425032) (lf 17114341567) (lf 17114341567)) (lf 1080992018976014504) (lf 3211625)) (node (node (lf 1026919682631073957) (lf 140747891343368) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 129757137707148) (lf 972858889278455828) (lf 129757137707148) (lf 129757137707148)) (lf 62129856946225) (lf 117659421818926)) (node (node (lf 59926672416781) (lf 1130531059885998102) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973385289) (lf 972886377069330480) (lf 5973385289) (lf 5973385289)) (lf 1007731) (lf 7084360459103108497438)))) (node (node (node (node (lf 1138821) (lf 7895981175048344272936) (lf 1138821) (lf 1138821)) (node (lf 131404458746023) (lf 1044925283906158628) (lf 131404458746023) (lf 131404458746023)) (node (lf 2056415) (lf 15972810820) (lf 2056415) (lf 2056415)) (lf 14093884496544902529118)) (node (node (lf 112711552835723) (lf 7896161321232462676012) (lf 112711552835723) (lf 112711552835723)) (node (lf 450601) (lf 140750777180230) (lf 450601) (lf 450601)) (lf 15906676901) (lf 3359023)) (node (node (lf 5972877333) (lf 9298113888429124780108) (lf 5972877333) (lf 5972877333)) (node (lf 127008023060679) (lf 130851011411976) (lf 127008023060679) (lf 127008023060679)) (lf 132507057873101) (lf 3416479)) (node (node (lf 1035923583082487942) (lf 1107970729880502284) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134704738771155) (lf 135249997512726) (lf 134704738771155) (lf 134704738771155)) (lf 16577880243) (lf 138551351017536))) (node (node (node (lf 10000343173) (lf 7896017203845363302440) (lf 10000343173) (lf 10000343173)) (node (lf 62125695672361) (lf 1130522264866586662) (lf 62125695672361) (lf 62125695672361)) (node (lf 794719) (lf 129756868477016) (lf 794719) (lf 794719)) (lf 141304224686273)) (node (node (lf 96217938911371) (lf 8855301942174068244526) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056383) (lf 1130531064315183192) (lf 2056383) (lf 2056383)) (lf 15638257831) (lf 3162439)) (node (node (lf 10551960965571011592206) (lf 139654083887216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933166948361) (lf 129751768203276) (lf 48933166948361) (lf 48933166948361)) (lf 9298240007368016167084) (lf 131951999451166)) (node (node (lf 57727649128485) (lf 1130538755930636302) (lf 57727649128485) (lf 57727649128485)) (node (lf 65426781003847) (lf 127554355527716) (lf 65426781003847) (lf 65426781003847)) (lf 1135041812513980596) (lf 1835104))) (node (node (node (lf 9597689991) (lf 109962437656616) (lf 9597689991) (lf 9597689991)) (node (lf 7852171285) (lf 118757658394672) (lf 7852171285) (lf 7852171285)) (node (lf 23623114846) (lf 1153056759033544792) (lf 23623114846) (lf 23623114846)) (lf 3547567)) (node (node (lf 5704687637) (lf 105565196386356) (lf 5704687637) (lf 5704687637)) (node (lf 16980091061) (lf 140753864188020) (lf 16980091061) (lf 16980091061)) (lf 132506789404873) (lf 3318163)) (node (node (lf 10773348927599102173188) (lf 10402988040) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13758980235) (lf 127552879132686) (lf 13758980235) (lf 13758980235)) (lf 132507192058031) (lf 100067101294636)) (node (node (lf 127554691563656) (lf 747682760361295894) (lf 127554691563656) (lf 127554691563656)) (node (lf 9076798002144061571270) (lf 129753513033766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310323383) (lf 9371702681051725103134))) (node (node (node (lf 13490004101) (lf 7527055302971760164908) (lf 13490004101) (lf 13490004101)) (node (lf 7986405399) (lf 138004682096708) (lf 7986405399) (lf 7986405399)) (lf 1990891) (lf 3473695)) (node (node (lf 84023517546408279781031942) (lf 131953610063926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226783) (lf 1153012773199069192) (lf 12819226783) (lf 12819226783)) (lf 15906726091) (lf 3195245)) (node (node (lf 1368103) (lf 738675560435449868) (lf 1368103) (lf 1368103)) (node (lf 1504262754990112782) (lf 127553281785876) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 1657386792662138928) (lf 105565196386356)) (node (node (lf 130303739125925) (lf 1107970730551590934) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709622509769) (lf 15838576688) (lf 123709622509769) (lf 123709622509769)) (lf 2056435) (lf 9297978755151535980574)))) (node (node (node (node (lf 1204363) (lf 6641611585233067819048) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 1130534359360454692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728667) (lf 1044953867785797700) (lf 1728667) (lf 1728667)) (lf 141304358887647)) (node (node (lf 112711552835717) (lf 131952938975276) (lf 112711552835717) (lf 112711552835717)) (node (lf 516157) (lf 16846094424) (lf 516157) (lf 516157)) (lf 7986815079) (lf 3309873)) (node (node (lf 172041) (lf 9298122900026426048596) (lf 172041) (lf 172041)) (node (lf 117661167575174) (lf 8560262102494514708488) (lf 117661167575174) (lf 117661167575174)) (lf 130307900154029) (lf 3539325)) (node (node (lf 26940786663461) (lf 747682759824424974) (lf 26940786663461) (lf 26940786663461)) (node (lf 134704738771093) (lf 747687701318516772) (lf 134704738771093) (lf 134704738771093)) (lf 68727329415253) (lf 123158993305676))) (node (node (node (lf 11074183301) (lf 7379517376979811090472) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645491191848) (lf 1071947981182058534) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8523604055) (lf 17181638744) (lf 8523604055) (lf 8523604055)) (lf 1157564759124213952)) (node (node (lf 1171597) (lf 8855337970971087274030) (lf 1171597) (lf 1171597)) (node (lf 1400987) (lf 1130537661385048152) (lf 1400987) (lf 1400987)) (lf 16577781959) (lf 3457357)) (node (node (lf 12819095703) (lf 1130481580922486792) (lf 12819095703) (lf 12819095703)) (node (lf 119310502125705) (lf 8781316789903305113614) (lf 119310502125705) (lf 119310502125705)) (lf 9298240007367613317292) (lf 94569274638376)) (node (node (lf 3288670217) (lf 85222083821588) (lf 3288670217) (lf 3288670217)) (node (lf 119311441748167) (lf 135250937036836) (lf 119311441748167) (lf 119311441748167)) (lf 1135041811574325428) (lf 2064508))) (node (node (node (lf 10134610055) (lf 112161460944936) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 129752774836272) (lf 103915996881045) (lf 103915996881045)) (lf 15101305049) (lf 3293449)) (node (node (lf 116558232961156) (lf 131953475846196) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523358271) (lf 81372987424776) (lf 8523358271) (lf 8523358271)) (lf 132506789388457) (lf 3473761)) (node (node (lf 99517145063557) (lf 1130531058946473992) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551661581) (lf 8781623034677966864398) (lf 59928551661581) (lf 59928551661581)) (lf 1144046262788374758) (lf 117659287601196)) (node (node (lf 15772000427) (lf 85222218039318) (lf 15772000427) (lf 15772000427)) (node (lf 9076798002144061472918) (lf 8781623047872106397734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1144050111280365750) (lf 94568603549726))) (node (node (node (lf 1006739467) (lf 8855247897879028072492) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418967) (lf 13288824902) (lf 135801968418967) (lf 135801968418967)) (lf 7852597349) (lf 3195173)) (node (node (lf 100615985488007) (lf 116561118134336) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 972852292208689160) (lf 1581121) (lf 1581121)) (lf 9224444023324234301610) (lf 3457393)) (node (node (lf 10847144907794660253702) (lf 137998104920076) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16309199059) (lf 17181081620) (lf 16309199059) (lf 16309199059)) (lf 141303419363561) (lf 105565330604086)) (node (node (lf 1062952877763674276) (lf 90170355744804) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311374647496) (lf 2097200) (lf 119311374647496) (lf 119311374647496)) (lf 1711436586065756220) (lf 116558836432926)))) (node (node (node (node (lf 2483101701) (lf 7895990182247599030312) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 137999849750566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101305045) (lf 129755660517446) (lf 15101305045) (lf 15101305045)) (lf 9445881521099197104318)) (node (node (lf 3154239495) (lf 98967723868206) (lf 3154239495) (lf 3154239495)) (node (lf 1564861) (lf 16846258284) (lf 1564861) (lf 1564861)) (lf 7449927751) (lf 3506497)) (node (node (lf 1261056275651919880) (lf 139652204838996) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1646665) (lf 81373255860236) (lf 1646665) (lf 1646665)) (lf 139104396091597) (lf 3473791)) (node (node (lf 3288670247) (lf 891797947900542990) (lf 3288670247) (lf 3288670247)) (node (lf 9003002018649834406036) (lf 1153012775078117412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576213) (lf 117661971955796))) (node (node (node (lf 2617319431) (lf 7379562412976084877352) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 1130538757541249062) (lf 12148170899) (lf 12148170899)) (node (lf 8523603999) (lf 17181769832) (lf 8523603999) (lf 8523603999)) (lf 3187075)) (node (node (lf 1204243) (lf 8855401021365870575662) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 1130533264412213352) (lf 4362575917) (lf 4362575917)) (lf 1908841) (lf 3424597)) (node (node (lf 1843359) (lf 1130493675550572552) (lf 1843359) (lf 1843359)) (node (lf 118760746303624) (lf 7969741115451901263886) (lf 118760746303624) (lf 118760746303624)) (lf 7584210991) (lf 109962437656616)) (node (node (lf 92919941079177) (lf 10403086356) (lf 92919941079177) (lf 92919941079177)) (node (lf 135804653084887) (lf 11140464678) (lf 135804653084887) (lf 135804653084887)) (lf 69826975162455) (lf 6420223629252828135454))) (node (node (node (lf 13355901063) (lf 9298113868637915480104) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675319574692) (lf 138001997414468) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 843877) (lf 3162383)) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 7969669054559328321544) (lf 8523341871) (lf 8523341871)) (lf 1080992019110461608) (lf 3162467)) (node (node (lf 125906229502117) (lf 1098963530357309448) (lf 125906229502117) (lf 125906229502117)) (node (lf 120960038027404) (lf 7969669061156398088212) (lf 120960038027404) (lf 120960038027404)) (lf 1144046262788341934) (lf 138550008840236)) (node (node (lf 1053937981860438154) (lf 10403102742) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6510288983) (lf 557104) (lf 6510288983) (lf 6510288983)) (lf 9372058511608756486326) (lf 8855220868584682405918))) (node (node (node (lf 13624270987) (lf 7527136367765052981292) (lf 13624270987) (lf 13624270987)) (node (lf 855784546461073558) (lf 1130531063107223622) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315693605) (lf 3326245)) (node (node (lf 819742003734659206) (lf 138551351017536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953940565911115726917) (lf 9127362568) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 68727060930637) (lf 3252619)) (node (node (lf 96218610196615) (lf 10403020812) (lf 96218610196615) (lf 96218610196615)) (node (lf 16309182611) (lf 972859988790083606) (lf 16309182611) (lf 16309182611)) (lf 140753663541480) (lf 1490998)) (node (node (lf 1433647) (lf 891802896575283236) (lf 1433647) (lf 1433647)) (node (lf 12765696389844098957338) (lf 140753058463792) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 141304224653501) (lf 9372026940224896368670))))) (node (node (node (node (node (lf 155659) (lf 7379472340983537303592) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169894) (lf 16845668388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1810587) (lf 14496235588) (lf 1810587) (lf 1810587)) (lf 9445872513899808129212)) (node (node (lf 9887797121270128132100) (lf 8855355984270085161004) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 1130537660177088582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443580645) (lf 3309863)) (node (node (lf 7896026205551422750854) (lf 9372026963314640552008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1630279) (lf 118756383326216) (lf 1630279) (lf 1630279)) (lf 110016824881924623630630956) (lf 3219847)) (node (node (lf 127005875364007) (lf 1130533258238197772) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972254741) (lf 127553416003606) (lf 48933972254741) (lf 48933972254741)) (lf 16443662547) (lf 123158187999296))) (node (node (node (lf 4630683653) (lf 7084360464600666636328) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688745) (lf 11141341222) (lf 62125695688745) (lf 62125695688745)) (node (lf 16980353229) (lf 8560262136579375169606) (lf 16980353229) (lf 16980353229)) (lf 141304358904033)) (node (node (lf 10671480967) (lf 100067235512366) (lf 10671480967) (lf 10671480967)) (node (lf 1564851) (lf 16846340214) (lf 1564851) (lf 1564851)) (lf 16040927463) (lf 3227973)) (node (node (lf 1269899) (lf 139652339056726) (lf 1269899) (lf 1269899)) (node (lf 48933166964745) (lf 108861046964236) (lf 48933166964745) (lf 48933166964745)) (lf 130307497500845) (lf 105563719991326)) (node (node (lf 57727112241161) (lf 1130531059349127182) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426915254343) (lf 11006410788) (lf 65426915254343) (lf 65426915254343)) (lf 139104664330421) (lf 131955757547606))) (node (node (node (lf 2617434119) (lf 7896107275837910876200) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 138001997414448) (lf 1482805) (lf 1482805)) (node (lf 17114587295) (lf 135255903092846) (lf 17114587295) (lf 17114587295)) (lf 3416479)) (node (node (lf 14161207443) (lf 7084369478396991160372) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 1130538761970434152) (lf 12953559213) (lf 12953559213)) (lf 13282128667113555558440) (lf 3440987)) (node (node (lf 29140078370853) (lf 85221278515208) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 9530015758) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 138549740404776)) (node (node (lf 127554691580068) (lf 1071941933398343700) (lf 127554691580068) (lf 127554691580068)) (node (lf 135804116164759) (lf 108862791794726) (lf 135804116164759) (lf 135804116164759)) (lf 140204310421687) (lf 8855193846986918133790))) (node (node (node (lf 11342520455) (lf 9298239969427482083368) (lf 11342520455) (lf 11342520455)) (node (lf 1499191) (lf 138004279394372) (lf 1499191) (lf 1499191)) (lf 1990885) (lf 3359007)) (node (node (lf 5838921751) (lf 8855401025763917086774) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 747672308155727880) (lf 12819292335) (lf 12819292335)) (lf 1925227) (lf 3228009)) (node (node (lf 1026915284316102788) (lf 698136016963354636) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7449665551) (lf 9932668948) (lf 7449665551) (lf 7449665551)) (lf 62129856913457) (lf 1425454)) (node (node (lf 59926403915789) (lf 1071941933532561430) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510288969) (lf 1044943972181000240) (lf 6510288969) (lf 6510288969)) (lf 1007723) (lf 7896017198347805163550)))) (node (node (node (node (lf 1204357) (lf 8855211866882985787432) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 1062939682415673380) (lf 131403384938639) (lf 131403384938639)) (node (lf 1826971) (lf 16375513156) (lf 1826971) (lf 1826971)) (lf 14093884496544902398014)) (node (node (lf 11610988677) (lf 116559775957036) (lf 11610988677) (lf 11610988677)) (node (lf 532533) (lf 14496235547) (lf 532533) (lf 532533)) (lf 16443547813) (lf 3178801)) (node (node (lf 188425) (lf 131955086458956) (lf 188425) (lf 188425)) (node (lf 118210990497927) (lf 134149546344456) (lf 118210990497927) (lf 118210990497927)) (lf 132507057873069) (lf 3441021)) (node (node (lf 1035927981128999046) (lf 698139315632504846) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119311307530389) (lf 17181098006) (lf 119311307530389) (lf 119311307530389)) (lf 16309182643) (lf 1638472))) (node (node (node (lf 11074084997) (lf 8855247895680004816936) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 1044926383417786406) (lf 62126769446957) (lf 62126769446957)) (node (lf 8523620447) (lf 130856380121176) (lf 8523620447) (lf 8523620447)) (lf 141304224555201)) (node (node (lf 96217938911367) (lf 105564793733166) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466539) (lf 1130533263338471512) (lf 1466539) (lf 1466539)) (lf 16577847527) (lf 3211591)) (node (node (lf 10551960982613777399830) (lf 137998641618964) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 17181016076) (lf 57729259970569) (lf 57729259970569)) (lf 8855504637150434525356) (lf 1294366)) (node (node (lf 2751766537) (lf 1130485979774369812) (lf 2751766537) (lf 2751766537)) (node (lf 65426780905495) (lf 129753378816036) (lf 65426780905495) (lf 65426780905495)) (lf 1135041812513849524) (lf 138553498501216))) (node (node (node (lf 10134560903) (lf 9298059825442386935848) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 138003205521456) (lf 99517816152213) (lf 99517816152213)) (lf 23623114840) (lf 3178761)) (node (node (lf 117110136283283) (lf 112162266251316) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 140754334695542) (lf 16980091053) (lf 16980091053)) (lf 132506789404841) (lf 3375457)) (node (node (lf 10773348927599370608644) (lf 16845438984) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15772246155) (lf 129751902421006) (lf 15772246155) (lf 15772246155)) (lf 140203907735727) (lf 105564659515436)) (node (node (lf 3154485291) (lf 1130494776001740822) (lf 3154485291) (lf 3154485291)) (node (lf 8191327264458147414166) (lf 130853024677926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310192311) (lf 6420241643651337650206))) (node (node (node (lf 13490266249) (lf 7895990184446622285868) (lf 13490266249) (lf 13490266249)) (node (lf 65424633159703) (lf 138005084799044) (lf 65424633159703) (lf 65424633159703)) (lf 133056612319460) (lf 3490079)) (node (node (lf 100615985488019) (lf 109964048269376) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 74771354484744) (lf 17114325167) (lf 17114325167)) (lf 15906726059) (lf 3244397)) (node (node (lf 30239724216359) (lf 1130493675819008012) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 129752305074196) (lf 1728595) (lf 1728595)) (lf 1657386792527921200) (lf 131953475846196)) (node (node (lf 130304812884133) (lf 1130538756467507222) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709622493385) (lf 15972810800) (lf 123709622493385) (lf 123709622493385)) (lf 2056427) (lf 105563719991326)))) (node (node (node (node (lf 80273610948740) (lf 6715398561528040243240) (lf 80273610948740) (lf 80273610948740)) (node (lf 1071952929991475342) (lf 1130537657895387172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056395) (lf 140753058463812) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)) (node (node (lf 918828891447050372) (lf 138550008840236) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499755) (lf 15570526312) (lf 499755) (lf 499755)) (lf 7047274567) (lf 3350935)) (node (node (lf 5972860937) (lf 9371909876321398472788) (lf 5972860937) (lf 5972860937)) (node (lf 126457260597382) (lf 1153040260990173192) (lf 126457260597382) (lf 126457260597382)) (lf 139104396091621) (lf 3359103)) (node (node (lf 2751782949) (lf 1130494775464869902) (lf 2751782949) (lf 2751782949)) (node (lf 134705007206549) (lf 91270471270436) (lf 134705007206549) (lf 134705007206549)) (lf 68727329415221) (lf 1671244))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795126824) (lf 1130534359494672422) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376054815) (lf 129757942218856) (lf 6376054815) (lf 6376054815)) (lf 1157564758318907584)) (node (node (lf 1171593) (lf 9371846805035894243374) (lf 1171593) (lf 1171593)) (node (lf 2056363) (lf 1130538760896692312) (lf 2056363) (lf 2056363)) (lf 16577781927) (lf 3490125)) (node (node (lf 14966579351) (lf 698139315229851656) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147913) (lf 82472901722126) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 98967321215016)) (node (node (lf 7046832169) (lf 137998641954836) (lf 7046832169) (lf 7046832169)) (node (lf 135804250415315) (lf 17181212708) (lf 135804250415315) (lf 135804250415315)) (lf 2023543) (lf 2080894))) (node (node (node (lf 11208351879) (lf 9298077839840896450600) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460757) (lf 138004547862576) (lf 134702859460757) (lf 134702859460757)) (lf 17248821469) (lf 3326217)) (node (node (lf 116560313360530) (lf 138550545711156) (lf 116560313360530) (lf 116560313360530)) (node (lf 4228309023) (lf 7969660047360073564168) (lf 4228309023) (lf 4228309023)) (lf 128108474212521) (lf 3490145)) (node (node (lf 125906229469349) (lf 1130533257969762312) (lf 125906229469349) (lf 125906229469349)) (node (lf 1495254455082893324) (lf 1153052356020912142) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 9372026984762366017710) (lf 123156845821996)) (node (node (lf 11745452171) (lf 137998776172566) (lf 11745452171) (lf 11745452171)) (node (lf 9076798001593970114710) (lf 1153049059096592422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1144050111280234678) (lf 9297933719155262193694))) (node (node (node (lf 9597722763) (lf 98967589650476) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322663) (lf 16845946950) (lf 135802505322663) (lf 135802505322663)) (lf 7047258181) (lf 3227941)) (node (node (lf 118208171532423) (lf 117660629778496) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702576) (lf 1044909887320358920) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1941613) (lf 3482023)) (node (node (lf 10847144912192706764806) (lf 85221546950668) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14295916691) (lf 90170020102166) (lf 14295916691) (lf 14295916691)) (lf 141303419347177) (lf 109963377180726)) (node (node (lf 1062944631225090188) (lf 137999715532836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123159866687688) (lf 1044953867785797680) (lf 123159866687688) (lf 123159866687688)) (lf 1711436586065690684) (lf 117658348077086)))) (node (node (node (node (lf 4630585349) (lf 95668786282536) (lf 4630585349) (lf 4630585349)) (node (lf 26941189365801) (lf 91269867536422) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101305037) (lf 130855172161606) (lf 15101305037) (lf 15101305037)) (lf 9408965512754617893054)) (node (node (lf 3154370575) (lf 7084369475098456277038) (lf 3154370575) (lf 3154370575)) (node (lf 1548467) (lf 15973179502) (lf 1548467) (lf 1548467)) (lf 7449927719) (lf 3522881)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 90169349013516) (lf 48933166964805) (lf 48933166964805)) (lf 139104396091565) (lf 3506559)) (node (node (lf 26940786663433) (lf 1130512367651176462) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098997070630109332) (lf 11006246948) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 139104664576181) (lf 131955623329876))) (node (node (node (lf 4764803079) (lf 7896071247040891846696) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 140748629696550) (lf 16308936883) (lf 16308936883)) (node (lf 15101321431) (lf 130857722298476) (lf 15101321431) (lf 15101321431)) (lf 3195139)) (node (node (lf 10134659219) (lf 117659421818926) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 1071984265065775208) (lf 8389140541) (lf 8389140541)) (lf 62129453998121) (lf 3359063)) (node (node (lf 15101075615) (lf 747682759421771784) (lf 15101075615) (lf 15101075615)) (node (lf 127556839325832) (lf 1153012773601722382) (lf 127556839325832) (lf 127556839325832)) (lf 8523735147) (lf 116559507521576)) (node (node (lf 128104447402149) (lf 16845537300) (lf 128104447402149) (lf 128104447402149)) (node (lf 135804250415303) (lf 972868784883105830) (lf 135804250415303) (lf 135804250415303)) (lf 69826975031351) (lf 6641584558137745408030))) (node (node (node (lf 13356032135) (lf 9371900844932887904296) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675319574676) (lf 1269828) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 942181) (lf 3211535)) (node (node (lf 2080563219) (lf 9371846809433940754486) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 738665108900970504) (lf 8523341855) (lf 8523341855)) (lf 8855486620552901755048) (lf 3195235)) (node (node (lf 125905692565637) (lf 1130537656016338952) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756131049612) (lf 90169885884436) (lf 129756131049612) (lf 129756131049612)) (lf 1144045712696983726) (lf 98967723868206)) (node (node (lf 1417261) (lf 16845553686) (lf 1417261) (lf 1417261)) (node (lf 5973401673) (lf 118753161936944) (lf 5973401673) (lf 5973401673)) (lf 2056315) (lf 9297942726354516951070))) (node (node (node (lf 13624500363) (lf 105564659515436) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161190) (lf 1130533262130511942) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7852564549) (lf 3162407)) (node (node (lf 963857191810515078) (lf 139650862661696) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11953868503918762827780) (lf 972852292208853000) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 68727060930605) (lf 3309943)) (node (node (lf 127005338443943) (lf 16845471756) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089988771796639890) (lf 1044917583901753366) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 140753663525096) (lf 138550679928886)) (node (node (lf 26941189316623) (lf 1130512369127571492) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827037) (lf 140753461166128) (lf 1827037) (lf 1827037)) (lf 139104664527037) (lf 139648580960286))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7527046293573482151976) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 96218744414351) (lf 972867689868099620) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827027) (lf 15570108484) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700)) (node (node (lf 11610988683) (lf 112161729380396) (lf 11610988683) (lf 11610988683)) (node (lf 450613) (lf 1107994370387132486) (lf 450613) (lf 450613)) (lf 15638241445) (lf 3326247)) (node (node (lf 1543675913) (lf 139651399532616) (lf 1543675913) (lf 1543675913)) (node (lf 5839069255) (lf 127552476479496) (lf 5839069255) (lf 5839069255)) (lf 110016382146554406048989228) (lf 3375485)) (node (node (lf 819750800968704134) (lf 1071941932861472780) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 64327135043605) (lf 129752439291926) (lf 64327135043605) (lf 64327135043605)) (lf 16443662515) (lf 131954281152576))) (node (node (node (lf 4630814725) (lf 7379508369780556333096) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 16845684774) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826911) (lf 1153040265150922822) (lf 1826911) (lf 1826911)) (lf 141304358904001)) (node (node (lf 11745222791) (lf 9297978763947629002798) (lf 11745222791) (lf 11745222791)) (node (lf 1564843) (lf 2097307) (lf 1564843) (lf 1564843)) (lf 16577798375) (lf 3293509)) (node (node (lf 1302559) (lf 131956428636256) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 118756651761676) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965) (lf 112160789856286)) (node (node (lf 3288670245) (lf 1071941932995690510) (lf 3288670245) (lf 3288670245)) (node (lf 48934106488855) (lf 108862657576996) (lf 48934106488855) (lf 48934106488855)) (lf 134705544077493) (lf 1753174))) (node (node (node (lf 4764917767) (lf 8265042157312772997160) (lf 4764917767) (lf 4764917767)) (node (lf 3557072917) (lf 1269808) (lf 3557072917) (lf 3557072917)) (node (lf 1843297) (lf 17181818990) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 1130534364192292972) (lf 16980123837) (lf 16980123837)) (lf 13282160193960348811304) (lf 3473755)) (node (node (lf 10773348927599370633253) (lf 137997836648456) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 630859) (lf 108861181181966) (lf 630859) (lf 630859)) (lf 132507192090799) (lf 139649252048936)) (node (node (lf 1044928033423917192) (lf 1130537656821645332) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122609976533143) (lf 118758396592166) (lf 122609976533143) (lf 122609976533143)) (lf 135805995245751) (lf 92369580261406))) (node (node (node (lf 13490004103) (lf 138549740404776) (lf 13490004103) (lf 13490004103)) (node (lf 3691307031) (lf 138004547862596) (lf 3691307031) (lf 3691307031)) (lf 1925351) (lf 3408159)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292319) (lf 91268592222216) (lf 12819292319) (lf 12819292319)) (lf 7449976939) (lf 3309929)) (node (node (lf 1026919682362613892) (lf 698139315498287116) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1504262754990112838) (lf 108861583835156) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 62129722695729) (lf 138550143057966)) (node (node (lf 90673421238059478307651620) (lf 1130534358420930582) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709622509781) (lf 14496235568) (lf 123709622509781) (lf 123709622509781)) (lf 2072827) (lf 7379517371482252951582)))) (node (node (node (node (lf 1138823) (lf 94569274638376) (lf 1138823) (lf 1138823)) (node (lf 131404458745999) (lf 1130533259848810532) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728715) (lf 16509747268) (lf 1728715) (lf 1728715)) (lf 14093884496544365527102)) (node (node (lf 13758472325) (lf 117659287601196) (lf 13758472325) (lf 13758472325)) (node (lf 434217) (lf 14496784472) (lf 434217) (lf 434217)) (lf 1892455) (lf 3211569)) (node (node (lf 5972877321) (lf 8855401042256591503444) (lf 5972877321) (lf 5972877321)) (node (lf 127008023044231) (lf 135249057988616) (lf 127008023044231) (lf 127008023044231)) (lf 139104127639757) (lf 3473789)) (node (node (lf 1035927981531652230) (lf 698140415144149006) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134705007239381) (lf 1153040261929697302) (lf 134705007239381) (lf 134705007239381)) (lf 9224480056519836713138) (lf 138551887888456))) (node (node (node (lf 10000375941) (lf 98967321215016) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446953) (lf 1130531060959739942) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510338079) (lf 134154915053656) (lf 6510338079) (lf 6510338079)) (lf 1157564759124345056)) (node (node (lf 783713206178758790) (lf 9371810776238875213870) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466523) (lf 1071975468972752984) (lf 1466523) (lf 1466523)) (lf 16040911047) (lf 3293511)) (node (node (lf 10551960982613777399822) (lf 138005084799003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745161) (lf 1153040261258608652) (lf 57730333745161) (lf 57730333745161)) (lf 9298240007368015970476) (lf 138549069316126)) (node (node (lf 7046766629) (lf 1130493676355878932) (lf 7046766629) (lf 7046766629)) (node (lf 103367511432038939215151126) (lf 130852890460196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1103514964915290292) (lf 1966192))) (node (node (node (lf 11208302727) (lf 9371846801737359360040) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 127553751547952) (lf 134702322573477) (lf 134702322573477)) (lf 15101321433) (lf 3211529)) (node (node (lf 117110136283269) (lf 116560312827956) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592303) (lf 5534689829625983565832) (lf 4362592303) (lf 4362592303)) (lf 128108608430249) (lf 3408225)) (node (node (lf 99517413531813) (lf 1130522262853320712) (lf 99517413531813) (lf 99517413531813)) (node (lf 128656552321162) (lf 130851414065166) (lf 128656552321162) (lf 128656552321162)) (lf 140203773485231) (lf 112161729380396)) (node (node (lf 11745468587) (lf 85222217875478) (lf 11745468587) (lf 11745468587)) (node (lf 9076798002144061571222) (lf 17181229094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135805189939383) (lf 6641602572536254922782))) (node (node (node (lf 900812293645844612) (lf 95669054717996) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 100617327796375) (lf 138005219033156) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3522847)) (node (node (lf 118208171532435) (lf 112163071557696) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325151) (lf 891787497708060680) (lf 17114325151) (lf 17114325151)) (lf 16040943819) (lf 3285391)) (node (node (lf 10846928735012546469894) (lf 747682759690207244) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5839167571) (lf 130851816718356) (lf 5839167571) (lf 5839167571)) (lf 132507192107241) (lf 1474612)) (node (node (lf 130303739076749) (lf 747687708499165220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008925627905638600) (lf 16375513136) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2072701) (lf 8855337962174994251806)))) (node (node (node (node (lf 1089541) (lf 7084333443002902364200) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 1130538757407031332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1663131) (lf 118760544075846) (lf 1663131) (lf 1663131)) (lf 9445881521099734106302)) (node (node (lf 1171471) (lf 139649520484396) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 16846225512) (lf 516139) (lf 516139)) (lf 7047274535) (lf 3375425)) (node (node (lf 729109) (lf 131955623329876) (lf 729109) (lf 729109)) (node (lf 1035945575462789254) (lf 1153049057083326472) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 132507057823949) (lf 3383707)) (node (node (lf 22542605918217) (lf 85221681004558) (lf 22542605918217) (lf 22542605918217)) (node (lf 1098999269854716114) (lf 7969741127546529169444) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 68727329169461) (lf 138552156323916))) (node (node (node (lf 1006706695) (lf 9297978760649094119464) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333678120) (lf 1130537658029604902) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1040479) (lf 130857453863016) (lf 1040479) (lf 1040479)) (lf 1157563658807279808)) (node (node (lf 1155209) (lf 8855392014166615818286) (lf 1155209) (lf 1155209)) (node (lf 2056347) (lf 140751985139800) (lf 2056347) (lf 2056347)) (lf 15503777959) (lf 3359055)) (node (node (lf 8191210140077751713934) (lf 1130485978969063432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107668906121) (lf 90169483231246) (lf 128107668906121) (lf 128107668906121)) (lf 8523751535) (lf 100066832859176)) (node (node (lf 57727649128457) (lf 891797948303196180) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311441748119) (lf 8560262117887677497380) (lf 119311441748119) (lf 119311441748119)) (lf 69826975260759) (lf 139654889193596))) (node (node (node (lf 13355835527) (lf 8855392010868080934952) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 130852286480432) (lf 134702322458773) (lf 134702322458773)) (lf 17248821465) (lf 3195149)) (node (node (lf 954862087049461892) (lf 8855301946572114755638) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341879) (lf 675614714117668872) (lf 8523341879) (lf 8523341879)) (lf 132506789159081) (lf 3514795)) (node (node (lf 125905424130181) (lf 1071941932593037320) (lf 125905424130181) (lf 125905424130181)) (node (lf 130305886871693) (lf 675621311187435540) (lf 130305886871693) (lf 130305886871693)) (lf 1080995317913796782) (lf 131952938975276)) (node (node (lf 15772016811) (lf 891797948437413910) (lf 15772016811) (lf 15772016811)) (node (lf 1777753) (lf 1153052357631524902) (lf 1777753) (lf 1777753)) (lf 1112522164304265398) (lf 7084333437505344225310))) (node (node (node (lf 13624254603) (lf 7896026213243641315372) (lf 13624254603) (lf 13624254603)) (node (lf 135802505322647) (lf 1130522267014070342) (lf 135802505322647) (lf 135802505322647)) (lf 7047258149) (lf 3260709)) (node (node (lf 118209782210711) (lf 131954281152576) (lf 118209782210711) (lf 118209782210711)) (node (lf 140750441922748) (lf 140746615554056) (lf 140750441922748) (lf 140750441922748)) (lf 68726792478797) (lf 3277173)) (node (node (lf 10847144912193109417990) (lf 137998105083916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16309215443) (lf 91269531746326) (lf 16309215443) (lf 16309215443)) (lf 132507124990184) (lf 116560447045686)) (node (node (lf 1062952877763674252) (lf 90170355908644) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123159866671304) (lf 1071975465952673840) (lf 123159866671304) (lf 123159866671304)) (lf 141304224719085) (lf 9371909846634584522782)))) (node (node (node (node (lf 1409392645) (lf 9297942731852075089960) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622125) (lf 137999849914406) (lf 35737416622125) (lf 35737416622125)) (node (lf 16980386013) (lf 134153707094086) (lf 16980386013) (lf 16980386013)) (lf 141304359002353)) (node (node (lf 9961448981879698046982) (lf 7379517380278345973806) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548459) (lf 16846274670) (lf 1548459) (lf 1548459)) (lf 7986798663) (lf 3547567)) (node (node (lf 253979) (lf 131955757547606) (lf 253979) (lf 253979)) (node (lf 57729259987013) (lf 91268860657676) (lf 57729259987013) (lf 57729259987013)) (lf 132507057627309) (lf 92369580261406)) (node (node (lf 57727649128487) (lf 10403037198) (lf 57727649128487) (lf 57727649128487)) (node (lf 1098999269653364884) (lf 972867685371478052) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 134706483601589) (lf 1736788))) (node (node (node (lf 1543626759) (lf 105564391079976) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 10402431024) (lf 12282388627) (lf 12282388627)) (node (lf 17114603743) (lf 134156257230956) (lf 17114603743) (lf 17114603743)) (lf 3219847)) (node (node (lf 12013707411) (lf 9371909855430677545006) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 1130534363923857512) (lf 8389107765) (lf 8389107765)) (lf 13282160193960349040712) (lf 3424599)) (node (node (lf 1843393) (lf 1130494775062216712) (lf 1843393) (lf 1843393)) (node (lf 1044953874296258696) (lf 9529851918) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7449960495) (lf 117659019165736)) (node (node (lf 128104447402121) (lf 972862741596012564) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311441649815) (lf 1044926379994775590) (lf 119311441649815) (lf 119311441649815)) (lf 13798732086116386390070) (lf 6715371534432717832222))) (node (node (node (lf 7305658333200028598407) (lf 8855401018067335692328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098977826827436180) (lf 2056260) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1594336947366314084) (lf 3244303)) (node (node (lf 3691175955) (lf 112162400469046) (lf 3691175955) (lf 3691175955)) (node (lf 12953575607) (lf 90169080578056) (lf 12953575607) (lf 12953575607)) (lf 1049465172316979368) (lf 3342691)) (node (node (lf 125906229436549) (lf 1107970729612066824) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062970472097464460) (lf 91269397528596) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1974385) (lf 100067235512366)) (node (node (lf 26941055082509) (lf 1130522263792844822) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332425) (lf 127550328700976) (lf 53332287332425) (lf 53332287332425)) (lf 1024123) (lf 9371729702649489375262))) (node (node (node (lf 7453250302387237781643) (lf 7527172396562072010796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161174) (lf 1071965573368102982) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7852564517) (lf 3211559)) (node (node (lf 963870386419851410) (lf 9298077857433082495048) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11953940561512800755716) (lf 1044909887320522760) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 62129722466349) (lf 3342711)) (node (node (lf 100616656707719) (lf 972862741059141644) (lf 100616656707719) (lf 100616656707719)) (node (lf 1744981) (lf 10066886678) (lf 1744981) (lf 1744981)) (lf 1990771) (lf 139650191573046)) (node (node (lf 61026184060967) (lf 11006148635) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810643) (lf 13288128580) (lf 1810643) (lf 1810643)) (lf 9445872513900345131228) (lf 6420241649148895789096))))))
set_option maxRecDepth 524288 in
private def p24038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c32a86950d62193c38286a30b7235dc2558483140a36340c78ba506020dfc1e98bb1070e2d740868d8f16e90f4e2c18d8b0bae174c1e983bb05da186a29fcbb3094e35ec235857f08be14fc5d7856f0aad36466c484da9b1f0f046604d8d84f235a26c5c5830bee16a26c4c575176913965d58d7509c9361e0ff8b9c9b0b18442ac4d7983ae0ae2689cd130d4535d66ab8d6d89520cc418a44e5975a2eac5d384e51aad1bc6251817489cb00f46bb80630caa1a5435884e50b732ecc24f8309074600f46bb80630c9e1c143518d6d0a870dfc1808ba489cb00f46bb80630caa1a5437884e5172a35a425582790782063c2ea81fb0c122e745da8611175e139c2b1849b0a85139601e8d7700c6194c36586850caa1a5435884a31aea2ecc6a5817516ea09945d984a3140a193c32a86530e0a1a5436586dd0d621a14184817502e60e8c2dc81fb01fe117c27284e7175e12942ab855d0ae60bbc22286189aeb128c01e8d790ca635d436582650d0a05d26bac4a70946194c6ba86cb173a1a140b981ff1b072ebc6c0c573176935fe0fe81729afb05e42ac4d7b894605d418482650746175a6bac4a30c9e195432987050d2a1b2c36e86b10d0a0c240b983a303f635d42eb4d7980c635de00e8ba49aeb11ac2bf855708be139c5d74d73805e33ba6b8c49f074a0c226b7c45707e935366a686869adb358c1f84d6b80b635a60868b749acf1b2c3424d6588120d626b1c4571769358625685db08d615726afc1ff02e535762958d5b88d616a2297c2370462158c0ee8bad176a17dc295852f08d60d442d4837f05f9356623e83830601355e08c8ba89aab18445da43d38ba6153c23643d187a2101c1e94d5380ba32aa6a8c371079d353e1c283009a7b09b469e4d4d8d2a1ba42604d4b893e0eb41844d498d96194a6a3c04d00dd0a0e2598051062d0a0614082a50505351624284de8d0307f40b9865f813e1a0437d865e9a870efc18b4d41801a002407d4d3f801203f269ec497008a05d2131c0570629097e131829d04bd1af602e86bc9a770ef4188410388060ff4174861881ff040c00880fe82c300c40b045b38522232a2d6c0bd01a114ce2d984650b5914be29984630a5d34e620e83629a6f12542624d358b0616aa699c2e504f534c605e80fc9a5f1a54374425184a20342696c02103ca0522695c4e90a6117662f485e70c6517562ea84690bb134a65f58bed0ac22fa2693c4b5031d34961708ca09a47174c2e88279079934861b9858e9a3f074400a4d1d84d205d268dc04906111bde37786f69a3308e415c4d17896211b268ac55b0c990ede06283b706f919ce03186731a271c1432746e58dca1a4637d86909a23130c0b98d0f8ab61b82686c7030d19342e0e782109a13091c4e346bb8e021aea683c46d0bd6162420c4709894a136a322c7090c8a341636784489a070af42f84d018e061aaa67fc405082e0d6a67ec269106517c62ef85f099f708442ab4cf9894a136267ac5eb19e933de64b867499eb161420c4cf388ea0ca42624cf18b4a180a677c0bd01a533b622282ef0c35337666e844899d710841ad4ce98bd211042e6861899cf047c16a80e10259339608f82d9013a04ba661c2cf1985338e2d0859b08d9338616085030be9337e2258cdd85ea1b5436b869a8cd30b8c30d4647875e191c3344605884a181206cc5e70c0618142c1848908d9035606a800d01b118fe003863f0c79336e277834e99ab016c66a4cd98896183c66bc7150d99198e380866299ab0f24259831899a70bb430e4cd1890e06f426e4ccf8aca12442634ccd85d2185a665c3bd062d332624284da998f090415c4cc5847209f2661c2bd05e9330605e81008c3b17a430e4cbf86e210624d4c1cf03e1269e4d489a7083132f665d86e28d4f1b2c3534cbb8e0a19ca65cc5830bad32de2548314990f02f433dc03304ae035a321c6430cf501fe092807e8ccb321c3324cb582a20052659c18d095612dc19f4ca399461992658c535042d19ae324866a995f13a42a94cad8bd2063c25884b50c3932ae25b8314995312d40c64ca7818603ea652c0bd01f5328e38b86cc9943073c10b4c9f88420e6264ecc890895326e25b8318993312dc0c74c978df6196235bc7170d6d1bb637d86ec992b160c2d44c93883a0d6a648c41f0596323e2f38604991b1c1435146bd896e0632000c00108f2141c17f86ed0df61a9235cc7170d79192632486b88d131c2c3444c8b8d9a112a644cc610d9d321e38b87068c8f191c35f4c858d4e1b2c33c4c83858a31ba30bc5e90c2d3206000847505fe131463fc6a30e0a1b8a63ec4e90a5531ee2568c750ba531e6256855298ef073c10944e3894e1362270c4e108c2138a63ac46908d6154a639c46108c6154a3f3c2dd0fcd1bce32486f298e3178421b85370c1531be0e781f698ab178429b8c5498db0d2c20c4c6b8bce0b3429386068be7177c2f94c69829e0b240f84c67847231960e782c905711b6e63086988d3b19c42adc7030cf915662ac84670ab5192e325869c8c7718ec36d845e8d171c5c3454c63817a0052630c70b0e11317e34b8c5d8e2e199262dc71d0cdb1b5c33647158e2e1c5262cc2c903e5315e22f86e10e061b6a62ac2d3086e183c629c2f50e2a1c5c34b4c518856112a2b5c2270a7615aa627c34906b1313627982b30831) (q (ReplayFast.packedGroup 6 0x4041738131166e00dc18c8b37000a123c25984b7095e09f45ca8baf043208e40fe856510260a3411b46bf8d7e1c043624d91892e36426b4c3bf1ad1366e02b83189b1311d424885650985360e2398d369b032e9c0028adf064e35540db84bb067a212a6b5c4e91aaf18442a94d55800a12ec0e54d2f8dce194e365865300c5326e02e8c9a99b3195469784c2999734bc32a4bad8ace130a5d5c68708be1a5436f469380b61a4a377c38d0831041602d83c9062d00160028bab0952041418d86ef0dff014418a46ef95be00146b586ee8743068401d84a107411bbe0028105063632dc5d540eb885a3362002cba7000a1bbc56f804b166e2eac07586fe919b04445ba46ff973a00143778adf009e2e540268b7504ce2e9c251804b166e00d45d5819b0dfa1a1c34a86ff119a2eb45d98365175e332c24284d318e62ec430485be9997041418d8bab1b021362466c10506362eac46684e0975b00145d386ef15be012c59b8bab175a134c1b28baf1aaa31ca5d6c0050dde2b7c5d3804b166e041418d8bab09b223361b28d828dd71c1437546ef919a2e9a341c1bf00dd196e381865a8a5f078c23c8353199511766868234800b00145d343d3805601ba002c45d172a128c0248bab173a066c4668adf000a14bc230846309062e945d68d57166e07f40b9867f0cfa1c1438186a30d1a362434183d316ba02f4015801500e21a040938365194a2ebc639855705d2075410843d3974a11bc1e9802506051a0e1a98d9a8cc304c407e452f88ba233456f8b95173a066c2518049020a0c6c5d58d57166e07f40b9867d0e061a346d240eb894a0d945d74099809214ba002c45d119a2b7c5ca8b9d0336128c024810517562dd413386fd0cfe1a0c38286ef0cae19846d38483174a2eb405a8b3701321a04002830701d5026605b8b1d0132008c0f183530109369e22e8b9500922e740cd8b750dfa19f4381868d119a2b7c082831b175602d459b81fd1b4b0d946c48cf9175d36262af8bab1b1208d45d681e31b35355e46680b515bd23366d2810488bb041418d8bab08ba369c2428483174a2ec45d6832115be06fc6a3802b00522d7412f8b1d07a6092c1a988cf1aae233222ecb751756041418d810d15be06fc22e806e9b4f2eac25581050636137c0df8adf1b4b0c845d24da388ae0fda6abc42106c504160828d57175536860118d9b816e2c726c8c19d1afd35de2c185d087a712141e98ba49aaf355c0268b75093e013c026833700ca2e545ba82671b21359e1d38d669aaf2b7c6ab8035001235a402c8b9502262d740d08d7700c6193c38286a30a8633ba6bac48309d215bc29645439aea150a6c9c46b0aad359e0d084a31b421bf613386f088bb00ac0848b5c820b041456f8bab08ba1ab6254833506290e8629f85810b82366c343439d873a0ffc1d046598092359a31ec11716b9127e0888ba888bb041456f8bab174e364c32c833717522e940888b75016e2c7405a8b9d166e18f402180230956063413282791766127c1d28d710d5a1abc38286cb0d461bf46ac85c1176211741b2848505fe2ebc26d83530ade2eb232cc06f005600a45ae8b1d02122dd405a8b9d166e196431ecb95033618f232cc4ab0cb211bc26f4d93837e2e546c98b9c9b43161c1844d93832236845ba80b71b262c72297c6f10a7e09942978bb29b43128c02482670de21a1c05b80b50d2a2c7459b86b100e61a0407183089b3f118c2ab4d9d894e136a6cac40f08120f2a6c9cd870c7b128c02481fd00e605cc340867f0d0e049c38286950c7a1ac418483a31a6203f45ae80bb003e001a6c8cb95016a2e7459b819b03fa20cc40c8d3305ca1bee15682108cb32e9401184ab09be120c5d6835305fe1a9437d8659173a078c04280731b0f02d459b423782e608dc686cd0d0cf935ee13381749aeb0e4c6cf4d679ae2161c29f45bf8b0216fa6a1c2ff06a62eb2665c4e70a0d2ed619d84e08d2712a41988d428bfb09b46a586f10b0f359c357452f878204021e9c387176109d62538331199504165d583d31b2a35d408242718b0e0ae2105c27104ea0ae2082c45b174e00f408284ab094a2e545d78d7700c6194c36586851b0e05ca082cba71af6355c01e8d9d1aee018c0828b951b422e72082cd9d08de36445d28b9d176600f46bb80630caa1a543588d4b16ea116c18483a30ca61b2c349864f0e0a1a8c6ce846f140a280423e8bb11b26063c0fd8d89176a14bc1188baf03ba13a42a9820b041214ac2fe85f705721864061844502092ed65da85f71b45364e5d9803d1aee018c32a86950d62352c5ba845b06120e8c6ce81791b12364c5d78365166e044c5ae81311a61368e17984570c6d35ee6bd8ba69b43116c32986cb0d0a05cc0fd81ff175e36362b78d929af700f422d8d7700c6195432986950d961ac43428309074636345ca8d7b0b06367a6c6cd8d1b3f2ec423e8ba49b1b160c6c685d69b3b2eb423c8ba487a736541e94d9b8d2a1bfa36ec7050dba117a6ccc7030df1365e00980949b2b06cc5ce43d3975635d41e94d1d807614fe2508d1c89cb007418043d389ca2eac1e9853f1729364e27485569b1f15bc25285568a7f2e9c6bb853e8b730e8c13281008a7f128c01e80630c9e195432987050d2a1b2c36e86b10d0a1bc40b9826903f614fa1e9cd57175613945d3803d1aee) (ReplayFast.packedGroup 6 0x372602b8cb69b8f018c68a81729b8b0cc426f4da180b236826e1c4b70315370601081df029136fe0128247029536f619b802d0382351a6bdc0451af51b1635d86c4997b009c18f814b197a34da6ddc23905ca09fa6dcc1b50dcb08d4372845a9b6f0ff41e74db588c20c526d9c02d00dd36c61648c6e9b5f02441ae4dad809e01ba6d5c1c1005a013c6d04da9890e05926d3ccbb0dc6130a6d2c6e708b5353e01384811a9e091c35486430295319e2528c669b4312ac2438d91831a062c0b3838102c91ab602886ac9b17014465b4b37804e0c040a5837f1b610d8e24b81a502e50d761ae840106c51c5e3088b36831f0834258818e8ddf083438b439187221bba380c0470e01361e16f82f69ae308e412c4d67896a062a6b1c241140135760eb846c9a87119c2944b75895a2dd2696c1271a4f111c0a040d7872e035a691cc730e11348625284830ade136a688c48309b5343e2428d9c99e70ba415c4cf198ea176a676c41f0bfd33a60268d3099cb12bc18c467d808a19f2670c41b0731335620e835899a303340634cab88e6131264cc47d060131ae0718680908b211407187c298cf15cc26c4c55894e35da626c3990993103c1ad44c7845a315222dc4c908b6131a5d9c05106252ec60288704975f111409b4bad869601fa5d4c9fb13fa10625d3c6410d092e965cc8475004a1b8c6468300973b01040fe849702e52e6623a84c2972b12bc18b45878b0e1bc25c9c47309912dd663a85d096bb31cc67c4b3798ea344258ecb1d1742066c5cc4b1d834606d45c947178962062a385c4b7062d1c1625483168e0712d4691468180821a0237ec47117591bd624b8da68dbf01246b346d78bda313236ac0591b591b2e01b8d90874309a41d0452f8ac614ba2fec0490bf91b2602486fc84a302fc12846c78bbe338235fc5e719e104a608f8128825f047c097412d823e04b2095c11f025518362f0860c8c17178430545f58bbe17d2307c5e10c1d1a7e19486be8cdf1a7c33746b58dae1b5234ac6d70d69195634a86548c831b2c32046af8d961aba359c6f50d6518e638586388d831c5c36046578e0a195a003c703000d117e36f845e87f71b241fd46c58d8a0fea361c6c707f51b0636083fa8c731b0c1fd40078c72001a320c641000d28162fb84891ab9280e25783108de301243784a018bd634824ffc47b1a5918162f38604919b10e467246698bd219a237cc4ab19a1031e09180c68b1f17ac2c746158bd2185230cc5e90c31186e2f4861a89e717b427946038bce180a300c5e70c0117fe2f385fe826f048409b46078bce181a374c0591b49041625981048d470ba467446878bd233b22e0c05d19310f1e2128c6a81330ab4153827c800b00145d3809900861ba21cac20d0ab107e61b883ca800b00145ce81b5046e07e4026868713fe001466a8bb3092612dc18c83a3174a11d418d84c50dc61b8438287030d461be41ca85c104ca01b435e439583f21a1c25b8237009a0c641e383c319aa2ecc4ff83331752045c5ae80bd005600540028ba508ea0c6c5008a050afe16045d8839508320d3403b846d163a12240118d42872b0e5467746878d0e2e540028237174a11d418d849703f233545d98da70082361a343cb95046e07e4026800506260c541df84af17522ebc6d586870dd3349c59b46ab81420052343c005092e010410181730d0e1a5437486aa875f0ca41d74543892e343c0ba41f9846e2dd4466804f03f202d459b803f195602620fccb7502222ea411b831b0666150c0238ba683eb07d414f81f8897f158425f48cd96ea2e5402288cd063608dc5ca80450132014400284bb02122d740e283d2919b150c4668ba893ff12dc37f82368d7f00946c54543846e02640028da905062ecc24989ff175e150c5ca8b9d033e1afa4ffc3330c7b01442dcc4af0629150e199805119550a0e19983bd0505127e2748528826709dc09980fa813302645d4863d046e150c0028b9d033e127c5ba804d174e125404c8ba9064602f42dc87030dc21aaa24fc099093d0e061728c66813300145d38cf3000a150c0d18da907ae2e9c24a8a0313fe02646d38d3716ba04241c08ba48a87150c0028ba719e70c7c5d24543972a36bc5ae8ba70a862ea40888b75017a35c435786cb0dce2e740028495036a1aae6798ba48a872e745ae8da9000a2e9c24a81b51a6e1b8c37087050e061a8c35583090746358c11b83f10a8636845d24dad817a36b26d8c24501ad36be5ce8117175236a400281b51ac600145d384951a6e1b8c37087050e061a8c355830907460fc41bf8ba5004a0c026aac6950d0d2eb60da8bac8cfb068c6aa45b98cfa1aac0ba85b9061135c611b804f000a0c8c24a83091ae20e8c5d98dad84f204026d5c19f173902666d48237000a12540d184c50dc21c0c33e8d5516ea013405e80989b53001423a8ba49a4f02d411b4d11895a349a35fc1ff0aca34421d7c02519e631fc6c54381804a1b8c37087050e061a8c35582ff06020c241c08431068e0fec35f83ae9b4f068c29f8d0f9a1e13126d2c279195134ee2598d3a9b1711d46a74d8199ea1064062837c846f08dc5ce4d69840605ca6aac4971af5349e30885d095bf016413c8d26902712246c54701874e0c2211bcadf023236045d48adf1ad236046aa8adf000a06dc086811316ea2d7402d80bd1a62))) (q (ReplayFast.packedGroup 6 0x2e2000c001036609d449881e305420acc0fb8417080a0d84506894484eb0acc1548275093302d410b4001856609d40fd8e83054207dc00080170932158c2838931005a25d44c1896b08f208d40a48cbb0d1d141e2b181e3046a1a3c3758cbb0a5e27fc4a2802d13ed126620b8405130e255c0f18361111229a2000c27503f63a0c00b80011306126423d81490cea1a4411a85631539000615982a904ea084c10b8e83054207dc20b840506c200cc0fd80170002141c2b186510dae078c11a868f0dd614bc4d946d792ea0c8436b46518ac6018c3278651191a1a4411a81e312ea11e474282fe8a0f07ec4c38a6903c60d4c40381bd157a159c19686e48003141c01c803d02460484745800101fa1bb4439c113136d1bb601c8001077e044c2bfc119137d00062b184e712d2274c0f183530001141e01e831b0dae15fc2838a7e8daf0c6c28389788aff158c0f182350d1e1bac2978a590a0f12dc1314499930625ac5088563046a1a3c375852f13ed09d64b3850704ea126449c82a1056607dc7418a9d0ac6260c09281210dae072c37686510d2228742bf486b885e39aa376c017082e103420284130dda018c01e803902322ea44e48693140d1bb608c810d140e272434989f7064227ea36bc12502421ffc100857f815e264224cc939032224f40db818b0956282a13ac50712ce09d40c8893d035206ac0c584ab12a109d613a8967153a260c2b189ff0cea1a4450e8125024202bc4cf42758a0e0a8415981f71d06259c54e8983080a103420b84130dae005c4b5893108f606a40a486710ab61bb413a896f0076357a13ac4e70ac625ac23d80170352052465d86e30ce20a84157886b130212ac13a863b0afe11b424284d31312096c124887284eb126424d898b12f209d44bf486b8922130c19689748ddb0a8415981f7024a04844b287fe8a0f3a0c4b38a9d13061bb44b58507032206ac0c989811d0225ba283c47b0ac6139c00b850702911bb620284171d060d8415082b303ee259c54e856309ce260c43589ef08f627fc283c6750dda3a142834a1d840208d24f7c9f711130d4c034880690d7064450e89f706a621ac0ff888913dd28760c881ab03261d3c1a98a631d022872745c11313893a06255818a92cf101420b83611d060a8415981f712cd2226435840d0552062c25a861d0a8222224b3c033005a259c74089451367044c4d94e8183c628361a9874e92cb08040578964930728347408982941b077c0f18a0c9d133a2410081fd14653a2620b840d080a104c4c981ff134d3a1e0928121015d371e0928121015e07ec6e3493d9d0e064c0d4893c9d0f27bc0ce89389997125423a8ccb00c53a16742897a92ff04644bf4e8586a62972741c123024a0052740c1e112d5259e01680331262044c4b3412b81c604aa35fc42305961afa73fc17b02fa0c6273ec50b0a2e11b273dc5ed09de106273cc0ef01ea005273bc1d5042d39d628a850908d939ce2ce85a308d939c623484610b5d39be1a1833b09520c62736c40f08120f3a735c12f1cd3328c2244e67980e2c1c1908c18843305e40f4421589d60d3a0e6c2bb043e07320f4c219054e08520e6c1cd03d11b061b786c09ccb05e41404e638c4a39762a68e5c9cc302641094e5f890e05a272ec2ed0c35396620f8e58831312d40c4470d86f2031a35dc6bb0e19183e16e843b0c1d19a622086689cb7122c0b24e598c5a323a72bc58906f932c604b8cb082c7122c0b14e55853e0a6c14e81790426184413e4355868e0d52729c43f0c39394627a86068d771aec1c44e4f830634ca726c5190a1a11b2715c4371c55392e15f85970be5392620f82cd087e18841748c8f0c32186c2888e309c3b0b3470e4e3f811a38fa723c43905ba38aa722c14f04b1390e25584d89c8314e43074e3f810e005271ec14f038538ee11c825c9c7316d406d82808db71b6c2fa4e37881e0d7a70ec41f1c3938d625881889c671534176821300aa085a718c4ad01b138be38a860e9c5b060c05382109c3b18a470e4e2b8a6e183a714c48b02cd389e0a78e231c4b17dc0f94e23829e096a710c37107990dae1a3836a9c3f015400a4e1d8a3a323a70dc51f012207da70cc05b194933c62568cf09c2f0b743068c5b025d385667a85ae9c27150430744f183ee01f4278834e9c230ab40f94e0f85c2085a706c38b0831382e2de860c9c1312cc37f46958d2a1c42703c48d02c538161a784189c07036c2da827e9c0305e41084dff890e058a6fec05b062537ee2408dc09bf3069c6f94df7890e2ec60168164866b0cd45d84df5890a37a26f9c0271b9e32146ac4df180a6318a0b9c4a302e537be3398dc0831f01540c7466180a619826f6c0e50de137ae00d86731bb937a6252857309b5379e21f86189bcb015c2dc4c99870e3262329c6530d091bbe02a86ee9997332c2624d9388d2364a6f1c4870e1137861df8318966f120459b4ddf8066123412b81669bbb11dc6e04cdb80ee336a6d2c0631a9236926edc69104690ee624a8327003611dc1dc4dd988d6118c2d74da788ee12442b28da71b81336600c803700c50ee666c806287670ee41d984189baf0c0417f836f0d870d5435986c29abf12746af4dcf8492373a6eac48509b1374e02d8cb69ba3120417f4dcf88fe052a6e6c34909e5372e11c827e8cab0c04354865500c5) (q (ReplayFast.packedGroup 6 0x9d40298055140e24e450589b712d229e451689e10bfa274c5614969940e282c0008035127225a43428d4912e2018a4b4c939140e09d43738a0b136e2a64274800100a601544e989691442275c69e8a8692d3000413a805300aa24e451289db0bfa2a8a373ca9909d2000413a805300aa281c01a896912de029c373496f800209d402a8a0700c224e454c846d09160cf450581c7838e1cea4b4c55f095a29cc49c896900322a541938da492d326044b4896f13160c9c2fe46e7800209d402986e71433006450c46e7940e2a642b88a8b152a11a454c85710abe13a40008035127210341548327092a018c6a486e70aba130c30c84730b062b2a50ec40d05520abc209858f0bee186250cc10d12d1284623a82fe941b05ec2ab4a0b94e60c9c54a4a07800201844ffc057017127de64e85f4927324e454c4983837206cc52749399306252c49c81b3021a273a49cc983032224e44f9894b000201640d081b3143127ce01889f69273260c4f98941034e24e24f9c1ad036627ca4fbc48b03de05924c1c983009a27aa4f7c06713d5260e4fb819113de27fc19b806f0096013c02889a3148e066c4c149ff816e000402789ff0222272c0cd89ce93ff292c0cd8a2893ef27fc4fb8a4f033628b24ffc9f7036a068c50c49f7809e27aa058c0b1000127be0048029000127ae05b800093a712b42ab49c98056034a339c123024a017400a465b8902009c073c6730291001e32d855b02de027c0738006936f029c00049b3887604ba4c8c471034a130a4bdca47153a21fe6af8a248dbf03a42de89ea8ca3206404e87c28a0f01746e144999ad6036222ec1ff08ba357a106c097017100e624184dc80070c9436f40018006000443f820d00722a540df8d208073000c09181251322291c10684990006297400084e9082e10141ad82b30542104c0f889b3000a06ac7418807005601ac402803905f214b44048489073d12663288002841b000c43f8a47093208340c881bb12f6297454e8a95000a37ec248856508ea141a106c499000621fc5238123024a26dc4bd8a9d152a15941068dc3002a07ec0168005035626fe4a289bb9bb619d2106ca9d000629cc1b2820c936f26cc0168e828933000c43f82b3055206fc2558499031526ce4bd81df000926c62748d8e92eb0acc154897490ff000c091812510fe2646016801490ff28944bd8003148e0acc15082a903e200140ef8193016a08444cf81fd0ffe19460348e82841b02d44cf40398ae22a9a001c2b305520494090800310fe252c4c88a73007a25c4523897b036600e400286511bde120452e403980722a542558001090606f426d8575154d000e4a58a47036626c400084e90072264454a856f094a155c4a58a73007a25c415982a9041a08440018a24841b00042748039152a15bc2528557041a02e24d8c039152a000418d89a290ff21fc05c49a3890615bc67c49939a260bf24c8c039152a252c65b833102322a3a4c4c0631a2a357a4c3c1131375260e5198a2112ff0d944c9497584263a1a4b8c019003a25d24b5c1c309c1258e67b808492bf12ac377493d894a154a377c1bd09b500e601c867b92960cb452e450799761b8c26043ef88ea131201cc97b148e252c0db867b0976006401c833d151e29cc52e8aa7092a00f423a845700c6193c3268c8d1a020c0449a837f07460fba01cc039129619ec49e8a8e8073291c4a581b70cf6257c37780051bba369c28386791a9200e454e495f836e00f46f580048ddf06dc25d8417081a10142098ba91bd6369c01d803714fe28844cd81cb0ddd141e0db8deb1b4e00ec01b8aaf1452141c4d1493d92be041c49e89da92bf048c0928015006626ea01cc01919b2018c01d8039127a272c283898e877300f41dc495b874603f24abc571095a35aa4a2c1ab1bb919ee33d8119128919ee523867b000124d601e83089263048c34fc03301a519ee23a8123036a1a7c26283af0dc6323465d8119126224d40118dfb0602356449c837f0cf6256a34fc1b5091e1244249869f0dc6255c08c845b09d2257c2af8d5712c51a7e0da8123024a323465d869f023224c449a8dfb127200cc00a49578232255a4b3c4e91a2d204e5438a8b10262a0a4b2c493098924f60918121077e03f2444c15903e121fe10980ae8e9f119c298452f86061aa43218dbe800300042978a3e8ddb12ac26f46d78ac21302297c00112e2294c741852f03ca27cc01680331282044c4d8452f880a105c1b0800112e2294c1a982a1056607dc3a7400180022a621afc0730109000615082b303ee3a0c000852f082e10141b081e306bd14be20b8405126200b41b0898306bf3a144434001800225ea001c4a31b8d00061af800300c200047418017024a048405c8a9514e606dc6f2831b015e0834512803b092e371a1afc417080a0d7c00181e305420acc0fb8e85060a018454a8327067a21fa001c0011d06005c297847b0352000c01e8def0ca30c8452e400380c2005c001831b017237943284003835211ec6e08675192e078c6f780031d0a0212328c2a103c60acc0fb8417080a0d845068a588a5f078c74182a1056607dc20b84050a5e194436b803306c2221c1a989b28daf01840e14651800a000415082b303ee105c202848706c2078c0d988071bd20d4c538452f800209d4283c12502420834057427580c2) (ReplayFast.packedGroup 6 0x7c2527cadf195a01543294a4b88c2367a0c7c18f195a016409b4a47855a0a7c12d40ab81560052521c23d0b1d28fe12d825d147b00cc0b24a3984760052519cc65047a11b2516c42113ae0e5a4f5c5cb13d528761098a1d042d28a617685e90b961714512cd5d057128860188da8943b01540c64a19847a0ae2506c46508c2175a505c0130201281e2c4846c93ff0d0c19c8051063101e603c81da93f71114177861c93df154423649eb8b8a11b24f2c373072d27862a78dcc8dcf053c37382588cdf074c27943fb8cde0fea4edc0e9086a04b24ebc40f06b1273e27d85f4939705540e549c5829e072a4dbc2c902b6073c0f945478a8e152c23640eb8bc203aa326c31f0c99264624b89909347120465e499f837a36824cdc2db1c8112fe24884be88e711cc4b2411d823a2a52095c4350255265e21d8e16931f06ac6d343b983620ee24c6c0411afd183621d860c88670b5c219498b804e37420b9c04902e526260128c98930f067c5ce4981808e352a328c48b0ca125fe1638e5892f707046fb470b80ba1c2a4bac2dd18ba1c544ba49799c8e335c62849758876183409685b512e3036c1e7460d85ba18324b7c1791a6510ce2198e0a92d310fc174861892bf107422c4939885a1122323c647025921fe153829b03e521ce21a80e302591f9e16b87e6908b112466b860c90270b9470047e9888a0bbc30c43fb868e0fea373c2ad053a053c0f946df8426085c03a8e1e8d970b240a78e111c4519ee153829b0a3e07da339c5270c09196e176854d0c2d194e1778bae8ca300c40f781688c9f12244b3464d892a11d469b801d0dc61b846468d0106020f6449a457f991a32ec59b44bf88e212fa24dc4a709bd12660268cc084eb038c07287e8846f048c092827481630ef42ea403789d212bc2a940198032252c01b804b016100de11b89eb00a200dc1b1ca7314ba0c745474237806e24e44f582b3081a0aa4209812100a2019c027804d00ca08441e68819108a273c4e581fd131d00de24c803700a227aa01bc499006e27aa08ec36314e500de539804b133e24e408e80370552013c159804b0422048411b8363863e297211bc0650ca100de01b8a94823b27bc19e8037803200dc19b894a806f2a6424180371c862a644d180371532006449c82b3081a0aa415784130426047411b84990096013474480650072129c30e827d07aa0d8a24cc01912950bf60138481029108de00c8236823b25044f58a4314ae012c17e4037803224e454c82b3081a0aa415784130aea15bc30d80370956129c2668213023a00044a5804b009a0f5414283631d12291a1b1c1210f76208440d86df1029047600c811c806f006401b823685fb0d944cb42378002047605b894a806f2a6424180191296019426f4019803219ec00c831b023a374c24d401986c608dc54c811d00320bf443989fb093224e452c80370afd0bf611b83630032126454c8939024a288401d865303de296404a801d06a2018c327864d191a156c17e82ff0a7e0dfc23e88128ca70d8c11b8a210076291c00c8a99023a24e44fd801b00c619342ad8d5f14fe13a42b784a501660acc1548cfa8aff006c031864f191a049432d857f1ba10d8e24c8e83023a2a6424c867312720acc154803500ae08441b184a91b190d8e52e897b003a194a00cc061000227fc49c8a47046e000467f803515320474241806112f20064031864d0ab602e402a8a211abe29fc274856f094a0d8a24dc10d13b50d8e2a985290dce11b211bc363046e126c05986ca90e706f44f94237823a129454c856f09d2126c01e84990906018449c82b305520494031864f191a155c059821110e602544af835114ba374411b48739532126c0ee81ef00c208dc01e89390cb62972373c4e90542101450e861101b1126e0008a99023a126c373805300aa1294274856f007a24e4031864d1a02156c2ab855303f605cc4e58d4b1472184451e46e7894a13a42b782b3055233ec69084a50ade13a45068000893724e4523849b0d972a741b2899e893700f4031864d0ab6000402a887f007a018c3268d010002015424d830900a6156c5198ded13c9126e24d84a3146515fe1a8896889330024000802f0afe1264365887302260024000802f138a0d944c646cb801217960598000893304742f284ab0012000454c848309d215bc24c8d168bcb1b2c2bf800900022a6408e84830bca00245108a3312ea25fa365c57f0012000454c811d090624e433d86cb0bcb13a42b784a508da12662f284e9054210142a9849914391b2e00b803b02d6018c326855b12f519ee52e832114e5179629480930a5515fe089811d00120004017857f001235b208ec061023a19ec54a42758062005208eca9506c6047449c82750d9600d402b8a470bca2892365c275144a00ec5238939092e371c2f2c99f0ca61b2a13ac275023a19cc0178986823b09d41b18081127229cc01e80630c9e323408e8a5c806f00dc059899a8bc7032c0a5411d88ea24e408e803d092a018c3268d0106121b9c2f185e50c7525a60ee80948dcf10c423a82ff068e375a1b1c01d14b909d6000827500aa289449c800104ea01543738a07141625a40298a19000200d449c80630c9a156c1b1896f03fe291a4b7c00100a604344f24969800200d45278981145a2af400c89888dcf1b9c54c84e90002)))) (q (q (ReplayFast.packedGroup 6 0x2d06784809496772f4c59d8b5303fe2d025e9cbd317ee2ef2785c2c10be53c2600980d28c17112436687150c161d1a570c1b50366069c5704f07885a10bc3e54f05801e002404a4f0395e2065c5dd47f7885a10bc21487f69e030b444394eff80b234c277ec23d0b3e163a778c6cf08950c5e02d83169947328c2254be5896e11b25efc2dd01d507660ec84f296272f7c1908be496073bc45fa81b915e52bf66008afd16062c4a77dcaf515da0c7c5774ecf8596181a38ececf0e3938be71786cc9df30a9414d825a940308f450040c18182034a77bc19303522b9a67dc2d301d5254e4a98cfa8b8317040e44edd801a08ec0668dee99a30dd46684c25847a3b72609c32d18092ba628e8e4e92a706cc4a94ae595d22b92600cc0118260c846124b03863e2c0a600c327065a30026cfc2bd1b3d3bd624585309de712dc73e4ed59daa2faa595c1e103be2caa778c1b3036a2c4a777caf103422eea6adc4891ab614c2776c485090e096a775c2bb0eb13ba61658e730c0d2116216884495d306d40d9819b15d13b9e2128358886708ec158823d08653b9674980949dc7023c00a4cd1847633425d8c48b17611d3e230874e9dc3207c10f88109dbf169c12d4edd8b3e28021f2c3db07ca240a76dc39904ae0e5a706c59f147d0e3e1c78e0c9b1f167c6c74ed986ee170c1e747c1854a0a6c13047bb8f761f0275bc2e90b8a3ada3adc2bb057a1d6a651cca3025939a62178e6902593b5e4f5861c99e717a411c8cf2977f0ab414f826095cb3b5c5df81b915c93b5e0d081a315e924061f083e512013b56590835317b53b4e029805519fd3b4651c82b89d9f1ad42254bd3840207f45e94bf784062fda3ebc46908c216a23e8c3e10fe51f063e087d7043a1f42097c44b194604ba3e6c19f02e51eee3e687bb043e1ee23e6c22304521f325b1caf302262d8a766c25d0b0629766d38a5c820f2dec579810716c53b2e1ed83e11221282e1ed88f482c7003c505416182c605841ae45ab891a16aa764c1790132204a763c10916e5281e50384188487162c1214ec588863542545c2e515153b0e1018bc09d830af42fa4ebf8966341a54ac2e502f20b7421d896f152a09f2339c2cd0ce53af616682b89d77134c67b4eb983e213a424585288b1b16341bc82429d6f090413e4eb582f20b9463b4eb396222dcc0838b8c94ff317438a8a7e98ab31540e44eb1857e273a757c5950db93ab626b857c927b072449e81e89d57160c2e94ac385d22b0a754c4a908d903de17380f69d4f05e440981e91bd70ab46f54ea580922e9c0b9466d85ca05e4752866d0e3a183430785b50a6a3982752c2dd087626cc096809701b63a8e40982ad12dd39960bc80991cca04c44094ea183060842137c26f04213a7e11f82b89517317438a8a8b055a29fa74ec48703e929fe16e8a7e9d3700ac06849db85aa276a74cc4610b550b5e16b8e2a9d2f12142d54e9585c20bda749c031005e0962748c61f15053a3e1698e2a83cf0aec0f349ef8a9e27ba746c4d703953a2e00480d29d130b2c6d286069d0f33bc6f74e85859639cc735c25d0066096a72cc02b0385394621d82dd0259393e16585a50846181a4d9c2dd1365390e0678c9e9c8337bc016825893170c6c4c54e3788d2136a71ac1a315d538c6243848504bd388e29a8e1f812e07a270bc46b08ce175a709c3e906e2327a708c4890a55057e0af825e9c1712d42eb4deb8c2237aa701c179038938060c18e4f00a607a26fbc4410c3937be12c8da702c937b6245852a9af317b46bc4deb841209f26f4c37107d2377621083969bb7120c26d84670a5535b66b681e89baf03cc07680149ba335246e3c059042128662f58a189a93085c10884b1031932fe2108cbe8c0b1094302850f1a91370e1bc84189b7f0aec17a4a8b88760b7462e87151515369e12c848d04b9191e21a83d90c8d369612d848b147d3686212851b0c0d367e16982f49b1f033412e4d8d888604da5cec239173903de22180f7026d35fe25985d29adb12d42e94d6b85c6189c17b4d59835e2efa6abc41108060e626a5c04b009e08426a4c7e91c621a1a656c2c902b232b22aac4b10aa934f625584da952b16d406d8a949953013c654464786de191a547c2dd08762a3c3074d21962e06ac5714d15930625440da89409a270c7c5804cff847209ea4a9ccfb036a254a67dc9430372294267cc04d01f533de266846c8e131c2426d84a70c39336615681f0966f2cdc5754cd7894e174a219c37d083103a621a82dd086603a45474cc1849a0ae265ecaeb035a2e6a58acb8f021a2c5256fcadf196301340804cad805207c20c4ce350312185a64cc217042212c45d7c04f031928ce1768a3297530bac63249b78a3226da5cec0f704fd2cde5718199162d063e22282ef031d2b7e11d80bd04b12b2e15e85f29587173430e4abd8b6a1832557c4051ca20062538c14f03e928ce2a8854f146507360e682bb0d1229c2551c2ed0aa2084c25a89fa949f17dc12e418f949e063c4fd4a9d8a36181221bc4371c252a6635e83d0952b1834547cc5b02592a2e3068e0302592a1e1ff8e36950715343434a7f8c1e32c44d94a798bda074c15c4a718d320bd2056c12304763192055c0ad015529a65e782671719298e02c818a94bb16a412e4a598872339a52bc42106b1294e16482ad049a) (q (ReplayFast.packedGroup 6 0x269c2ee848b091a297c25b805d02ae055447688e489cb139408689e889cb116c3718c8d09ca2624086837f01aa26b2476ca9715422a6c06b8567137a116c63f89888d8b157c2b385650aa62b1a06bc403082202f46f080d68bbb17b42f58be4871301144a68003037a0e2454b45ab93ba2604552438991da0c9c24a81910bba240c00e864d0b5624bc08983888b5706442d582570c9a007419384950bba044c49683899e6a1b8c3708c8d1a021394508893506de0e241a384310d8916ae2f585e70b55240e4768a6d0232044c0868a61136a27541c98c8691db0c9c24a8003032223b465586e11a0224d41d185ed0bd2044c08689b513aa1b5402c80bd1a6204043308e65030226642ae836514d523b60c88327007a00746978d8291b717ac2f48d7e877b0ef42e844e588ea0cb427244c58bda0ad415585e9095e3794108855c827b158c22e4003808a07244d380030546102c15582b10822121c4d28995099a129c26784a504fa131409e83cb116e0bdc46d828911d904f609e85e911b6241c48185bd159904f62f385e90c5e18c409e80fe898b0ac4155827d090e26944e184c51511270e1928aa9135722dc54949a7808a25324d2c5ed0bd63aa24cecd4d1a3922d625481c8916722d429b88b291d30d4c17f48e5821a278a2edc3bd0bb51b5e1968a5a84d711c436b400385620aac13d8045081610440e487cd133a133425284a907aa09ac4b08a3b13da2a240018ab5116e2b32135c2ab056209ec13584c5856a0aac1098a4514461314540426b856a0aac10985e9134a273451a826b075a2294474853911c9269613489a513ce22940ff89d0934b09a41d688e6933b01140e48995890e17b42f5846c916f179c2f484570c5d227e44f894f14ee0c84530489f913e251c1928a5a913f0c7419589488f9b17ac2f48cd68cfb227c54943ef879a17520b7c3930b5101164e1816f02ea0fbc4e181bb00a200b415a8415016e02d403f80150176297c4ee8a2712fa2684022867d004601cc5d343ef82de0c6c1f787cd11470efc6fe47cd82de0c6c1f78105009a270c0dd81911146157c44f8a2b092e16e43e648a3863622dc19485b9114522de15882ab04fa0c6c5158a4d156a09a447585650c7a2ac2451c2b50556084c158827d14de287c5208a6b04d215940ff88a2913f0ca452f47cd9456293455a8ab114c209a40ff84751a9a05c2262c26903fe22921f7c9c302de05d653a831f14bd05be0dd81c103220aac15883ef0ab605d45178a51098a278c44f8a7b02de0a0c1998ac504fa1f345e9489f82ea07040c883ef0ab606ec5178a511a0217a402484a302e61bc468d8d5f131a07ec13289ab0746358455f416f82ea07040c883ef0ab606ec5178a51098a278c2f585e9113e26940fe8041131a05bc29f848f04ca269c562489f838206ec0ba8a5103220fbc2ad8a2f0bda0ad420a82b708160aac2018b9304262afc24e81ff02e2227c1348ebf1589227e55f8a651556294420184110916123455d8ac1072e0e0c2b18577116d13162f685e9008a35ec1338d5f091e05bc44f8abe82eb0fbc2ad819102ea265424b8d7b13b905d60ba8497132905d60c883ef1492156c2f585e9098a26544c3817504ca26ac4ce84b3134f0f242ed499d9a0206442ad8d5f02ea09944c384150bd6102c20185e9082226742ed84ad016a269a4cec3a3061202d44ce49ab83220fbc2ad853f016a26aa4cac1bb144d1316262899500da04124cac3ef1492156c4ca80b5199d26560dd8a23008602d44ca4ccf930e01244ce4b99944e012453a44c5816a13125c9c06d1bc9131626281bb07de29242ad8a27130e09a44d544c580da06ec15882ab04fa236a1f7c1bb0382064437083ef14a2286c24b84c508ea29021f7c1c10376064437083ef152d28de23085d09387070454b489f83f615723e6ca2f04d20ad415584af04262afc0ff889f06160ccc4508aab0752045c4f1849913850fbe3e685ed0bd628dc236848f095e0fbc6678a6a946f122c24686fd092e28c451b856717251bf637e8cab15911f3679c8f3f1e7a07ec79d8a750f9a1a143578d1b0746297c02485e908ea2e6437a855f16ea2a9279fc495092e288a79ec5e908b6157c2ac4f3b94463cd450f4f39999e2a7a34ec4a30326263434e82fc8c5b0b1c3164f3783c205224fbc4fb13ed3cd623a831f1a6d3cce21084c989920e7a137c2ad04dd03ae29c80ea9e63147c2bc4f2f858213f44fb4a338bd228ca097c42f025d3cb61728ed69e570b246328a790aad3c9e02683d2997b02dc5964ae3997a06845714d0d9e4e308a119c04903fe357c68682329e4f30cc1828f269e5304445c64d1b8946346a793cc11063a308a577c24918190536013814c95db2bb418e8aee95c706545714f25881e10041cb4f23887a3882790c41b072e101e20384589e3f02dc1ae418b809e062a745c0111d15204627f88109e3b10746b284589e37038416a8e688c5b18b43014f19845a36fa78bc2bd045a13f436d8dbe8ad315a437986d29e2b0b1c3158a9c9e2705840a280049e2312a41884f0f8a1e3732786c5210b42181a35dc6230d45165e72585970d752c4e589832d064e2f624f0c1d713c110de16d84369c5f0acc00c84f5054207da01fc01b0009001e01f80069c4f0b24713483999ce20e25fbc42d1c5e11225e9c3bf062d) (ReplayFast.packedGroup 6 0x30b46228659179920a620f843f0c421162410c06d0675205621e83ca8e7b06ac0c98bd08dfb10f41e646f585c2342a23dc47b1e6d1bae20f843d08b11b9605a8b488daf078434e46a185d23a9a32acbdd06422f8a31dcc01064a0cbc1958c028c5b0c741918afe8bbb0b0c6b545db8642305a2d5c42f05aa328a2cac32d1a25158618e8b008a5f08e41648e448a5b089c661450588ae304227cc0b70679139e2158448897f0f842244493816e2c9c00281df17cd00960128481034e14ba23fc4e909da085a23cc46108ce14b2073c0cb0e7900f602783d2803700f400d80e688e732cc1728e8088b72c4c77d43bd858213f42fa43af891217dc69a438988fe077c4dd8dc0870f06d43e3430f835e069c5f442fb804e0c0215bc41f0c59067614888f482e306d423c415784fa25841348156807700ec0ce813c81af02dc4bb404585560ac425384ab1512176c5114003870e011400185ed056a10542f582b708160aac20185e70bd20c3c53a8a5f07122a5c1de80d71536122c2948e4d0bba3afc524848f095e289c1098aa5153e067c0ff8d8910422064370830b0ab6206c2de817081af0ef40ee8a5f070e29d41c48a9708ea011400185ed082a0adc205840309ea0ebc55080d7153e139c2b08491097e1b8c37086eb0a0a29242bb81b50c7616042ca8aa5105a056c75f40d7870e29d41c48a9708e60ef42f585ed070e29d4257846d02ba056c1c48a970d420ebc0ee80450006116c37186e11492035c24b8a270a0e07ec37240d79542297c6468989137a2a5c23a84030bce104406b85ab15260e5c1c182fb10b620a427b8eae81af2a5c5508a5f08ea179c552858101ae1af451386f504d218ec64084f7106d035e15582b104fa09fc02e80d688e7159c52443af870e29d41c48a9714be011400185ed082a17ac15b840b080612346ef85dd1d7e11b44de848f095e2a7c2b08aa5144e11d415582b104fa068c134899d10660ebc4a6833315250ef652f838714ea0e2454b8475061e011400182a30bce0ac4239897d09f22a6c1a98815191a1b8c1de8aa1091a377c32a8e070bba21544038e41144e13f44c8894c877b297c23a8815191a1b8c1a98591097e2a7c25784930d420ef436b44938bce215447f849303720ccc4a644f98bda179c77a44938b22297c20185e708222a4c1cb8383121511ce1c38a7507122a5c001803102ca1234550846113e62a6c52f8475061e01142f386a10dae219c1dec5eb0bd211cc1de8aa488e711cc2c084930dc213e440384f70c7513e627c863a8daf2a8452f84030bce1044549839707062144404850310b516ae2f585e907790e1e1c385ab152e1a860da8a488cab12340018165005a06e44a645ab890e0e1c2f685eb08da12ac513819b1491130e2f682b5055617a42a985590962084223ec4b10ab911e60d18a1a870f297c26184870caa11e423e802501920c3c0228003070e1b141bf8d5706021a846808113129a00b419b8d47093616aa362c5eb0bce16a21c3c0c90bda17ac20185e708220e7c550884b070e214c42d84fb08da132c42b44c38caa11f4064830f008a000c20185e70822130c246839f152e1254550838710b6214427d8ba489872a5c24a865508fa01142f585e71492159c261465588fa0c3c02285ed0bd6179c54d848b0a52157c3628a97092a130e5d2837f070e16a4550447d800626f46ef84c306fe0c3c0228aa108fa292436b894d007a007432a44c3937a0c3c02286fd129a00f400e84c312fa21046658a969083000c4208a9b06a6214a420c4870bda179c36285288987000c6ef8aa108fa0c3c182804513e62a6c52484c3090e212c19d83d70bda17ac55489ab0b27132c23644c3860a179c54b833d092a159c421884d1082130c2c984f718ad1bf64de8a49061e1b5e36b80031bbe00cc02282b505461bf454b8da9016e07da37eca9b154211f424a86fd0dc6323440a80b712f9205601188e88daf17b42f3848b0a521b5c54f857115511b5e1b280b513411b162ba8aa88bb709f40d08cfc80971044201839708160c141e58ac914ce2ab40258c408a7b068468e44c58a761504482445f83fe2062025c383074a2442022c04b008a25341908a5e808b011453a430f80060c3c4f9841508060d62187c41508060d6a136c94d064e29d2025c04514ea0c3c0228175009e012c2f685eb152e25ec24381dd08da117c2af817504d9117e15582b5042226842f4855906ca2a7a187c31b08bd09b654b8a49144e2e64252819b08ba2a7a10dca5f15260c7453a404594be17b415a84150bd60adc20582ab080617a415885db08ea0cb402285dd1d7e11b424784af098a00d402d805700a20c3c49b8285043624cc49f896112b209b410188a1115205dc29e85b7175513162ed832d0636117c4a6415792b224fc15a82ab0426250c0cf815688bf000c6d940458bb60ca4196831b091a122c230847505560ac41318db5006a016c02e8051126e24fc4a7895512ba24cc24b84c512b2139c101845f12c209ec022445f8b0209b422f8d5502ed176e1c48a9689cb01446d94389890e26920abc1ff102901162f585e90966176a001c00302ae0c6c6a981570712000c0de804512921b5c53d4157871229d452480030bba05540ab848d0916017425b8a5f134e06f40c885ed0bd223b447286c509c923960c88003037a))) (q (q (ReplayFast.packedGroup 6 0xec6a980e904da00ec25d800301d2072c4a9884a81d32aa401d8045116e157c0fd8003149202dc4be89bf0009035e6b3827f030d011610d80e90076035c5308d53000628240d784770bd6179c53b89a31a6e091402286e3191a32ec17d82fd06fe16c424489951559035e10d80e90076092c22f8477038e296c0d78d370dc632ec08c89471482251406b41c788ee17ac20585e9082206bc6f983ef099a1934542857f004e11dc2f585e7191a32ec17d82fd02960dfc12285b10912071c53e44cd88ee179c4a4895d134634dc12286e3191a0bec1bf853287df06bc23b85eb081617a420884cd07de15fe37189650e062a221f7cd4f13720fbc08889d8899b06bc6a78df308ee100c2f38411092a268c69b82450dc61b846808701099a05bc4e344cd93ba0fbe05e802b0afd092e6a980e8843700ec0748a930646354c53a41c783c22912074c03b01d222ec01d81710976000c0e380e9800600ec25d81c502e20a8c15880e904363c9c12c867d10760a34413421b80760aac158827b000612ec0e28171081617a420883ef079e21a441a88610b7a2a92074c003007612ec0e2817105460ac409c80e91e4e096410d824b0cfa209a074c003097607140b8840b055617a4158841104f60fbc1e7886110d21f1c074883487df102c2f4841111b60fba10dc4030bce10440b7c3990a6501161248ab280772a5c55480030bda17ac2f3821b02de3a5c01d88b70aea3aec5248045099a00141248aa0899b000c15a82a303e622c440040458006069c0d9893a8077179c55485e9008a00ec269804b8c6204fc317403b8bce17ac0b78e97008a120c27085731492012c6a9803a8097000c15a82a303e617ac20585e90822227c26687031492012c53b89fd14b637e4542404b8006012c2ec893b023228222ecc1e1034e2012266c03b1491011600185ed0bd601120b7c0030bda17ac15182b104b63bb40b78045934a11b4255896b0956129c44f84cd10da01144a4424b8006176450a824b135d17661248d08898b120c49044c3800622044fa897303ca295210dca9715520ad415584c5043612ac0df8a63016a085c2b984c284372aa4262893f0bb20ac4155827d020a129c05b82b50546000c0f885ed0bd611b4241821b1492220444145d9881610443e6894d0bb2374c1e5813901fd25362f685eb0bce17a44a6804d00de04fc75d8630929b04ec6a0493f80060a8c20182b10822115c0b783f704b60e7c01585ac898b2aa420582ab08060ac420884c51ade115c0b783f7073e22fc13d87cd1b160f5245fc04f037e0f4a262c40b05560ac420884c50f9a29b413d8d530799131615582b104fe131432cc4ab037e2eba262c0b50006131400281a7032a286a262c2ab081604dc20883cf117e0ad41558211005624fc03783350cb2134c10d84c48cb30cd42f685eb043633dc262c2b5055608442f484c3098a196249fc3350bd2019410d87c2924315d429548bf917e042408889c0917f26b408b89de917725341978a929163258454d4881800622c44408a0e916307840ef89849103078c4b6445f8006001201dc2b50556084c00182a303e600ec54f845f15260cac4a6445f910222c40f088bb08be28c2458c41108060e5c00189f1131207fc45848818822100c1cb8805110222ec4c4403b8006287c533894713f229ac0f0803a9177064c0d4893e916722cc45d8537117d22ce2a0853b1241131626288b290db104420583cb00060ad415182ab09c215cc2ba821303e62924513886d142e29bc0ff8819060e206a537c003142607845634a178006064c002486d800629bc0c98a091426285c1d281ff10d929be4028307101529b62f585e9094e17423e1c84f1032288c3e1416f800617ac15185e7056212140b78e9694cb0dc41f3839680eb07dc0f98075196925be0e7881305ca0ae44b7801900a613d403181f294a30b940e78239070202b40928e2f1d2600547698ea0949b0b8c6fb4a3b855a0a7c12c49bf8356077c4df482f81123b8a39ac82f051a20fa073c0e70e692216114822f1109264e245896680c708dc000401d803a264c0314a35801a34fa517ceb713dd28ae6158b2706a63012511c43718b62332508cc5d1e0127b605482eb194127a660b89e786ca30b24f1c365188d275621f861493a30ba430d499b85be372a16dc42d133503ae16d80ea939b2d0c7618bfc93870b8463b49bd81c216aa439c2dd10e5065e59b819703622f524dacba1035a2bd24d5cb1d034e06546ac49a7834e00124ccc1e503be2faa4cac1e11499264605982169313000c50489f9070628524c0c0b306b525de32285f492c3000c00281e1149124ce15a893292ab001477b8f02929f02a407b416f82de09624a1cc1118460c8458849378586361a49ac2d11e3115a63118672889b15a42264933800607ca497cc1118460c7c61d48ed8c460b1c47645fd9862305c5e385fd170524b60898b5a92170af44e7490787b63372474c2e311d1241611c8dee864f0c9c57d490387b6038c734485785da215a187c30f000923fe210839e91db0b8c17b48e985860bda472c2e30c4e0b1417b48a98006364242dc2cd0a3a180242bc54d042d0fee21c811f06de0fec780485185da31da422c2c31c75210e211839890831b1c38886b5089920de11c82df04f520ce1698844905b07040b34659983a) (ReplayFast.packedGroup 6 0x3b141ea83e91bc91aae17785cd1739029605286aa90db149c6d74755887a1d52434c23915290f1e2d283c683c70bb40f1484f8b2217d427a8a2c8e7b313c23646498c920d9a388c2c31a3111f639e847c8d6b167c2364597815604da0d0cb1703422f5225fc50f08d90fe61f08e4b0b2e1c441fc86b5097d213614382891195212e02b87049093107c30348479df233fa37acb2b0de920ee57b81a1178120b60ea807e904f045c568469b8d361ad4216844a881702a40f441bb8376102a40cc48909d611b20c3c18702c909c61388602900b295c2078c9e9003042c08a8ad6881b0b2c2d742fb85f6330a0d2c2a9081a186a0a4c073029106560ca8bd4832f065c59b8b9b034a2ee23e6c41b07da11623e1c71518ba10ec0968e390c191d561b883e7079d1cee0ac8a388e1b08fc386447b88f607844dd4703890a120c2ff45ed801a0024080440b805a36b2120c1231c7e38ba10dc2e5039e08440c1821b048217b471782b9058a102c65045ed85ca32840e782110306086c1208e3f02460ae4162840b8816204c39a424185ca17ac2f48ca10bda073c1088d1708661464639421b85ca0a7411f82411c7e086a380c2e5039e08440c185e7059a1c0471f81231d3d1c0616685e705ca073c7178cc70435102e164840a8deb266459046e385d237aa0e6c21f0399061e00181868ac304845d4449186561582137c2a504dd09ae248826a8db7000c4cf42038836080a200c61f080102c61f380b084ff110c13f441385da104a362c2df19891b0e20d8a648cfb00bc2d6464f866e22fa326c4251e190536240814c8c8f121469a463b800636aa022c357008900ee243803a88670a8c49941cd859e0732157c2af086518b611e8d8e8c33110466983b904d9183e220826d0c3117f6120858e8bb70dd41cc41e38c42078a261c4c316aa07f45eb45d98bce3af22d8c2ed057105260108963029114ce21f85328b2710fc731457f98ba1c5428445338c4a257a298c42f19cd14264d98e230c1d080e21e83e708b108061018201177513ce21782c113ed05160a2821d1745130e29a89cd040207fc59e447d972e067c5db447795a62d9c1908b64823f047c21c83470d85100628484010c360ff42048c8f053e13ca200c29b054e323c20084f288b727ac66641ed8b9207b2209c54d0c390d662548d9a846f30142fe85db160904760bc8cc480ab0b8416181cf023a01541578e2f04b208dc6a580b3082501560e7835900aa0b84056811d016e02cc71f84138422016419fc33f15b2044c5ac433f82120434569424d842e259c108405586b20e041708c65039e0b0c63481f102b2015451c80a31a91015616181cf05c2286402a80a703f101566928055138504760e7835905860b8408e8a531c5e0ae208ec2e1039e0cfc62c82c306b2093415c82371a96053c12b8aaf081a10142098a5102b600bc05686df03ba0bdc0fd80b3027e084406984b10d7a01641cb845b07d20f5426f8611023a18bc2af873b130625046dc895088b71af417082c305ee0fd419e85731a790cfe1ac84f500320e040f782e1039e11dc23084830166084422d84c3175e1af419f847d0e76133631d8afd0ac218b457c44c388ee120c261445b839e0b84161847701660844241846108de0d6427a8019070200bc05686df05ee15c40f7853503ba09140fd845b098702dc4e2445b88ae0f5c1798baf0d7a0cf423e845b04621a3c65d81470009116e22d8849089a211a23ecae1136a06bc0dc8adc88ef0b841ac84f50032073c1618a19005e02b436f84e91a2e02cc37a44158156085a1acc2c30562000c12c82e105ee006c2f685eb0bce17a409f813906b211dc06780cd0c5e11f420a84c30b2615da261c5eb0a8d10562f682b5082a100c2f385310ae21b7c1ad447d80060ad449981f10ae21b7a23bc2e105860bdc09f813906b20ac400186c504b5117e78d874a86b30ac4001825904b6105420185e70bd23bb42d384890c5e24cc1ac857708be14d426188970e422f7c3aa445f9dca3a4c784440b847229442f580031266193c12d43ef8836324c1f6840f07310ee60eb8f0e8497140c12542fb98be2332155c485192909fe1bc80ef079d09b62e485c308d9092e15e86db05e907e60e781f88437073c65081f9842231bc4c981f083db110430a41eb8596180a0f1c43f083e186406c861a838f038c323418783d607b415c4175887e1562042c1e3010905c65d8835c81b312b464784e901b1055e02b831281d313a4257846c816310f40fc40778bae33cc2e8404589d601dc1a7403b805a20b200dc2b10bd20aac022801b02ae02c40ba80e9007602d413640b1820a09ec058415782ea03a401d801b144e02d424b8171000609b46f28157000a292454f8aa508ee15944ce4157800612ec0e282b10556055a0bac01b007612ec00182b5055607141088187144e05d452441878076006c0b8881c82eb07f44d040e9803600ec25d8003038a00ec00d81711095035e2168976803700ec25d8003030e072c07480d714c612c40ba85e912a6213c2f3884d1032354c2a084371502284c4ac871908ee318400d83bd0771035e01d84bb0006061c0e5895302ea03a420582ab0bd20ac406b8055026e1f0a0c3c1750076061c05b8a49153e000c002898f12f9061e074818682eb00ec6a98174830f17b42f4847c81d3)) (q (ReplayFast.packedGroup 6 0x1ed43fb8a890f4e0f6c16e84490e421b3c63086c709e61cba544c2e1039e2a24549c2dd0e592a263948a7f191513ce16384f292c71df44b1874a85bb0b744814a8785be25943b287a70e5a0b6616c890291df14dc54748df91be23ba16fc2df0f2929462158a5092f3054c0e5444380da02e216fc2df088602a407b8a6512f129464b187b292f30b7c4b2c1390f11251e29a8a26813305e440981e903ae02642e785528a131c5462e8e510a12036c54c47bf85ca346239ac54b14a11aee16987fc8c57028c053801485bf0b7c69345b38e6a0a3c2d942d785ae1efa16fc72d05be18ac4a387b30d761ed24a4c0f901e225224a3c9bd0ef518ae217862b0886251c3668c5d19ce2a2c4bc88ea92933a1400a4947885e112a315c72d088625943da842f05be112c221842f05c21b3462e8a7f19ce0a7c31584f30ef918ae4a3844289e718ac74a42df88862a2454382df0f5e1cb4279875885bf17a40e7842b08961b3462e87af0e5a13ec4a48ce700321dbc16f877a9513110c543896588822592543c443150e1ed421689630eb12a1e21582e10896073c36687b514fe1cb2221ca6308862a1609c872c939f1cbc54289cf0ff1296e2178a5a94c724cc3b247118e5e1b1c3e94201816a07fe3888201167e07fc59c4a538962298a4dace2f14a626d41c845a78172017c71f415f8b4e033c0af4a85857e1c8a0aece3f12e607dc0fa81d31a3e05742364a51899615ea521ce7314851da678280b88e631da446687308fbf14dc3ef471197da2f340fe8b4e8c1f108444141878916061a2cac6270c1d094e1298594898f10ac79742df85be1c4215dc2bb098d0476172811c8c030b2452845158c3e10041658a811ce60ffc30085151cea09b45214a81859639cc30148df8512237a125c2cf049529f62158cde8887110c6934a7b83a2074c1a74a7996a22f3c0fe8bf294ef0f843cf424b843e092a53ac2cf0eb610ac49d8cdf043e225a537c28910f129b614488ea94d70b3c10f8dbe8887110c3c4876512761ed2221c4430f291d76146875c88871e24215844b0d9a1adc2218a6585121dea221c443158603dc29a8a6494cf0b2c2d1860094cb025c1b541d9869a07624fec4a9079520ee016802b147632b20dbc83b036627f20d8c1b1174506a60db81a91771183e2a2860e8acf159c62149cd8a7624aa261c4c31399298646085411255290652084da86d710ac1b5460f85c6183a52dcce711491fc66478601084639c23f7c4410c220f523f3c7ef0fe21f9c71545f98bf21444702405380a6329a52ac11715a523861f088e090870dc44214a4987c22162522c4831d39290618584a707a128c61fe8d64945b2b942838340944f11045614a1f821a2e0a0dcc1b503722bc2504c1d100fd26de0158398931301340288e2088fb0ddc23e48b5829e26222e0c3310b8117f66a985fc8b830ccc2e0452983ee27e4294470d81e21c322fec8b5073511f62e385fc873707244db81c280eb347c03a416f82de0e6a0ccc47d173e2ef40cc8bf488233bbc0d98a0884872f9c5f4832917b5068e15c841104860f3a0cac195034606bc5cd4195832a2ee2413cb630232209a50dc4611a85285e579811115ad284e5098d28942b0b840e782c5190627e423f85289427284c61a85651879284e2b18567186d283e0a78a4718d128260cd8ae693fb066c57549af87fe26bc70c83ca93f307dc24581f08b1b10cc4cf44118822163415c432f865e0ca457d49f5888239724ebc3ff13ad27c66a08cee8dcf0b2437349df89a20ce24eec0cd193d27662d38ddc938f0dc41e5805b1aa1271625483d093831094774436988560d1c1b449bb991231424dcc9ef0c3126de24384d892c3048c6e1408b92c2022c00a426784ce2f1a2d8c5e9039e16c2463cd53178d2136463884c936b29e41a7484d909a236230dc9d30c35231e42688c6936703e40788014918f0a3446349af87fe36da4d6c2390509267e292851308d925864cf8014834325840d049a3950e0f324d0c30b099e0ce22cac00319810c9e7338595064e2ffa2cbc2eb0b2d0fe606583f8933f347c5d6458f86ee163a4cec01306f238124ccc5230b5d246e1f0891a932b08fc2ec4993869e11ac23385d2931f0d3c70a49899476389412f498593d6196a3e1c2dd03021f0a48ececb1239260e2a3857892fb0fb419d4977818608424b9c5230a2211b24b6c53b06d5082e105858b1c1525ae3d283bd0ea501de03b82ad1e5525963138e5c92c7112c64486c692c306e471a495d87da28b243bc28910ed256614688d0886717ac66344158512239a049c2eb0242147c16481cf136e36c450c84330126151c056841492a70ce425989fe92a3073c17581210bd21114209854d15460ae463b858b0416175a415c291051a20aa4a6c0ad0702040203bca1900ed252615f89f6909f213c2f9494795161b3249fc715157919ae21c853b013a2334335836a8187030c49f443785a60aec21b821f18a51a6e34d852c9283089c1678cde927f0164080493b8a8233ea499c2d9013a04ba38cc6670e32183472885b501b6266a490c421105e313246dc5cd1335232e268857c917f108c67185fe91770ddc52144018a8a100245bc0a90ca522c62218e79026d227e0e981d11c09036630880d891073c941ad41ed8a9207b2440c44106e20bbc73c89fb026e) (ReplayFast.packedGroup 6 0x73c1728994840b124460541e7895e354c0f441db868612a419d418f801202ba0a1c273145101e63f480790bad039630f840115021184072412b8b8a27ac73a8a6681cb152422d40d788461694744403180621e52050c02f168101e6343854515061fa417781210bd2160c2c5885b0572076c03c812a8063039401880a101ae0b7c3d38289031e1dec21483db08921b3c36c864b0eb229ac3b286d30de61a2410284ff1e3208b4148856d052e079c3a184bb0286380a102c42907b6112436c864b0eb229ac3d78e910ec906966d389ea81d7089c3ab40e58062028406b82df049603941ed884081371114054854d0826026c32940e5888a10ac22586cf18c203ac3b180a90ca606943ad889110ee27dc3d2854d0826026e0f482190dd100c616f80d70142082c3d382f304f2026c125803101ca1d92018c24b02420b7c06b80a104160bcc13c87a701360b343ae81cf0b6200c405480ab85de25dc329403182420b342d881cf088a0bbc219823f154625cc63781f30062165c055826e81370f6c21484490d9a1b4c37986b70d160b3c14883470f5e089c4a0853b12da15ac2268289052a0d9c04d8471040a0c1c2a140e585de04842f480e484f3111c30f885b0a3a1004166814105b61fa43f8858308da12142be424b831e0282105c7b305be02843d3842907b611243678c611d8213d4565859105220a343b786cb0e85063e1798d268257058c32940a18f1204e406b812b0142063c105824b07b610a422486cf18c21c445288903052610a444989f71129092e2ee80d6831f04ac05080d7031e082e31188e8831f0b7c0c741a58d8e1ea2095c965088e050405080d711da0b7c06b812b034a0b4c481829308521ebc4fb87b2834b069431181a5058e10ac6c3820a834b1ca4217844b0d9e31844b587a882570694476842907b611243678c6102561c4478d89628257189c21483db08921b3c63086cd0d723174125854d0cb616d438880e302560ec404b836503d209e45c8424b88520f6c22486cf18c21c44119c2d90ec90696476818f8856112c3678c6115121ea2050c24b034a0a6406b8d2705de04842f482df014203960e780a90756194a050c2df141608cc06b8d270592063c1b588f50852112436686b7082a053c0728369029e111417782c90bd20b7c2238653014202cc6348a7117062e3415685f707e226d413040e581b6039432988d7113a025c4b6436b9a4e035c16f8233088e18dc3f486871c2e274a119c0d71a4e0b7c3c1842907b6112436686b7059225440c7855f03ba1dcc07284150322053c119836995be070a119c653012e0dac1b48b7704662de220ac77305161ce216dc61f10b610043f48687095a39ca15ec5e905da02b40e782c910ae38cc05182411c7e222476842998272015416d82bd0e590696125884d04960a6416d80d711da035c09c82df034a10a41ed82d312063c6c14988eb13ee1df216dc2df027210ac105c44b0d9a31743bc8ce70e5106960e782c505c617a42a6862710a2069430b820b0b610a6612580d711da0b7c06b829911ca0af409c82d387b610a422486cf18c2273a15ec3db085211243668c5d05b2296a14ccc51027210ac3668c5d09e62334394424b81ae17a4223824b04722a1c02a85610281029606780cd1bae0294329424b8496035c16f82bd0f060f6c21484490d9e1b3462e8299012e02a40958724853331840e7870110ae0a643b542bd84960b7c3d3813901ae23b41ed842908921b3c63086cd18ba073c1628d6b05d2273c0958097042228540c18e3f048208fc2d8424b84961e2409c842907b611243678c6101ae23b41628d6b0eca0b644e742998f0e3ac43c540d78f6a0a6412580d7129a0f6c41985bd0ef60f6c49c86d90c960b4c41985b5057a29ac6df82290e8604743b242bd92760f6c41985b505221d2408e873284970b7c3d340eb8ea6092c3d440d785320b7c06b841507b620cc2de877a81af035c4a6829905be0af407582bd07b624e4366871505e61ebc16d83db0bce111c31a86bf07e22adc1c0876481d7147457483db106616d407582dd85221d0a15ec2bd0bce0b7414884f70472179c164896f11790b76216871d05b913de300881a85bb0b6c48f42bd888e2ba428e891d106616d4075829110c103ae0a78a710dce21fc0468cef1b95035e14c82df09ee035c169842d082a0f6c16e883317ee16f429a88eb057a03ac3f589ed114d0af615e89f714d9035e4a6829909ee0b7c4e180d707b60b4c5fb853505ba140414885b71d6a1d9a2dbc71f13da207a280c3db12721b3438a82db1251035e1ed89390d9e318421682bd13ee035c565829109ea1644365874089ef253414c82df152a0f6c41985bb0b6e24e436c864b0d9e157c49d82910f6631840ee82bd1b3e17d411a84f70a021b743474a95882a270e21682911de2318411c82c90e7e053c12d859115961ea24a6c29911430a343b747d993361b1451a80591a6237ba31cc185138513ce4508ce70fb10a663da84f305be18e43c1842d07b6112436686b70e2a1b3c14c87868c7304e431c842d07b6112436786cd0d6e1c5416e82990ff118e609c842d0f4a1ca422580eb0d9a1d8c62e8ce715161de21d5cdc712990a662f083470a6e31c4715836707560a6431c4a898d8e223a279ca8705be1e2409c84f290831d6442087b289e7))))) (q (q (q (ReplayFast.packedGroup 6 0x17a434387e90a9e15442eb859f00620e8c2eb8589141a0dfc09a844702420d442108a0701d602f424c8101006a0e5c1fa831b0039113653688f6834b00c40b180ef074609142b680a5088e030c0d283db1865069621080ed0baa309417583f500da102c19e815308fe313a0a9c4cf09aa11b2076c179102603cc07681d502a600520b1c0c3078e03ba055cc9b0d1207a2052c2450ada02a40b1865301861fa4122856d0d0e153c07783a3015615442f4856105d61ba4108829f03aa02947438e850b4600c2052c44d014a0692226ca0d1c1a175a0b1c2450ada02a401882450ada0bac0b18137081203bc22680c303f20f1c2f6829f0c09197e1f283f50cb72e3c61383ad189517b617581f9026e10242f682ad0c0b085c6398c7d14ad17b62f68da5146117b632f8a30878f0e8c22383c682c7058c01841b79cd6057c35a4163889a09142b682eb03f2058c14f821100b23524076882f0c0202e46eb835d02e200ac32f825e82c709142b680ef0746030c22685a303f20bac090840b02c608e407980ed1af213cc417865f1bda196c05c8f2704c1058e122856d01de0e8c061844d0b4607e42f681631dba00546588059036e1a6a2d1c1f905d6048422383f11d961a2c55c823901e603b43df882f03aa02e46eb835d02e200ac32f8260889b030c07783a3088e1afc1e3c3f106d73b2c61940c3818600c2098c9ef06e61b02055c2ad047202aa061c2450ada111c09c8635116e04c4122856d088e04e431b863501860dac07783a3048a15b422381390c6e18d4061840105d6168c2f682cb19de293c30240c3848a15b405480c281b3109411c80d91d11030e122856d027203bc1d184470c6a194c31b842505960bac36985a51c9e19341e38e89089a030c36546d3888e18d4329863705960bac0fc86050d1608e420a415382a6396451d46cb855a08f44f782128d8f17a42f3862e8d831c5c77e89ee8d7305f426781c88d573bb4384469b8e8a1d0426387328d1717b474385a3855a25da0cccb0302e20662222cae50d7a0cf2209c3e91c2616f4066801481ef093c76740ef806209142b680ef0f4d026e05484450136215c2a684130ca60ab414f81e90daa12d465c825c81eb0b2c28d8da10b4616742a383b903d215dc2558e7281df02a41758d8d01ee03d4077882f0c0202e44588069005a00ac51d8d48881702a41758c9b08161a261088c7518e612bc6ae41f981520bac09081cf059227b40488a1903f1197e23f8e108cb71804675835d069238442958f330906033c066833d1bae32c2322c40914620d6c05b847f067a120c295461f9a220d7230ec65f02ed18660e782c911110076608801d1621185e52382108c0b109476789e10b46167473989ef13f612d4205460183aa2eb22dec3711c8516ee4968ada8b6f188c35f418983122f022b6ca630ad90bbe2178f1b0eee1d2c47582ef0ee9165e78d877c8b17150429d87fa85e70bcc395456d80ee1cb221bce7d189d0f863338c61109d0f7e51188fc877b1574252857c85e71c841de872e85df0f7c167c645077909fe78a80308303173c0c086c4843f11a474c40eb881e23fa03cc1551dbd01de4b2876f0eca10dc018807700f202442938a7105b901e603b8eeb00f20b3c0758a7c80ef09fc16483e105de17a41798121088e18dc34387e9095a01dc3558a6481d7087c07543e184fe1454018427f806209fc21582cf0eb61d643d3821f120d09fe167875b0eb210ac10f8cdd07ae0f8413f879e8ad703b4668427f888a17a40908cbf06960d241b889d904da22044e3827f0a87033c490451d8a2e15f221bc5430a3a10dc17984470c6a19cc018451d886e00c428e8dae886f1ed421b87588a871ed453a80310f661a6c3d782c905e6111c28f8e1b03a6150c2ae84a50c6615f22a1c6331e611456048851f06b914262e585c51cfa0d72280cceb06920d74708860e89ff2c14197c32f049513c602d80fc831f002c0c7410f80d6019c00a4107820e20045ab810f15a1040e00480d081cb10642fc84f080f3187c07282cb0d0e040c2a4807889ef028c73b44f3905e0d72218c2391dda136c69e84a70d890dae16586050b4a393c326843101520daa218c957140227ba1b5c4330ca60b2c4fd81e90daa10c2163c93704720b1c2d28e4f108a39ac4ab80bd1c020dac0f444c981c62a3a200c425023a100406c8ece89233b4421285a5019e1322238c0a902f2204c764840b08b7075c63c40d985960bb42d180d8889b1114287852108023cb43f489ef0bee358a219c4330a1e14844dc826d0897167445d4433884a3b3c4f089c10b46154430c40d98b3a03644f78cc507720614739412d825a317434b8f188863193417684250bce0ee410b81e9055a0acc0be8a2519c60dcc1cf40d9884a03641dc89ea8803143c29089ea850b14844e0424d8df60a120f6c2a502570ab411e824c8207187c0f6851481cb100430f80e50206172c09544158bee36921d8c93f0a110eae16681cf03e631bc17685e9015a056c36f85510a9e28cc2028ee886d7028c00a436985d233146e58a530c390c4613688ba85b710c436042d99c7e07d2169ce6b01810a664f58968852f167473a421984320c4214acc9b03d109e6022807b017109ce02280b884df0b3429184850c0d08161028c2c8497301c614832b160d08660ab81e68417) (q (ReplayFast.packedGroup 6 0x7240bd817d1d0603dc27b813684eb111c31781f9048a15b401b83f104ea13846918d3d03d2029c05a8e6e84eb00dc22383f10e862c0c05b8171061d04de07681c9002a28e4768817d1af235741bd8a4281f331841794037888e1b1c122856d006e10cc31b82c3026e289c46d86e301e203e401e87be826f09142b68037088e10cc31b809905861104363801d026e09d41fb827b09b2120c7768e31047627c47458cb7105e268a13dc0990586110421980ed030602d403280b70dfe180451c801506f20f2c1e689f11d9909d609b82450ada00dc22384330c6e0264363801d00da060c26a827b055a08f44f7846d1c1e373404b84f504ea10bc435844905260b543678c610bea1df213dc137048a15b422386c7006e10cc31b806d0306135404c82c308820bb4139846b0b860ddc1888591050a09ec1e74285826e09142b684470d8e00dc219863700da060c26a82ed05860264139846b062216442e18a4d06ee0cc43f7827b81b609ec2178e6908920a4c16a86cf18c217cc3be427b803a09d63978721098e1caa139c5a9144a2974498825a83070b0c17680ed139607240bd8e83030608f451c89ef09ed060e04c82ed144a0ae42e18209149904de122856d006e111c2198637013204dc1fb84e10d362c0c05b8baf0331058e1778596826f058c2318447048a15b401b84330c6e0b0c09b8eed1c62131411d8e8b09e504de0b182450ada00dc22384330c6e02640c0823b03060d74502848b04be034c0358136830702dc417830d0679060623284470c6e0b0c52e8e8b031a06046d2835d016e04da0c0c48d13561a6a0b1c2450ada00742238037086618dc16182ed00a602642208709024229344f78377079e058c1fb412185da18442e1812082c709142b6801d05860bb40298441086629344f78377079e0f541998137888a1a6a04cc5510b92293201bc4470c5e07e431a82450ada1b1c01b8137022602640c08179016a13640e44137847210941708113036206040bc8cff09ee0ee44a44113847207e421282c3082a3a242ce81130b9e1cf2089c23905c20b0c362899b030a060c0788a25007b20bc0004037806e111c31781f9084a09142b68113007a138c26c8c67095612a40f48d95130100f6122856d088e18d41708037022600f43178425058600740768137016a019405b860106ba0d6c51c8a0504b609740dd89f103d231ec7364137888e18bc0fc82450ada18d4076842505c20b0c363801d0bfa07240e584cd02f605f474180f709ee0ee451c80151ce611b412e83790b1e27c41e685b5084e112436687150fce183478d88dc807b0074122856d09c204dc58180b5016e05c464c8199007a28ea09bcf0708921b3438a813707621d1a089c037088e18bc0fc84250c6a09142b682c3003a044c03686b903620ee4739846d117608f42da825b068606f470f827481ef31d465780f71449044e01b84470c5e07e431a82450ada0b84161801d00a6058c13983d11b3a2c0c0898ca9135509ce18586bd09b62b9405b8198806f111c1fb862f03f21094122856d0d8e007401b806d0d7206c41dc8ee91ce611b427a823d0b1e00641dd8a070b8e16d4139809704eb09d44cb886b05aa1dfa13ac42b08921b3438a87fd18e21fe20d8c06d0d7206a665781b0806f111c1fb862f03f2109431a82c3048a15b40d482390862105401b83b91dd206142e786c4806f00dc27c835c83f311842318284835309142b6801d088e18d416182e100a60fdc317842502c606a413a82e109ee0ab411d8213021e34f42224163848a15b400e84470c6a0b0c17080530c5e109478384490d9a1c5409b81f902c60ab413ace89077217dc2ce8e731dce28c41ae830b081e02cc6b683d483f3111c31784250c6a09142b681a985c2348c63a81a902ca00dc19e80b500ce02dc6a4835d140a291a01bc30b006e06c662785528353023c035835d01d20cf2029cd411d0e0ab40298dd0834b27bc526419785da08e43508cf302f2047467f81d51be23b3208dc2750235058e62e8a7f107104de3e582d70f8904d627d835480bf01940bd805e8243357450e4113867a040605b817081e703cc0d48d2081e72fec0d88af681df3c7c0e440ed80d225e204dc11316e5024e32c81c10c2d007601882450ada02a409080ed026a08e400e809301362a0c2af80ef07460bac1ed810117f203cc0b18b8f0746312c4d683ad1936309a079c56b015203cc41786010a86375a080c2450ada02a409080ed026a026c00e80ef08520e8c223810107e903b60768ea28203108408083730b3e0e7c61285b508ca15ac04980a915060bac51e81a5026e102467580b7105e060c02f81e9066214d40cb860a834b1ba430b416383f62c5413d80b7030a2cbc0b88d77000a31240d38388826b03bc1d1844707e2026c1b54121803a026c122856d150603bc1d184470baa0f1c612810107ca0fd461941018e6a39f446589828137026c01840f597060eb460b40eb855a01e46ae409b848a15b405480ef0746111c00e82450ada03d404d81390c65030e7638b8c803b09142b680a90039029608e817916ea07a200ec2450ada030c05280ef07460bac00e8653026e102c75185d501d61afc080803107fa0bac0fc864482030e8c223865e81d70e8c22383f11d96196a00ec2450ada030c052819101de0e8c0768163034a) (ReplayFast.packedGroup 6 0x4ac05683ab0c5613d429181ed003231920a0c2e51cc104de28b88ca82630f5c197412f8a2a0582095c08d0c310486091820a823b179c2fc411b832228b2089c3fd135d03e616488b481ef048c4ce40ef8bd609c2076c6f5000903ae3de87e10eca05b410e818881b3162c3ef40c98dc209aa052c74d014a1daa055c7a305761d42052cf130e71024e3b68e2b0ee101e65c58c31074e308202fc1b917d206cc58340378bd20bb405682c9012200dc71785b0806f0b240e78091011218640fb89f90156005200ec447048a15b400e803700aa050201bc03100be01e401b8093014a0f5c06485dd14ee1d643da82c1109e318438c40c9814a0f5c049807901921d643bd82c107c214c2064c9bd11c102960498037048a15b421784490d9a02642ee8a8b0f69026678d877a812700743964079806e3c543d9405f803a349a01bc0370061014e1ba89dc806f111c00e8141048a15b417082c305ee00dc22386c7003a09142b6814100a6017c049823905c20b0c04c8179023a33fc35080790286029c2f2409984720b8416180891dba046c30885c50b9638044178001002a057c5124093888e09142b68037003a0504029823905c218bc06b8179023a0b1c67f405f84720b8416180890126289c46d80990a9e06dc4d94053888e007401b8141048a15b417082c30112017c1eb80a507ca03fc0298cd10b6e043c280833b068602cc64d821103d20ab47768130814b0b8416186c706e2024c4ec80a501b203aa044c1d501460d2c044807e8157029c095405f806e007406482450ada111c0a082c305c203fc029842b0b6e017c22486cd18ba02ac78d88eb098e1d2a055c7a913b61df202fc0f91a09014e66886c70c5e393c2d2805309ea035c735825d04b6006412981d5002a029c055805e81b3026406c84d881d7026417082c301da060c05a8065016e3a0c3008ed1002a18b407540d9813210cc1708de907d2384c2cf85010b7a03344f78d5d0dbd0326122856d088e007401b814105860b84049843309ce007436780f908be10bc78d877d059e23aa052c099024230940d240938d8e18bc72785a509ea143c00c805301ae39ac12e82b9019a075400a80a700ca05ec49e40539c9e13d400c864d055a04ac05180a70166124201bc03700a608e44808ecb088e1b1c122856d012610cc51385cd0c6e0474362899b0586292421882091d0e1efc0358d1481273b2c00e87d1088e1b1c122856d0c6a18bc48d866d0225014e00e80370fa2240476584470d8e09142b6805300da024c2198637058602640c184d511c20b5405282ad047a27bc7078097025d02967658441048a15b4176801d0fa20f5c13985ab0b860ddc4b84093920201b4122856d003a1f441eb84470c6a18bc48d82c3084a1ae40d880f70b6a3aac2e98997047a025c12d81e9037a0d0a029c9011d960f5c2238a4900a60bb421984410c6e026404980a5016a02dc0be8171175e185a052c2c3088a0cec7768483061a08ec27940938e1211145d7809280a718d431782c305c207e40298a410126111435e8baf096a0f42049cae5135601ac0b24037806e0074122856d014a0bb40498239019210040bc811d19fe1c5c51a8e551c023a0c0cb40c9812608e4223803707e2032431b82c308621a6c58180b702e205f412d40c9812609142b680d90149024e122856d014a0bb400e8447026e032431b82c309ce1b3c63080ef02aa024c0bd816301da272c05b817d016a180451c825a82fb28141ae4163803a13540b182f2812705540e281c3090a02d404940ef888e09142b6801d006e029409b80c90c6e0b0c17683f10d8e03bc0bd817d030200040cc80a3016a081c76880ed1cde13620c0c2450ada39fc0be817b003a139c3678c61088e0fc40478089016e03e451c818109b20bbc266878e830309142b68e7f068206f40c0825a833305f40bd84430c02000426c80ed1da2075c295835c81df007405284470192139c36780ef012e066443582d50ef5066600e80f881df09142b680a505da04dc365801d006e111c064863709ce1b3c63082c307e207a42a88c7d01de1364410831901f23a2c12e81818b22165c78d8f0b0e9504de122856d014a0bb4223803707e2007406481370d7a066405a80b719322ebc0b887d7148d04de00e80a5088e00dc064863705860fc409b8461030202d46cd8199976a06620c0c037014a111c122856d003a032431b82c3026e118417683f103d2084430982ad0d56369c0c08e8b0d360f4c5814137848a15b4176844707e21b2c51f87d709b604dc0cccb030d3504de05b81990d3503263118140814b111c31784250c6a09142b682e1006e0074064813702f2047467f80a5146a33bc05a8c55108904de11c82c31d12167408d85d1030a20dc51a8e86823708e416187d88193111c31781f9048a15b413a80c9023602d4036865918ce07a208dc0c904ea064400e803701fe1754223862f03f218d4122856d05860fc407b821909b205f411b40f783f210940d886b9077211b4739823d14860b4c12e40c984ea00dc2ea84470c5e07e42128635048a15b417082c30d8e007407680f700c202d4032806d016e180451c835d06b628141a2825b04ba06ec0648137003a1fdc122856d08921b34368857f0cc6046c49241378fee111c1f887f308921b345468a9105b61fd207bc0ed0396))) (q (ReplayFast.packedGroup 6 0xb7c0de826f036e015c1f68e1d09b2119c43682cd0bce003c1a780b308ae113c71780d9871e180a043c0d901c622ca02bc1b705be0b34187823301e6021c057805705de0b7c04381b710da0b342f380b308ae113c7178c8f0a220d3c20c8cf506fa0fac077c9430f19021e16f81b7059a049404381d103e2176422b8603049e03ba079c23305de06dc70e82df059a179c15382a901e6021c03d89f908ae113c301841919ea0df42d783eb076631a427081bc81e708cc177818f036e02bc02b813f10da0aa40de81a501e60bc20d2c2df04de06dc16685e7087e1884647851113620d3c30a841904da395a079c307037a0aa40d2859d036e387416f826f055221b42f380d30a5e138426d83eb08ce03ca0d2c1b705be06f4137886d0bce16bc6ec8585069e0692187c4570c050bbe0098011015d031e207834f018e095c6ec41cb82a6072a104c2ef041105460a889a9031d0c1e16f82cd0c060bee22b81b680ef01dc1a1878c851f0a3c47a42f9819605f4113876485ef1e34270807685e704445c242bf857e218a177c1090222043456a42ed83821382175c3bf03790b5e469828d11ed0b2636185f704050af6582811115b105660a7815909c2351c0de42b9881e0de4504801485670c1c3c641998b720662147c3d911e50a2e13f82b284bb0b2c3148a9c840f0ab469941ed80da081a0dec33d064e1e320dcc2f90f1905ee284896882db147c2be415b87fe101a0a1c28f0516231209acb8516fe0c7c5c0411f86a62d92079c34f06fa0692056c2ed1ca5015631486ea806f015c672401d859217a415e812b05da00dc0e78143015a18ac108825d03da05ec16b80590ca6007409f805511f61df439787450f6208bc0708b7880ab0af401b814305da04ac2f480ad0c56073c164825d03da0b5c00e813f11be177c15e803702860bb409585e9015a18ac65081cf04220b2412e81ed02f60b5c00e813f087e0164329805d1a9605b40408cdb00aa1ce43c3872509f6006408f8a3306da056c20c81f3083602a43c0836f0f061fbc079405594da04d434a890a803b0af40d8812b0bd20bb4056862b028600dc1648ca102da02040dc801d09f60d54359870f121601540de41ed848207b203ec07d0571079e0f386fe85c7119451b42e18422116c0f442df883e06da16dc2db05be204442a42df89fa13ec40342db921a2034281886485af0b9471642d581c62df2169c13f036d0936172824c859f12746b4417d82fa1daa0c0c20b03022d940848b7e83030c7c0c08109170103be3018c8f01de2662163c521097d0b163938f010f210b0e26d81db09c10b063f683df11590afe14888f684e7149469c409d813a1d82018c273006223e2159c27b107d0ac64f5828085270ba476b4285946a351a13fc2910516236213dc291051220d213ac537118509ce018853b115d09c642987c710c619ac40e426b8566227a12ec1d1010e01fc1a6852884a70a34469424b887e0a9c0e781d30c36379a11ec5e107f5032e46980cb0f3907ae20f81ea846f08dc5768af2846f1954195832517b108ce09d81b6843b0f144c9841884172e140848b6a841316ec08c8117159d000e158800304b1081e26b81c883db0b2415c8ed10e7602340ebc29d19b107562f38ecf1c9e360200ec01d0f5906f600e8784837300743c941b7803a1eaa0d8c01d124d0696227841883132d940c0cb6b063e2d9a0b6c1cf1d7231ba0b2c6250d45058e0058009025602ba0b0cb811e222e120afc5cd030104e668f8c68826301fc087412f87320cec1ba84f081d7357410b40a98906127a052c4870ddd026624381c109b901de27f81311826092a018c5410349007600e876f00ee02643d982bf00620f5c53b8189085a3274427407782be00c478a8077031204e43d7872d0a6e2a3c070828f0ef619b43a1409981320294542828702c1026604c80a5836e01dc0528d2d129e1cb2052c1b1006204bc210807705ca03ac0b1816508e202940548091039e27b41088c7518e6345c4b3834906c10596075816c825f04bc0b281b78272062439680770cda0a3c3a14165836e00c403b816501d6058c6938471014b0a340528030836f01dc693894f03630a343c141a58a6e22aa097c28d0f020fe43c54077825e04e4097815f00ed066665b8576831303ac3da418193660f3a075c01d01d61dba0a2c22705f503ae1468789028a00c407580370ede03ac0a280310122073c16281f709ea060415f89bb0be906060a2803101d615a4048818905c606042a8863881d723b421580eb0f5e1ecc7978758832f3ad40bc8a2e8303073c1628c831c5e16320a2c139025f1d94499872c81d7007409c862701d627d4097816311a104be313854d13ea00c40b185790a2e142c4c2828711cd03ae0978a630c4e00c40c0816305c61f3c3f286a3032e03aa097c627006206040b187a70d46065c09782870289065e33482df0b2a134c28e4189850e1df20c1c3751cf5060616280910cf60bda0bec0cb0f0105960488527059a31ba0b1c163003a1dba0b1c17d02c60afc1ed842908921b3c63085f509ea05940af86270af21534119872c82fb0f6c21484490d9a31740b2872d10e61ed20b6ca930f69059609c815e828b1d7c3a581450e6d058e0af827f0f650586146877282bf0a343c440d98b1603643ed415589c230ea0a1c5e905da) (q (ReplayFast.packedGroup 6 0x1e320c7c31d0f1906264cf8dae82bf11040af418185be3a22063c423018d05f602082ce815315bc05440a5895602920b3c2df1501058e16f8ee882bb09740db40038546000a0acc1eb036d054616f8ece827f18944ea413b85220a341448822823f2db408f8b1a82732ecc7888076826b247c47a888f05762492097c88b122a243c15d88f082070044081412b801a3a6a090c117145504766a981c4821708bc11682270ffd03e61f1878c81ef323c20685fe81e711f42e38cf51cda0d2c4d940e588960b1a068c4a5083e115c381844f07da13642b785ff117e0e2c73d40cb80d2019400a408780260342006c00d002201ba03ac28b070216ca022c3ed07261e345d98188801f179c16682df036e387402280b700ea113c22b86730c06323c288800f1c5e0cdc27082ed00d201940f88d1f14f603dc1c783f2801f01d402282cd05be06dc22b86030ce6323c288844f016e38bc09d85e7010e0f9c1f6838f07262ecc3c6834f001e004c07e8180810f021c03a8045059a0b7c0db84570c06323c29180b7027e38740658e4903c6092c6c981f10b5e053c14540cb810e0b3416f81b700ea115c3018c8f008a02d405b813f1c3a32bc2ac8e71039e1c04634828a810f0b3416f81b700ea115c3018673191e148c2278045016e38bc2f3808703e2075c53d826b071e33d42d780cb00d6030412c40cb859a0b7c0db807508ae180c6478523089e011405b8e2f0bce19cc04381f114f60e3c67a85af12e609ac05a83f307660ed425c804f10760ae2043c075008a0b3416f81b708ae180c01680870196080c0728051062a01bc0a78e7081cb24bc3c640cb808a06dc043878d00ea115c5d9892e810f06dc022813f00da021c724828a810f06dc03a83eb008a01b4085407590da06dc06584511052011405a80b7027604fc70e82df059a179c04380e500d2019403682b90f1a09ac63481f100760b5c426870100ea090a072c1b710520b7402280b5036e04ec09f82c10e020a2a043c087036e20a409d813f1c3a04540794087836e032c2288829008a02dc072808701f200ac08e8065027104760db810b827604fc70e82bf05ba23d43f6810b11f904563d3872d0f6a042e07188ee81f3021c2d2839c810f011405b80cb036e11440728829027638741668e9b010e0e742d085f703ea07dc0b380651a3d039671782df059a179c009837501c9032e0db804505be116421e80cb00da1e345d98d0c81e7243448b88f712561fe411e891e819706dc09f813b10523874022867305be116421e80cb016a0a2c380855904e20a4414780311859032e0db813f0d7e16ca046c2750a722732043c08d00d201ac0168a3503e21e345d984e1039e062409a85590216021c61640c78b36279205fc2c300ed01d603a80bf044e226a05fc8990fc619ac4644075851a0b0202bca17023204345bd404580ae01d4022807b857a046450f407580f601d443682df036e0b342f3843d0d860dc416485a504d619f40fb407b80ea06dc022813b1c3a0b346988a3501fe016c2d6833b0b4a08e40ac825a80af01d416f804500ee09bc0db813b105238741ce88430732176c2d2815b027e17dc104812f0cc203fc3c68dd318ce1c0411b820508ee00c402b856304a501d616f804500ee09bc0db8e1d00f612a426c8075014f39bc02d80a39d16082203ac04505be01dc13781b71c3a01ec25484d905a6136c09d882910da0b342f3843d061a116403a80a3014e03dc288884901f23762053c2411c7e03ec05c81510c56347c1788c690345028e02281b705be10f422c807704de387403d84a909b20c3426d813b10da0b3406a80a31c7e034c0a880b8814706dc21e82df0bce03dc05f81d31c4d01d602281b705be10f422c807704de387403d84a909b20c3426d886d0bce01d407b870d047e074c71380d480eb01140db82df087a116470e807704de136c09d82cd1c7e057405c815108fa17dc03a407b859a0b7c05386030c0e011419d878d036e0adc03b826f1c3a1364252807b05ee04ec05180d508ee032c0be80f3022a1144063411586761e3411b822701aa02cc0a8833f018a18ac3b240f386761e3406a8477046e07a417c40a385be011419d81b700ee09bc70e80a309b1031e02282df06761e341b1886d0bce106413c811c814f011419d82df00ee09bc0db8e1d09b239c4051c2f700f638f202bcb09022a30aa022c1b700ae0b7c1668457191e02e40f7808d0c0613d400c844f0bce01141c784190182148c67a85af0a2211b41db807b04b208ec15783b30b4d01ee25b84ab0379015e06380d900f6015c05382410146073c43682df036e0b34046812b13f231bc22b8511131e180a063c057014e028c0db813f002a04844268057014e028c00a812101e6036412081b7059a073c119886d05be179c7688a39041e031c07b80ff08ae3aca063c057024201ec05181cf046621b40db8e1d059a118c2338511109207cc33780c7029e03fc26d82ea81e7036403d8057014e090405181cf046621b40db82df059a179c06a8163147200546f880c108320d3c2758849018e07ca06cc44f036d01ee02b80a7014606dc4368e1d05be0f9c1f68219037a09bc26c8467069e113c12082df036e0b342f3838f061d015e0db805707ce0fb40ab82df036e015c16680f3048204ec2f380af00f6115c22780d881e7) (ReplayFast.packedGroup 6 0x230210fc203062507165f081a317b504ce5b381a316c90486090813304a104861b6812105f601dc12a85f702420b5c17582fb1aa61bfc70487d7043e0dc41bc8d511db60714793436d82420bec1b6438b98522f9c5a48987178d095609082fb04aa15c41b6832300ee02d46a9837b83d21d9459d836f81f21e7a1b6cbb300ed095609082fb00ee092c37f412185ae0bec25484830aea375409086ad1e220c8c65b8dd30012082406083ce84a30bec0e8414385f6069405a82fb182e2d240e8814313cd04ce2ba824b036901f605a814300fa305c4f38b4880fb02d40a180b705ae0bac00d80f90f4e0db417b836f0f3e0de4191898901620d541b8802b0b5a02f412882551d5604cc4d9800100f90dbe25384ab016207a40ff88b886db02dc1bd81b509c20dbc1b8824b00d233bc08f8908824315d4271411f8242047a0e8c1d106d908861108be686b70b3c1ae835b0aea1024176426584660a12123c005048e2da20e8c1d1180e063c60c40c99816302460381d11aa609942ad80c883a30db40e881e317fd0e2673d81d886fb0b3c0928c6c86f70c3c0da81e513f90de61b8834486eb0c3c76c436f836a07944e2422197c2063c5ed410b8216200c110881686db301460b81a3185108663eb8d44836f08640db436b92ba06da1b1cc91036d0d8667681b682f705ec0db416582ca06da1aacf23036d090612081b6846f08dc0db425384a606da1a7c6fd036d0d1667081b685930b240db40d181a206da1a1ccd5036d04fe09f81b6808b01140db415b82b606da02ac055036d09ce13981b6868314140db433f93aa06da19ec849036d0cbe3aa81b6865b1f340db432b9bce06da194c593036d0c9e29981b68407080c0db432587de06da058c0b1036d05d60ba81b686471b0c0db4321905206da18fcf21036d0c7678e81b68637257c0db431992d206da18ac97f036d0c4664981b6861f10f40db430987ce06da183c3ed036d0c061f581b685ff106c0db42f98c5206da17bc625036d0bc621f81b685df18840db42ed88b206da175c455036d0b7622981b685af11440db42cf883a06da125c24b08f10a660db89d109d20a62166ce170c290b0e5f98567187502b605681b6852b366c14a42bd9a622d9a15dc1b7083a12944d88c4f0aad0ae60db841d094a06a2154c815036d0a5e0db843d096a12dc1ea428f96fe2e040d18b8484df084c01b821084d3120c4d2425b92fa06da124c0b515c906d6270803f09b106ce12f8ce9108d066e5398be10366066c5e241b397c2069c0d981b5000a2c0431d8c18842f0ef42bc41c9948e085a019c1c3039200cc72f421986f21bf2100c4d10aea15cc0ec8d06811b023453041e589c200fc27141e1858e0542096c2d10259074e0df86ec83732f6c0f18be8828709bc01f8c66827704ec0a141b1900e06e4404417d991a32ec2f1820482e71ab410c8c2a828f0d4c0f28886827b0ae4606403f8906134c26a813d028e06fc6a982b7034a0aa401f8b5d02e500fe26a81471aa606fc24182a9056e069409e84d3007e096c308817382e6158c22b81b082e70a5c585403f890e001424284d5028e354c0df828f032200fc33b86f7034a04f42378581049216641bf8da2828f04f424380050906121426984d508c206440a38c09187e2f2c0138dcf0ce2156c0b986ff04c62c245a6853d02fa074c62041738906051c2428c3f090e00140c88c09004e373c338855b1796134c26a8c1b009205cc0f08d5f0599051e0a384d309aa118410086ff073505f60be8b0b0a7a07c46228d3b185909965e18c0b02fa2d12100c487000a120c2428191040219fc65d82bd17b5080626a819103c32f6c5dd8be1031e012436486f117ce14fc5bc826517e20f045064147832211bc2428483090e00140f081470cea1a443388d990ab6118426a81c30dfe04f42698269040208d42b18c1d02e62f32134cc731496184430481fb04d206dc5e18bc5031e115c5e3426982e6308460f8269094216fa0a3c2bd15de051a09ec487000a120c24284d309aa11840c882c303861bfc6218c11179e2fcc61182bd03c20124338813d0ab60aec62342cd83f6292c61e42c389aa06fc6a980ee856f0adc5ed42bd804e0bf46e78bef03c230fa01fc005007e373c14741d38c2231ca0d2c1a5180a2bec0e98bfe834b0af40f881a5182d0af6580818f16090aa61548c08852f0a5c60542bb82e607ec52542b9961a07c461742b795e206945f042a99836069458442a78af600dc0de42a380da3a3204ec09d0e4907ae6088b1103d630ea14bc1a5183905ee312817a84eb311c29d8274851f307c58681a5181901f603e8418850f11a4230847901ed09e67388d44807f001401f802715f509c67188d7109be0a6c0df8cc484df15cc27041cf89a6272a07ac2e5039e352a03cc07901ea0ea41d28b808287050c4188287104909ae2ba807684bb2d2c0f18b4484b7303c61081a5161d056614b815884a70a642a289d0849f280c0de424b801e286a121c58703e509060ad86fc847b07bc40e423b81fe28d46988904846f33544f98c9283db05e40f640e581ca171c16342199836063c604420f8c5620b2102c31b060107de18d82fe83e70c6c18441f186561e320f7c4bd0f1907ae196878c83c70ca43c641d787ba1e320e9c3250f190746191878c834b0c843c641a3863e)))) (q (q (ReplayFast.packedGroup 6 0x15742568280806b0c2404f800700360bec03a830704ca02d416980b30516033c06f816d02e200142af807d0a9609346bb8f3307a600d4084813881bf15645ba824c819f07a42bd84c3118208f461d4075813e02d41838309000e006c188840f06ba13d417d823305a6036427084830ade145428d84df093612ac30a81e9019e23fc2c882c104660b4c77584c317e61eec03a85f10e0e317478088bc819f027c183801b000e0d74241830909360b4c09580f90515027e04f80b380360bec184830702ae041405c401b86120c1c067870b01660bec78880df0036280c128401b819e0c1c17d80d9000e087c02d801b016e13d41ab801907223aca06fca030af5033e05b809f85f6008203acee1044608a4438400785f601d400383070612049c78882fb000e008618380ee800f0c1c05b800d000e01bc016802105b203b43ac4021819e0c1c1848265000e0f4c105802109061bb2010c307000e01bc184807505f6037c05b80b504ca033c05186bf00422d2c60c804302722fa2010c3070906137c41d874e800f01d417d8309060e013c04f80df016e02d42be8579094a137c2438a45000a03b44438ed502422c8c5a28bc30042064c00341218242051c5928b190d3a2c7a090cc1b169a1a745e5409f809e00d4183830900ea0bec06f80b7016a0994067812117d22de459f8b2117b62eec5f0856f00e6008c25181ff013d048606783070612099405a80b700ea0bec06f8035009e04e4241856f09be07fc2478bcf06822e345a88b2d00e6048209ccb8516962ca46038c191792128c03981fd0243008c04f40df80a2037a067c2d30b6612ec03a82fb0af60c1c184813904ca0484067806f00a20d04099c1a3184504265968a79137d033e00480cf01be0424099413985f601d425d8309060e049e127857a82430c1c31e828e80eb0bec169830700ea23dc09081ef107d048618382fb02a901d616982bf05a6006c2708bf3154e30ec117822d044e08f403a880e820b014410f40f981f20a0466282e7050903e632781bb095609c2070c2df05f21c0a06fc335172a15ea06ec2fb01aa1a4c75940c987e6030606082fb16220c1c06a82fb0135030603680a385a616ca04cca2106b9025e1088216811b005c17d8c428107045c5b8407d838a2fa2038c7a70e5a13243da404199e20b94170403985a60a04145402b86e20302014c05b0411005e01580170dca00ac00b8b49005237240d2402b805200ac254804104c600e2020c0290d5a00ae00b81a5016a2d1c0c78b44805300a403b8017016a0972014c0770dca005e015807d002e12a425289e8802f01f40158be7180a005c0208029013200140418071182d020e03e86ad008101f6014802b180a01040e886ff02d6025c1c5855b0dc22f9c614819f092e11d42578c2d0aca1302038c4930d39010604b80388057025c0158039802e01dc0d280b9007201ec254831706da35ca01cc077034a374c104402b805606640c7802b0072045c3568b66807300ac08b807c8057005c0148097005600e40e881b900a201bc0c88041020a02f400a80710106078c61c84a10d02049c67486ff03ce16e41878313011a30da041c02b03a2014405e801500e201bc0c88029012e005c52f8c07092e1a040938ce90dfe16e418783c301920df41254041808200e40f182f280731ab4088803916fe063c5c040398056005c793803f046633bc67484e3016100a60148039002e020c5e181e3031e2f245e284a9066a0db408b8b5f005633bc0888b7681072f0c0f88ae6807300e46a981d080fb2d940f18b6a8073005c25581b48053231c0d2822103a2005c6028bc70df212ac0df807d000a137401c82d3005200ac37a8485148a0d74515839d0362221443d4017814602dc0418017028630ca04fc09f01ba037c30e409f8c8218fc342865d02ee038404f407d809e1a0a00bc0170272020a00bc0170322048425d8233034a03e40eb8173031e01f40ad819d027a04440b0419d834a0904793811716cd01f609081a5016e0d6c03e41738242069405b835b03ae005c0c882d302e601f40d282411e4e066608b8b6482e7075c0ce413d99d20d144884017802e04e605b80a382420694254833f027a1c1418b80a2802f020c1108017164a063c5914083824204e405c813d0669005e09081390172157c00b804f037606fc0028e810042077c0fd82350d1e195c65d82fd168a01cc0414139824202d40d2813d1095005e09080f9017204e45e18b45000e005c01080050382351c020c11116fd001e0fe80730082157c003800503be11ec22e8c090ade302a003c1fd12f6070401681dd1a8e08d45bf80070d1904e6090855f031e008c09c800512f6070401686ad03ba351c5e28b47170201cc0fe80070d1a08d209cc0230242157c0ef8dfb090219d433c86910d4e08d418181ff06a615bc0b9412180ee07440288139033216e4090857a8273074403b8051016a02dc1888d53027238242dc840f08120d2c1e7837b059e327c4db8c62827b1ab419f836f071e04f46a983a3160a2f1c03d83a1079230c21c7c055067e0aac242830f0b5216146e983ce867f12a47888323090a137c6a986ad196e0cfc0e1436d9baa0c8a19fc3790646095c081431388ce11844fd8293194909d651a820884ab06d425584a503d20cfc26182751181094650981e90986) (q (ReplayFast.packedGroup 6 0xb3c05b831108120bb46ce8d3d004a00341ae803903220d2420482bb009a03fc14982d30c62149c2fd823b0b6500360c88031005a003400b8035007e367405b8d95062100d626584d1012d00360168191066e001c270851512f6033c00689c9009500b6018802d0602006a016c01700620ce2012c2d303220a2c0c8802500ce00f4044810f00d60b9411f802d030e3c7a016c035135602dc0c282d305ca00940188191006a0ce41a8835d1cfa0b1c016804f015a18c400282bf032216cc5f98245045606ac03e8c14809f32bc17d832a805b0b4c11983390602064437480050522069c0d788f505aa1fb2012c191006a003400b8025012a00b40dd804f105e0f4c1ae8311081e0a5c40c804b84be028a016c191006a26ac016806f02020b4c07a828a806b00fc01a80b503d2196425582e501d500d62a389ef057100c60c8805d010e02740188035096e26aa01ac07f00ba0d740c88087013a00c416389ab06220d2c207819119361af41808077009600d4035815e80970b3c0228a2700950276254861e810f017403f808706620d6a043c05d00620d7477989aa80bb01fc02e80b7010e017405b807680bb0b4c02e4097859e11b421b84da80bb01fc19884a90d5a024401882cf0322025c2368c4f09da13a404e805d0a0e11cc4c8409d8d5a255204bc3310d5a121424184d106d60d0c4eb831d012e255200ac01502be1c3431881f901a9025e1a581911936017435e808f002a057c386823f0c62060406a4031832200c416784a9090e11b41a48c4f13e60c42018c07f03220b4c04b8233015202440508273023600b411b85151b5e38a4204899f01d202d418584b30322141c13f828106d233a41488031013a0412054c10100ed0286048835d04e6267c07484b7049207a204bc07f0666021e1808c9b014101fe0c8809709ca021c03f40a185f6068204bc087002e354c17d8194812b001c1f9408789521ab46a98191002e3714243895480ff354c572403d824600f2038c33b0349019625481b480c7119471b405592161e5201fc4831e3d00ee1f98016804301541838f11007e01540038573005e02a4010803b037e02dc05a800503ea03b4608812117e500fe0318055000e00fc06c857305a600bc0548cd100fe01940e080b700e20b6412980ed021101fe02a8007060e15cc010870b1bca1c1471e876880e3001c06c857300ca06fc0e080b7016a032c00080711476097c03f859f09de3aea038c2ff071a0e4c1c48ef9148e025a031c02f015215cc02a83070d2603bc6de80b7000a07d46218b2d028e304202ac017022614d4119807080670b4c1488788805f129416f800f1aea0c540178573019a323c150803301a20152019c033001e35d40178573094a033418a80c900ab04ac00b4033801e35d416f802f0ae6323c14d829d06c2129406680e1062a011402a820309be03dc2c180330c7a0372019c0ef037e09f4426402f894a06d40078d75062a00bc0368cc902a216ca017c4a5036a00cc1808321061e0b7c2f38d23005e0cec2a9830d09de018c4b08e7b06e20f0c34f8208805f021c25281b500660c041198321001e070c0178395017100be180802f041235f47828d411b2e03ea043c2df094a06d4019830104660c84187800f1aea179c0a881630596169466484ef038625841ca80b91e0a02846b880fb041100ce25281b5001e35d416f803302a2058c16583630b4a3324277806d010e0bec16b82af04b2028419d80370171021e1b182fb02a2095c1b182df0466082419d82d703aa048c2784033894a06d400780c10466021c01d8487014a37fc0b4803304e9021e0078d75094a050c0da402f805e021c04a414385be03041198321062a16cc426806d038605e42aa817f02ea050c03d8a3501fa3a0c0c1414385be03546ec8209067a03f415080c51cf504f601582a8826302dc05a8130824f02dc035820f021d044e08982d3024e04ae26b85b2824f04f41808113024e0bdc0a1806d05461944095414385a6044c2d9413d85ee15ec2a4811305a627fc0b2884c822708cc089813d00da050c03684d7065217040de414385ee0bc40e78252827b044c180812706520bdc09e846109a204dc244848b0a32050c0c5814d036628320a6cef90655050e2bd81bd025604fe7828ce4827b0bdc178825302730b4c145412b854e02e2089c2f705e2049c089851904a61434169813904da04ac4a9413985a60bdc178812702261464129813f0ade01dc036828a82270bdc17882ed06420c9c093832d1ab61d3c09c813f06320cac3f4856f1a560a9414d89ff0916044c130413985ee0bc4169832d0b6a08cc3cf872d0f120b440e387a7051205943bd41338602326a093c2d305ee0bc409384d104a604ae26b828a824f0bdc2be410994de21f2082cb33022e2d4a07cc2d10d75037e2558a4509bd033e13c815d043103360ac836281672954582409f85fe03342ed407d931632140a64075860e0c7a022c30f06020bb201ac2cf095e06a2012c8a300370bec1a081331875001e18380b300ea006c0038311081e027c01a804f07a623fc18480450376001403e835106fe00941a04035860e0b4c03a828b013e02d41848265000e006c188834905f6033c01a817b05620ba45258207042100d6183830905a60bec04f80b500ea033c1458265000e006c1888349006a) (ReplayFast.packedGroup 6 0x6c009807b000a00cc00b80b5016e000c0888047000e099c5e38b49164e0044251807318d5000e01c801b0026001401980230062000c00b8007166a2ddc0218365094626345c486850d5e07cc1d180790c2201046c2401b800a00cc0118031000600e400b801b004e001c033802b17ce2f1c5b484a3009208cc05a80b716922c9c4c681fd00e6007c3428ea50d5e02ec4ad81f28057001c08b8b6116be128c0248233016a2cc41b2898d16de1a1435781f307460e9407f80830c2209dc1708d84804f08cc05e800700d6019c0368cf91a6216b4677813d05a608e42e68631001e035a002c039000e208401f8059007a12ac01980030072008c01580171d0206343748233009628d477f86db0166001411981fb000e01345f38a91180a091c5b48481004e052c01d86790d1e1a9c05a84930462262c102821b0f720fec405404d85a6045c0418b61074a0174027404b807236540788071024e001a01fc03d0066000c01c800700f6004c036806700d61964740823305a6017c028803f1b3a0d540db804b0099017e03d805d816a086a01fc007007201ec03680130066000c028873f1b3a120c01f82e306420b6c38f80e3170d01461e88079009f202c42f822d1079013606a80e716d204445ac403d800e00e419c401b807201c2009cb7902222f9a008c4a30485000e01c80710006001c000806d00ce01ac11980b7016a004c6748039002215d41ad811f0f29004e01c82d3000e044c011802b027216cc009804d003601e46dd803d10c101362d982391a6607fc01e881c80370b8c6b384b5115235dc00d4013800e00e42b983388007001c03682d3000601341454003800e000417582d7046600e4011802b009e02c41b88003021e014467c400386e20be40898013017a03c4709816f00060872027c00700da0b4c02780f10515013e119800700720b4c011802b021e33e402782a900a3171c2e78051069a277c2364051800e000417582d708320ad4098404f800e01ac677806d00020be4207837702620ab414f8a5d0b650136003800105d60b5c01c8023005606dc1a783d1021e103c2e78201067100ee240817c8073008c17d803180022c42015c007024a048c087894a80470434030807100460bec5c64023800e0c1c180823305f628d4677809a802f008c00b8b010232305a011c2fb1845005e00082fb0022066c003806d0002008c6fa802b002e3072011c19b0046305c003806d10b204441918233073a33a45c0402b890a001c000806d1bea008c42c802b094e343c32385830aea027c23681d9021d00ae0038233182e019c03680b110c2045c15e80788047001c19c8bff182e01ac036800106fe0e0c1c28c1f16ce37d460e8017055604f4677807910c1005e003806d00022f8416982f90bee306c2b182be800f005c011801705f6001c0f58f110055001e00b82fb00560efc003402d804602e2015c01705f60004077402385f60006000802a80230ce400b4001805a004419b8c3b18222aa45538001060201ac033806d046602dc16e80d901fa2cb400980c500460d4c20c8351042a310a000c0b500622e340238011066e01ac033806d046602dc0008bf3187630445a88b2d092a008c1a88353188600e435881f301c60e1a01ccc3b17e635543218987128a2f3c002848b115212c42bd824a804701cc011847517e607dc35286a9192e190c1af8085128a07746218e5b000900c600883331845004660880070022308c5f98031034630ec6de8005016e2cb40168c23034630ec0ef83530d3a310c5e7848303a5004602683bf002100c60038c23034630ec6de8005090232f45f981a703be0524016c0b516a100ae00b806b046630cc794811716e633a41018cee800f00b405a802d000e18f401586ad0af500ae01680070c7a00ac0dd81e9098600b400b800705060a0453488a48057001c016805100560f4c061402b800e019408e401b9df20722008c21f0075001e016801b002202d4611800703ca095200dcc23002e00b400d80b7016a00ac01c856f06ba310c01881bf0376037c5968c11028e001201cc9e316a100c62bc84a50062121c0e084de8063310c5a88bcf000a2fcc36b8c10805700b400b801b061e13840f2806907aa00ac061402d962204345c64025860e056c64f4021861e0c0418d401180360742003c007060a00440774007816a001a008c2fb002d001e00b8305003600ec00b80b7000e06fc008856f06ba0082008c2b303d207fc45e400d832200240318465001a06f409980be801b0644004806315c90026004800d006201c2004c0250322002401a8011001a00c44d382b680130644004401183220044004c4e105a60022008c011032200340188035011a15d4077401189ea06440088487006a137c25282fb0af100460528031001a06f403881911b5e026417d8ae2801300e413f800d006200240168011009e06f2016c00d006206f4016804f814a06b4002401185ca2b944aa81410426121c2538d5c80130034208800d0062096c0c880251a7a3a0400880090b66012e0698e3080730034208805f15e202944d3402d83222b946f18954804b003401881bc801b08cc006802d032200e41698113004a00f614882c0805b06440068039006200b419c802503220bec16982bf17e608bc11288ac8073025400b402d832213840c8803f066e))) (q (q (ReplayFast.packedGroup 5 0x27fa00bc007060e003427a823304b6076c03b83590172020404887d518fa073414a87dc802308cc3968007060e003427a8f01000a199c3ac8c610122340c2c8860e8017009400b800b003e246417d82d7000e157c16980530022167c31885e90032019c03580b5016e022c2804019801a001c27a801903b6206465f892280230b3c4418323016e024441780711122016c0084025803e0bec005800d059e001c2fb8025018e220c0f080b703b50096007801b004a1a5c49a888c804b009400d801f05de00342fb800b05f6317438a8e8f004e11f452c88e2804f001c00481e113422172012c01f05de003c2af82d3025d007e0058017000e157c1678045003e1afc488401f859e001c0228001001a244c1838075004a096c0ed80770b3e095c64d81890386376a005c55f001a0b4c1198007003e0c1c01382d70056040c01482c906460dc424483af05520f3c1858ca50b5a19f4005806b0172140403b80af0c62065c688402b804e001c183800d064a327c1ce80b706e617dc74b80768053001c18381031cde001c036882a804f001c18382cf0002011401281031cdd007e00b80070f361e84180800f064202aa00bc017003e009c14688ce804f2564003830705a2003427a830f00420de419183710b220ebc68183cf0e0e036c2d6867d18ba04a4035820c803f08cc1468722802f1e7c1488743000e0c1c00684f5003201b403b825b0f4e09a4186830f197e0d2c209400d802e003400387af05f60b0c1988002803708cc396401585a61e22006c00706ba02dc038801b014e0b4c18e82cf189e001c1ae80b703b6007c0b18017001a18c403b81530036023c1a184171b5e28c4079837519de0052011c2330e5e29643be401585a6209c2268109045a1e22006c00706ba02dc0ed801b00ee01c418e808f06860d2c4eb801705a6008c186800d09b620fc00a827a804736bc003835d016e01dc510801f0036076c038801705a639bc64d8e8b00b6041c0068cc910c61f045df826f0215007e00d800706ba02dc03880d5003e008c01380291cdd009e003830d0e1a20ba011c2d30275007e003835d016e01dc6d7808f1cbe0d0c20b8a31059e313c1698153003e03cc426401f80e2326c0e1401b800e0d7405b807703b6275c1678c4f002e0dac64f8cc90036054a00bc007002e0c1c1ae8f1f06d6201403b84d7006a006e2cf85830cfa040c1978e6e802f001c00b82fb0af215f409b8ead094a37140014017802e001c1ae80b7014e01c200bc2d3000e0d7404780b70686105c51882cf060201dc26b803501e60a2a009c4690012092a002c435000900461168056800b038c09640038072) (ReplayFast.packedGroup 4 0x261a3836680030bc40028233000e0b7c007832105de0c1c143800901fe00041b1816709d20b32000c00101aa3aca004c2ef00020c8400782f1000a274401781bd006e04fc0164003860a000a002c015001a001428d84f500121ecc00d8ec10e0e28443d34009800e00140098591001601b414487430ef611f40044013801a13d4002851b0a3e1d643d980071a061c4c325828914d6004614887650ef607b43a14005800a1eba005c00700420c04135800c800b0014119800700160b3c169855f0c62011408a400b85120a44002800b06fe157c00682f100360b4400880910a2609cc45087430ef6283c00e82931b2616a2008c7591e2e1eca002c007001a1484002828900220bc419082ef05320c04473401185120a34148855f000a003c775800d05a608cc09a80f900220bd434b88a10e861cb43da877b0f860392008c233045a089c3e9880f112e21d443c886910dd0016007801b000a1d62005c00b0022003c00982330fe600144464013801a001c18380c7058e076c00080b70bee183a008c00b0f3e00441d180070abe00340098005051a0a4400b88950a26219c46a806d029e167c0e54017800e0c1c167888301221d62009c007060e00341678013110602dc03b8483002d004e0038307001a08cc244801700da1f24004801300c6)) (q (ReplayFast.packedGroup 3 0x1994780400185a6000400185ef0c621ebc00d82d10466001c1878301008a056c2018405051a003478b870705121d6462e871512ea1dfc04983810e61000e3d780010036001400189350eb2003c3cb800b0f6d000e3d780010d2e1c54001800b0f69000e3d7801b000a391c3cc4001800600043d980030f5e001411980090d2e1a6462e8c6112160b12004c7af003624d429680130eb1000e00d87af000624d43ac8009028a004e450801d0ec90026003830106421eca001c00706020c8400d800508721a5c34c8c5d0d6e3184001800d0f2e008c4a38008801b1ebc00280548017006c21d85371c8e0d1c38d80030c91) (ReplayFast.packedGroup 1 0xa80070002044c00d87b50512288c0084001802a1ebc00d8005000600043ca87a71216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24038 : (runProg 6 (evenMask 217) (s24038,get4 s24038 0) p24038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h40 h46 h60 h64 h72 h76 h78 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4177 u14 14) u60 60) u78 78) u124 124)
  have u81 := (R (R (R (R Z4178 u14 14) u60 60) u78 78) u124 124)
  have u33 := (R (R (R (R Z4179 u14 14) u60 60) u78 78) u124 124)
  have u97 := (R (R (R (R Z4180 u14 14) u60 60) u78 78) u124 124)
  have good : Claims4 f s24038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5314,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1158,(R (R Z6370 u40 40) u104 104),Z1158,Z1158⟩,⟨(R u109 Z2315 109),(R Z7734 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3206⟩,⟨⟨Z247,Z5466,Z247,Z247⟩,⟨(R Z1410 u92 92),Z6588,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2532 49),Z3501⟩,⟨⟨(R Z562 u76 76),(R (R Z5771 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1736 u33 33),(R (R Z6848 u40 40) u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2751,Z3861⟩,⟨⟨Z971,Z6078,Z971,Z971⟩,⟨Z2145,(R (R Z7362 u40 40) u104 104),Z2145,Z2145⟩,(R u49 Z2895 49),(R (R Z5141 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5339,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1205,Z6414,Z1205,Z1205⟩,⟨(R u109 Z2360 109),(R (R Z7774 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3293⟩,⟨⟨(R u72 Z328 72),Z5526,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1487 93),(R (R Z6620 u40 40) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2590 49),Z3632⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5859,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1822,(R (R (R Z6974 u40 40) u88 88) u104 104),Z1822,Z1822⟩,Z2777,(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R u28 Z997 28),(R (R Z6140 u40 40) u104 104),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z2188 u98 98),(R Z7506 u88 88),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z2989,(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5373,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R (R Z6456 u88 88) u98 98),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2420 109),(R (R Z7810 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3325⟩,⟨⟨(R u65 Z441 65),(R (R Z5581 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),Z6664,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2650 u60 60),Z3733⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5982 u88 88),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1869 u104 104),(R Z7111 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u39 Z2807 39),(R (R Z5084 u14 14) u78 78)⟩,⟨⟨Z1031,Z6208,Z1031,Z1031⟩,⟨Z2225,(R (R Z7577 u64 64) u88 88),Z2225,Z2225⟩,(R Z3023 u60 60),Z5197⟩⟩,⟨⟨⟨Z141,(R (R Z5405 u60 60) u124 124),Z141,Z141⟩,⟨Z1358,(R Z6544 u98 98),Z1358,Z1358⟩,(R u113 Z2506 113),Z3427⟩,⟨⟨(R u12 Z518 12),(R (R Z5690 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1581 93),Z6800,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2679 u124 124),Z3793⟩,⟨⟨(R Z930 u81 81),Z6024,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1975 u98 98),(R (R (R Z7230 u40 40) u88 88) u104 104),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2841,(R (R Z5104 u14 14) u78 78)⟩,⟨⟨Z1108,Z6270,Z1108,Z1108⟩,⟨(R u12 Z2255 12),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u45 (R u29 Z3121 29) 45),Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1187,Z6376,Z1187,Z1187⟩,⟨(R u109 Z2319 109),(R (R (R Z7743 u40 40) u98 98) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R u72 Z277 72),Z5480,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z6596,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R u113 Z2553 113),Z3528⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5799 u60 60) u124 124),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R Z1789 u33 33),(R (R Z6858 u40 40) u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2762,Z3874⟩,⟨⟨(R Z984 u81 81),Z6090,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z2159 u46 46),(R (R Z7373 u40 40) u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u113 Z2933 113),(R (R (R (R Z5145 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5345,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1212,Z6422,Z1212,Z1212⟩,⟨(R u45 Z2383 45),(R (R Z7797 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3304⟩,⟨⟨(R u72 Z334 72),Z5531,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1491 93),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2604 113),Z3641⟩,⟨⟨(R Z745 u16 16),(R (R Z5869 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1832,(R (R Z7010 u40 40) u104 104),Z1832,Z1832⟩,Z2781,(R (R Z5067 u14 14) u78 78)⟩,⟨⟨Z1001,Z6156,Z1001,Z1001⟩,⟨Z2199,(R (R Z7539 u40 40) u104 104),Z2199,Z2199⟩,(R Z2993 u124 124),(R (R Z5181 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5378,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1322 28),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7831 u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3335⟩,⟨⟨Z459,Z5599,Z459,Z459⟩,⟨(R u93 Z1531 93),Z6680,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2654 u60 60),Z3741⟩,⟨⟨(R Z906 u17 17),Z5996,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u109 Z1905 109),(R (R Z7145 u40 40) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2818,(R (R Z5088 u14 14) u78 78)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z6238,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2235,(R (R Z7606 u40 40) u104 104),Z2235,Z2235⟩,Z3042,Z5206⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5416 u60 60) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u28 Z1369 28),(R Z6554 u98 98),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u113 Z2512 113),Z3463⟩,⟨⟨Z531,Z5697,Z531,Z531⟩,⟨(R u93 Z1592 93),Z6812,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2708 113),Z3800⟩,⟨⟨(R Z934 u81 81),Z6038,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z7265 u40 40) u104 104),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R (R Z2864 u40 40) u64 64),(R (R Z5114 u14 14) u78 78)⟩,⟨⟨Z1119,Z6284,Z1119,Z1119⟩,⟨Z2270,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2270,Z2270⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z5255 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1195 u88 88),Z6386,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2323 109),(R (R (R (R Z7747 u40 40) u64 64) u98 98) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3242⟩,⟨⟨(R u72 Z289 72),Z5497,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z6603 u40 40) u104 104),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,(R u49 Z2576 49),Z3547⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5840 u60 60) u124 124),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z6862 u40 40) u64 64) u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2769,Z3878⟩,⟨⟨Z989,Z6114,Z989,Z989⟩,⟨Z2175,(R Z7394 u64 64),Z2175,Z2175⟩,Z2946,(R (R Z5159 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1222 u8 8),Z6432,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7801 u40 40) u104 104),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u72 Z380 72),Z5544,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1495 93),Z6640,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2614 113),Z3651⟩,⟨⟨(R u80 Z755 80),Z5954,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1852,(R (R Z7045 u40 40) u104 104),Z1852,Z1852⟩,Z2785,(R (R Z5072 u14 14) u78 78)⟩,⟨⟨Z1005,(R Z6186 u88 88),Z1005,Z1005⟩,⟨Z2214,(R (R Z7543 u40 40) u104 104),Z2214,Z2214⟩,Z2997,(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5383,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R Z6472 u88 88),Z1343,Z1343⟩,(R u80 Z2471 80),Z3353⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5640 u60 60) u124 124),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1556 29),(R Z6752 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2666,Z3760⟩,⟨⟨Z921,Z6006,Z921,Z921⟩,⟨Z1924,(R (R (R Z7151 u40 40) u64 64) u104 104),Z1924,Z1924⟩,Z2831,(R (R Z5095 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R Z6248 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2239,Z7612,Z2239,Z2239⟩,(R Z3046 u124 124),Z5211⟩⟩,⟨⟨⟨Z194,Z5429,Z194,Z194⟩,⟨Z1401,(R (R Z6566 u64 64) u98 98),Z1401,Z1401⟩,(R u49 Z2523 49),Z3488⟩,⟨⟨Z554,Z5732,Z554,Z554⟩,⟨Z1604,(R (R (R Z6821 u40 40) u88 88) u104 104),Z1604,Z1604⟩,(R u113 Z2726 113),Z3825⟩,⟨⟨(R Z958 u17 17),(R Z6054 u88 88),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u109 Z2110 109),(R (R Z7270 u40 40) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2868,(R (R Z5126 u14 14) u78 78)⟩,⟨⟨(R Z1142 u88 88),Z6352,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z7665 u40 40) u88 88) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3180 u64 64),Z5276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u88 88),(R Z6402 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2328 109),(R (R Z7770 u40 40) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3260⟩,⟨⟨(R u39 Z315 39),Z5510,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1475 29),(R (R Z6610 u40 40) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2586 49),Z3615⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5850 u60 60) u124 124),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6893 u40 40) u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2773,Z3882⟩,⟨⟨Z993,(R Z6132 u98 98),Z993,Z993⟩,⟨(R Z2184 u98 98),Z7495,(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R Z2970 u60 60),(R (R Z5164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5362,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z6442,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7806 u40 40) u104 104),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3317⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5569 u60 60) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1499 93),(R Z6652 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2626,Z3684⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5974,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z7099 u40 40) u104 104),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,Z2796,(R (R Z5077 u14 14) u78 78)⟩,⟨⟨(R u28 Z1009 28),Z6200,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2220,(R Z7556 u64 64),Z2220,Z2220⟩,Z3015,Z5193⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5400 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1354 u92 92),(R Z6534 u98 98),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R Z2482 u104 104),Z3375⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5660 u60 60) u124 124),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1567 29),(R (R Z6771 u40 40) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2675 u124 124),Z3764⟩,⟨⟨Z926,Z6016,Z926,Z926⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z7180 u40 40) u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R Z2837 u103 103),(R (R (R (R Z5099 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u93 Z1088 93),Z6260,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u12 Z2246 12),(R (R Z7643 u88 88) u98 98),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z3050 u124 124),Z5229⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5451 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,Z6578,Z1406,Z1406⟩,(R u49 Z2528 49),Z3495⟩,⟨⟨Z558,Z5749,Z558,Z558⟩,⟨Z1723,(R Z6839 u98 98),Z1723,Z1723⟩,Z2743,Z3850⟩,⟨⟨Z967,Z6066,Z967,Z967⟩,⟨(R u109 Z2122 109),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z2890 u88 88) u104 104),(R (R Z5132 u14 14) u78 78)⟩,⟨⟨(R Z1147 u88 88),(R Z6364 u98 98),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2302 45),(R (R Z7672 u64 64) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3198,(R (R Z5307 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5316,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1167,(R (R Z6371 u40 40) u104 104),Z1167,Z1167⟩,⟨(R u109 Z2316 109),(R Z7735 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3207⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5470 u60 60) u124 124),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1411 u92 92),Z6590,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2549 113),Z3503⟩,⟨⟨(R Z563 u76 76),(R (R Z5776 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1737 u33 33),Z6849,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2754,Z3866⟩,⟨⟨Z979,Z6082,Z979,Z979⟩,⟨Z2150,(R (R Z7370 u40 40) u104 104),Z2150,Z2150⟩,(R u113 Z2921 113),(R (R Z5142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5340,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1206,Z6416,Z1206,Z1206⟩,⟨(R u109 Z2361 109),(R (R (R Z7775 u40 40) u64 64) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3294⟩,⟨⟨(R u72 Z329 72),Z5528,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1488 93),(R (R Z6622 u40 40) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2591 49),Z3633⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5860 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1826,(R (R (R Z6993 u40 40) u98 98) u104 104),Z1826,Z1826⟩,Z2778,(R (R Z5060 u14 14) u78 78)⟩,⟨⟨(R u28 Z998 28),Z6142,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2189,(R (R Z7511 u64 64) u88 88),Z2189,Z2189⟩,Z2990,(R (R Z5177 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5375,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1304 u81 81),(R Z6458 u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2421 109),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3328⟩,⟨⟨(R u65 Z446 65),(R (R Z5585 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),Z6666,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2651,Z3735⟩,⟨⟨Z883,(R Z5984 u88 88),Z883,Z883⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z7117 u64 64) u88 88),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,Z2809,(R (R (R (R Z5085 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6212,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2230,(R (R (R Z7589 u40 40) u98 98) u104 104),Z2230,Z2230⟩,Z3037,Z5198⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5412 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1359 u92 92),(R Z6546 u98 98),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2507 113),Z3434⟩,⟨⟨(R u12 Z519 12),Z5692,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1583 93),(R Z6805 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2680 u124 124),Z3794⟩,⟨⟨(R Z931 u81 81),(R Z6026 u64 64),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z7231 u88 88),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,Z2844,(R (R Z5109 u14 14) u78 78)⟩,⟨⟨Z1111,Z6272,Z1111,Z1111⟩,⟨(R u12 Z2257 12),(R Z7653 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u45 (R u29 Z3124 29) 45),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5321,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1192,Z6378,Z1192,Z1192⟩,⟨(R u109 Z2320 109),(R (R (R Z7744 u40 40) u98 98) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z283,Z5488,Z283,Z283⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z6598 u64 64),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u113 Z2555 113),Z3536⟩,⟨⟨(R u12 Z569 12),Z5800,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1799,(R (R Z6859 u40 40) u104 104),Z1799,Z1799⟩,Z2763,Z3875⟩,⟨⟨(R Z985 u81 81),Z6094,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2165,(R (R Z7375 u40 40) u104 104),Z2165,Z2165⟩,(R u113 Z2934 113),(R (R Z5146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5346,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1214,Z6424,Z1214,Z1214⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7798 u40 40) u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3305⟩,⟨⟨Z340,Z5538,Z340,Z340⟩,⟨(R u93 Z1492 93),Z6632,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2605 113),Z3642⟩,⟨⟨(R Z746 u16 16),(R (R Z5870 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,(R (R Z7011 u40 40) u104 104),Z1833,Z1833⟩,Z2782,(R (R Z5069 u14 14) u78 78)⟩,⟨⟨Z1002,Z6164,Z1002,Z1002⟩,⟨Z2203,(R (R Z7540 u40 40) u104 104),Z2203,Z2203⟩,(R Z2994 u124 124),(R (R (R (R Z5184 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5379 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1323 28),(R Z6466 u88 88),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R Z7832 u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,Z3339⟩,⟨⟨(R u12 Z475 12),(R (R Z5605 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1533 93),(R Z6706 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2660,Z3756⟩,⟨⟨(R Z907 u17 17),(R (R Z5998 u40 40) u104 104),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u109 Z1906 109),(R (R Z7146 u40 40) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2820,(R (R Z5090 u14 14) u78 78)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z6242,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2236,(R (R Z7607 u40 40) u104 104),Z2236,Z2236⟩,Z3043,Z5207⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5422,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u28 Z1370 28),(R Z6556 u98 98),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u113 Z2515 113),Z3464⟩,⟨⟨Z538,(R (R Z5702 u60 60) u124 124),Z538,Z538⟩,⟨(R u93 Z1593 93),(R Z6817 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2713 113),Z3811⟩,⟨⟨Z936,Z6046,Z936,Z936⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z7266 u40 40) u104 104),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R (R Z2865 u40 40) u64 64),(R (R Z5116 u14 14) u78 78)⟩,⟨⟨Z1128,Z6286,Z1128,Z1128⟩,⟨Z2273,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2273,Z2273⟩,(R u109 (R u93 Z3150 93) 109),Z5256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),Z6388,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2324 109),(R Z7748 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3245⟩,⟨⟨Z292,(R (R Z5503 u60 60) u124 124),Z292,Z292⟩,⟨(R u29 Z1468 29),(R (R Z6604 u40 40) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2577 49),Z3550⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5841,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6863,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2770,Z3879⟩,⟨⟨Z990,Z6118,Z990,Z990⟩,⟨Z2178,(R Z7489 u88 88),Z2178,Z2178⟩,Z2952,(R (R Z5160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5353,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1223,Z6434,Z1223,Z1223⟩,⟨(R u45 Z2394 45),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5547,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1496 93),Z6644,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2615 113),Z3675⟩,⟨⟨(R u80 Z756 80),Z5960,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1853,Z7049,Z1853,Z1853⟩,Z2786,(R (R Z5073 u14 14) u78 78)⟩,⟨⟨(R u28 Z1006 28),(R Z6194 u98 98),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2217,(R (R Z7544 u40 40) u104 104),Z2217,Z2217⟩,(R Z2998 u124 124),(R (R (R (R Z5190 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5387 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,(R Z6474 u88 88),Z1350,Z1350⟩,(R u80 Z2474 80),Z3357⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5647 u60 60) u124 124),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1557 29),(R (R Z6756 u40 40) u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2667,Z3761⟩,⟨⟨Z923,Z6008,Z923,Z923⟩,⟨Z1943,Z7154,Z1943,Z1943⟩,(R Z2834 u103 103),(R (R Z5096 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R Z6254 u98 98),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2240,Z7614,Z2240,Z2240⟩,(R Z3047 u124 124),(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5439,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1402,(R (R Z6570 u40 40) u104 104),Z1402,Z1402⟩,(R u49 Z2524 49),Z3489⟩,⟨⟨Z555,(R (R Z5735 u60 60) u124 124),Z555,Z555⟩,⟨Z1606,(R Z6822 u88 88),Z1606,Z1606⟩,Z2731,Z3829⟩,⟨⟨(R Z959 u17 17),(R Z6056 u88 88),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u109 Z2115 109),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2871,(R (R Z5127 u14 14) u78 78)⟩,⟨⟨(R Z1143 u88 88),(R Z6354 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z5295 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,(R Z6404 u88 88),Z1200,Z1200⟩,⟨(R u109 Z2356 109),(R (R Z7771 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3261⟩,⟨⟨(R u39 Z319 39),(R (R Z5518 u60 60) u124 124),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1484 93),(R (R Z6612 u40 40) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2587 49),Z3618⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5851 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1818,(R (R Z6909 u40 40) u104 104),Z1818,Z1818⟩,Z2774,Z3884⟩,⟨⟨(R u28 Z994 28),Z6134,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2185,(R Z7500 u64 64),Z2185,Z2185⟩,Z2978,(R (R Z5172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5363,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z6444,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2398 45),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3318⟩,⟨⟨Z406,Z5573,Z406,Z406⟩,⟨(R u29 Z1502 29),Z6656,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2628,Z3710⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5976,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1866 u98 98) u104 104),Z7100,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R u39 Z2797 39),(R (R Z5078 u14 14) u78 78)⟩,⟨⟨Z1018,(R (R Z6202 u40 40) u104 104),Z1018,Z1018⟩,⟨Z2221,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2221,Z2221⟩,Z3016,Z5194⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5401,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1355 u92 92),(R Z6536 u98 98),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2490 49),Z3382⟩,⟨⟨Z512,(R (R Z5669 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1568 29),Z6772,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2676 u124 124),Z3765⟩,⟨⟨Z927,Z6018,Z927,Z927⟩,⟨(R (R Z1972 u98 98) u104 104),Z7181,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R Z2838 u103 103),(R (R Z5100 u14 14) u78 78)⟩,⟨⟨(R Z1091 u81 81),(R (R Z6262 u40 40) u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u12 Z2249 12),(R (R (R (R Z7644 u40 40) u88 88) u98 98) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3051,Z5231⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5455,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1407 u92 92),Z6580,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2529 49),Z3496⟩,⟨⟨(R Z559 u76 76),(R (R Z5750 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1733 u33 33),(R (R (R Z6840 u40 40) u98 98) u104 104),(R Z1733 u33 33),(R Z1733 u33 33)⟩,Z2748,Z3854⟩,⟨⟨Z968,(R (R Z6070 u40 40) u104 104),Z968,Z968⟩,⟨(R u109 Z2128 109),(R Z7336 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2891 u88 88) u104 104),(R (R (R (R Z5135 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1148,Z6366,Z1148,Z1148⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7677 u64 64) u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3199,Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5317,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1170,(R (R Z6372 u40 40) u104 104),Z1170,Z1170⟩,⟨(R u109 Z2317 109),(R (R (R Z7741 u40 40) u98 98) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3208⟩,⟨⟨(R Z270 u8 8),Z5477,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1412,Z6592,Z1412,Z1412⟩,(R u113 Z2550 113),Z3505⟩,⟨⟨Z564,Z5785,Z564,Z564⟩,⟨Z1765,(R (R Z6856 u40 40) u104 104),Z1765,Z1765⟩,Z2756,Z3868⟩,⟨⟨Z980,Z6084,Z980,Z980⟩,⟨Z2151,(R (R Z7371 u40 40) u104 104),Z2151,Z2151⟩,(R u113 Z2927 113),(R (R Z5143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5341,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1208,(R (R Z6418 u40 40) u104 104),Z1208,Z1208⟩,⟨(R u109 Z2363 109),Z7776,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3298⟩,⟨⟨(R u72 Z331 72),(R (R Z5529 u60 60) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1489 93),(R (R Z6624 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2602 113),Z3635⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5861 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1827,(R (R Z7001 u40 40) u104 104),Z1827,Z1827⟩,Z2779,(R (R Z5062 u14 14) u78 78)⟩,⟨⟨Z999,Z6148,Z999,Z999⟩,⟨Z2197,(R (R (R Z7523 u40 40) u98 98) u104 104),Z2197,Z2197⟩,Z2991,(R (R Z5179 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5376,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R Z6460 u88 88),Z1307,Z1307⟩,⟨(R u109 Z2424 109),(R (R Z7813 u40 40) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3331⟩,⟨⟨(R u65 Z447 65),Z5587,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),Z6668,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2652 u60 60),Z3737⟩,⟨⟨Z894,(R Z5990 u98 98),Z894,Z894⟩,⟨Z1871,(R (R (R Z7129 u40 40) u98 98) u104 104),Z1871,Z1871⟩,Z2815,(R (R Z5086 u14 14) u78 78)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z6218,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2231,(R (R Z7597 u40 40) u104 104),Z2231,Z2231⟩,Z3038,Z5204⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5413,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1360,(R Z6548 u98 98),Z1360,Z1360⟩,(R u113 Z2508 113),Z3460⟩,⟨⟨(R u12 Z522 12),Z5694,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1590 93),(R Z6806 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2681,Z3795⟩,⟨⟨(R Z932 u81 81),Z6030,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u39 Z1996 39),(R (R (R Z7249 u40 40) u98 98) u104 104),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2847,(R (R (R (R Z5112 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1114,Z6278,Z1114,Z1114⟩,⟨(R u12 Z2260 12),(R Z7654 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u45 (R u29 Z3125 29) 45),Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,Z6382,Z1193,Z1193⟩,⟨(R u109 Z2321 109),(R (R (R Z7745 u40 40) u98 98) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u72 Z285 72),(R (R Z5491 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z6601 u40 40) u104 104),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R u113 Z2557 113),Z3545⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5811 u60 60) u124 124),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1800,(R (R Z6860 u40 40) u104 104),Z1800,Z1800⟩,Z2764,Z3876⟩,⟨⟨(R Z986 u81 81),Z6102,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2166,(R (R (R Z7376 u40 40) u64 64) u104 104),Z2166,Z2166⟩,(R u113 Z2939 113),(R (R (R (R Z5154 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1216,Z6426,Z1216,Z1216⟩,⟨(R u45 Z2385 45),(R (R Z7799 u40 40) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3306⟩,⟨⟨Z343,(R (R Z5539 u60 60) u124 124),Z343,Z343⟩,⟨(R u93 Z1493 93),Z6636,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2612 113),Z3644⟩,⟨⟨(R Z747 u16 16),Z5886,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,(R (R (R Z7015 u40 40) u64 64) u104 104),Z1834,Z1834⟩,Z2783,(R (R (R (R Z5070 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u28 Z1003 28),Z6172,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2209,(R (R Z7541 u40 40) u104 104),Z2209,Z2209⟩,(R Z2995 u124 124),(R (R Z5185 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5380,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,(R Z6468 u88 88),Z1341,Z1341⟩,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z3351⟩,⟨⟨Z495,(R (R Z5622 u60 60) u124 124),Z495,Z495⟩,⟨(R u93 Z1535 93),(R Z6712 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2661,Z3758⟩,⟨⟨(R Z908 u17 17),(R (R Z6000 u40 40) u104 104),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u109 Z1917 109),(R (R Z7147 u40 40) u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2822,(R (R Z5091 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),Z6244,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2237,(R (R Z7608 u40 40) u104 104),Z2237,Z2237⟩,Z3044,Z5208⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5425,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1380,(R Z6560 u98 98),Z1380,Z1380⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3465⟩,⟨⟨Z550,(R (R Z5714 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1594 93),(R (R Z6819 u88 88) u98 98),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2714 113),Z3813⟩,⟨⟨Z941,Z6048,Z941,Z941⟩,⟨Z2083,(R (R Z7267 u40 40) u104 104),Z2083,Z2083⟩,(R (R Z2866 u40 40) u64 64),(R (R Z5123 u14 14) u78 78)⟩,⟨⟨Z1139,Z6288,Z1139,Z1139⟩,⟨Z2279,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2279,Z2279⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z5265 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5328,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1197 u88 88),Z6392,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2325 109),(R (R Z7758 u64 64) u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩,⟨⟨(R Z298 u78 78),(R (R Z5506 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1470 29),(R (R Z6606 u40 40) u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2578 49),Z3613⟩,⟨⟨(R u12 Z580 12),Z5842,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6868 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2771,Z3880⟩,⟨⟨(R u28 Z991 28),Z6120,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2181,(R (R Z7493 u40 40) u104 104),Z2181,Z2181⟩,Z2953,(R (R (R (R Z5162 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5360 u60 60) u124 124),Z88,Z88⟩,⟨(R Z1224 u8 8),Z6436,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z2395 45),(R (R Z7803 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5550,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1497 93),Z6648,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2616 113),Z3677⟩,⟨⟨(R u80 Z757 80),Z5962,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1854,(R (R Z7060 u40 40) u104 104),Z1854,Z1854⟩,Z2787,(R (R Z5075 u14 14) u78 78)⟩,⟨⟨(R u28 Z1007 28),(R Z6196 u98 98),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2218,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2218,Z2218⟩,Z2999,(R (R (R (R Z5191 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5388,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1352,(R Z6476 u88 88),Z1352,Z1352⟩,(R u80 Z2477 80),Z3359⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5650 u60 60) u124 124),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1565 29),Z6757,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2670,Z3762⟩,⟨⟨Z924,Z6012,Z924,Z924⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z7169 u64 64),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z2835,(R (R Z5097 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z6256 u98 98),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2241,(R Z7622 u64 64),Z2241,Z2241⟩,(R Z3048 u124 124),Z5220⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5440 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,(R (R Z6572 u40 40) u104 104),Z1404,Z1404⟩,(R u49 Z2525 49),Z3491⟩,⟨⟨Z556,(R (R Z5740 u60 60) u124 124),Z556,Z556⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6823 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2734,Z3830⟩,⟨⟨(R Z960 u17 17),(R Z6062 u98 98),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u109 Z2116 109),(R (R Z7312 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2877,(R (R Z5128 u14 14) u78 78)⟩,⟨⟨(R Z1144 u88 88),(R Z6356 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7667 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R Z3182 u46 46) u64 64),(R (R Z5300 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5337 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1202,(R Z6410 u98 98),Z1202,Z1202⟩,⟨(R u109 Z2357 109),(R (R Z7772 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3263⟩,⟨⟨(R u39 Z320 39),Z5521,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1485 93),(R (R Z6614 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2588 49),Z3619⟩,⟨⟨Z618,(R (R Z5854 u60 60) u124 124),Z618,Z618⟩,⟨Z1820,(R (R Z6951 u40 40) u104 104),Z1820,Z1820⟩,Z2775,Z3885⟩,⟨⟨Z995,Z6136,Z995,Z995⟩,⟨(R Z2186 u98 98),(R (R (R Z7504 u40 40) u88 88) u104 104),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z2979,(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5367,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z6446 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2409 109),(R (R Z7808 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3319⟩,⟨⟨(R u65 Z434 65),(R (R Z5574 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1504 29),Z6658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2647,Z3716⟩,⟨⟨(R u80 Z813 80),Z5978,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z7106 u64 64),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u39 Z2801 39),(R (R Z5081 u14 14) u78 78)⟩,⟨⟨Z1019,(R (R Z6204 u40 40) u104 104),Z1019,Z1019⟩,⟨Z2223,(R Z7571 u88 88),Z2223,Z2223⟩,Z3018,Z5195⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5402,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1356 u92 92),(R (R (R Z6538 u40 40) u98 98) u104 104),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2492 49),Z3384⟩,⟨⟨(R u12 Z513 12),Z5671,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1569 29),(R Z6794 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2677,Z3767⟩,⟨⟨Z928,Z6020,Z928,Z928⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z7207 u40 40) u104 104),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R Z2839 u103 103),(R (R Z5102 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R Z6264 u40 40) u104 104),Z1095,Z1095⟩,⟨(R u12 Z2251 12),(R (R Z7645 u88 88) u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3105,Z5233⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5461 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1408 u92 92),Z6584,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2530 49),Z3498⟩,⟨⟨(R Z560 u76 76),(R (R Z5751 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1734 u33 33),(R Z6841 u98 98),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2749,Z3856⟩,⟨⟨Z969,(R (R Z6072 u40 40) u104 104),Z969,Z969⟩,⟨(R Z2133 u97 97),(R Z7337 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z2892 u88 88) u104 104),(R (R Z5136 u14 14) u78 78)⟩,⟨⟨Z1154,Z6368,Z1154,Z1154⟩,⟨(R u109 Z2313 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3202,(R (R Z5311 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5318,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1186,Z6374,Z1186,Z1186⟩,⟨(R u109 Z2318 109),(R (R (R Z7742 u40 40) u98 98) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩,⟨⟨(R u72 Z276 72),(R (R Z5478 u60 60) u124 124),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z6594,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R u113 Z2552 113),Z3506⟩,⟨⟨(R u12 Z567 12),(R (R Z5787 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u39 Z1770 39),(R (R Z6857 u40 40) u104 104),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2757,Z3873⟩,⟨⟨(R Z983 u81 81),Z6086,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2156,(R (R Z7372 u40 40) u104 104),Z2156,Z2156⟩,(R u113 Z2928 113),(R (R Z5144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5342,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,(R (R Z6420 u40 40) u104 104),Z1210,Z1210⟩,⟨Z2382,(R Z7781 u64 64),Z2382,Z2382⟩,Z3299⟩,⟨⟨(R u72 Z332 72),Z5530,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1490 93),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2603 113),Z3639⟩,⟨⟨Z724,(R (R Z5863 u60 60) u124 124),Z724,Z724⟩,⟨Z1828,(R (R Z7009 u40 40) u104 104),Z1828,Z1828⟩,Z2780,(R (R Z5064 u14 14) u78 78)⟩,⟨⟨(R u28 Z1000 28),Z6154,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2198,(R (R Z7531 u40 40) u104 104),Z2198,Z2198⟩,Z2992,(R (R (R (R Z5180 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5377,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 Z1321 28),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2435,(R (R (R Z7814 u40 40) u64 64) u104 104),Z2435,Z2435⟩,Z3333⟩,⟨⟨Z455,(R (R Z5595 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1530 93),Z6676,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2653 u60 60),Z3738⟩,⟨⟨(R Z905 u17 17),(R Z5992 u98 98),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7137 u40 40) u104 104),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2817,(R (R Z5087 u14 14) u78 78)⟩,⟨⟨(R Z1038 u88 88),Z6224,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2233,(R (R Z7605 u40 40) u104 104),Z2233,Z2233⟩,Z3041,(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5415 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u28 Z1368 28),(R Z6552 u98 98),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u113 Z2511 113),Z3462⟩,⟨⟨Z524,(R (R Z5695 u60 60) u124 124),Z524,Z524⟩,⟨(R u93 Z1591 93),(R (R Z6810 u40 40) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2682 49),Z3799⟩,⟨⟨(R Z933 u81 81),Z6034,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z7257 u40 40) u104 104),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2853,(R (R Z5113 u14 14) u78 78)⟩,⟨⟨Z1117,Z6280,Z1117,Z1117⟩,⟨Z2269,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2269,Z2269⟩,(R u109 (R u93 Z3141 93) 109),Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5324 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1194,Z6384,Z1194,Z1194⟩,⟨(R u109 Z2322 109),(R (R (R Z7746 u40 40) u98 98) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u72 Z286 72),(R (R Z5496 u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z6602 u40 40) u104 104),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,Z2575,Z3546⟩,⟨⟨(R u12 Z574 12),Z5839,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1811,(R (R Z6861 u40 40) u104 104),Z1811,Z1811⟩,Z2768,Z3877⟩,⟨⟨(R Z988 u81 81),Z6106,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2174,(R Z7382 u64 64),Z2174,Z2174⟩,Z2942,(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5349 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1219,Z6428,Z1219,Z1219⟩,⟨(R u45 Z2386 45),(R (R Z7800 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z352 u103 103),Z5541,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1494 93),Z6638,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2613 113),Z3649⟩,⟨⟨(R Z748 u16 16),Z5942,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1838,(R Z7021 u64 64),Z1838,Z1838⟩,Z2784,(R (R Z5071 u14 14) u78 78)⟩,⟨⟨(R u28 Z1004 28),Z6180,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2212,(R (R Z7542 u40 40) u104 104),Z2212,Z2212⟩,(R Z2996 u124 124),(R (R (R (R Z5187 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5381,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R Z6470 u88 88),Z1342,Z1342⟩,(R u80 Z2468 80),Z3352⟩,⟨⟨Z505,(R (R Z5635 u60 60) u124 124),Z505,Z505⟩,⟨(R u29 Z1555 29),Z6748,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2664,Z3759⟩,⟨⟨Z920,Z6004,Z920,Z920⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7148 u40 40) u104 104),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2828,(R (R Z5093 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z6246 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2238,(R (R (R Z7611 u40 40) u64 64) u104 104),Z2238,Z2238⟩,Z3045,Z5209⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5428 u60 60) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1400,(R Z6564 u98 98),Z1400,Z1400⟩,Z2522,Z3467⟩,⟨⟨Z551,(R (R Z5722 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1595 93),(R Z6820 u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2719 113),Z3823⟩,⟨⟨(R Z957 u17 17),Z6050,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u45 Z2084 45),(R (R Z7268 u40 40) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2867,(R (R (R (R Z5124 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1140,Z6350,Z1140,Z1140⟩,⟨(R Z2289 u124 124),(R (R (R Z7664 u40 40) u88 88) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3158,Z5273⟩⟩⟩,⟨⟨⟨⟨Z35,Z5329,Z35,Z35⟩,⟨(R Z1198 u88 88),Z6396,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2326 109),(R (R Z7769 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3259⟩,⟨⟨Z300,(R (R Z5507 u60 60) u124 124),Z300,Z300⟩,⟨(R u29 Z1474 29),(R (R Z6608 u40 40) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2579 49),Z3614⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z5847 u60 60) u124 124),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R Z1815 u97 97),(R Z6873 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2772,Z3881⟩,⟨⟨Z992,(R Z6122 u88 88),Z992,Z992⟩,⟨(R Z2183 u98 98),Z7494,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2965,(R (R Z5163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5361,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1226 u8 8),Z6440,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7804 u40 40) u104 104),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5568,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1498 93),(R Z6650 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2617 113),Z3680⟩,⟨⟨Z776,Z5968,Z776,Z776⟩,⟨Z1864,(R (R Z7087 u40 40) u104 104),Z1864,Z1864⟩,(R u39 Z2795 39),(R (R Z5076 u14 14) u78 78)⟩,⟨⟨Z1008,Z6198,Z1008,Z1008⟩,⟨Z2219,Z7546,Z2219,Z2219⟩,Z3011,(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5399,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,(R Z6478 u88 88),Z1353,Z1353⟩,(R u80 Z2480 80),Z3373⟩,⟨⟨(R Z509 u76 76),Z5659,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1566 29),(R Z6767 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2673,Z3763⟩,⟨⟨Z925,Z6014,Z925,Z925⟩,⟨Z1960,(R Z7176 u88 88),Z1960,Z1960⟩,(R Z2836 u103 103),(R (R Z5098 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),Z6258,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2242,(R Z7629 u64 64),Z2242,Z2242⟩,(R Z3049 u124 124),Z5224⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5448,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1405,Z6576,Z1405,Z1405⟩,(R u49 Z2526 49),Z3493⟩,⟨⟨Z557,(R (R Z5747 u60 60) u124 124),Z557,Z557⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6828 u64 64) u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2742,Z3847⟩,⟨⟨(R Z962 u17 17),(R Z6064 u98 98),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u109 Z2121 109),(R (R Z7324 u40 40) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2889 u88 88) u104 104),(R (R Z5131 u14 14) u78 78)⟩,⟨⟨(R Z1145 u88 88),(R Z6362 u98 98),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7669 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3195,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5338,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1203,(R Z6412 u98 98),Z1203,Z1203⟩,⟨(R u109 Z2358 109),(R (R Z7773 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3292⟩,⟨⟨(R Z321 u8 8),Z5522,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1486 93),(R (R Z6616 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2589 49),Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5857 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1821,(R (R Z6963 u40 40) u104 104),Z1821,Z1821⟩,Z2776,(R (R Z5057 u14 14) u78 78)⟩,⟨⟨Z996,(R (R Z6138 u40 40) u104 104),Z996,Z996⟩,⟨(R Z2187 u98 98),(R Z7505 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z2982,(R (R (R (R Z5175 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5370 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R (R Z6454 u88 88) u98 98),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2411 109),(R (R Z7809 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3320⟩,⟨⟨(R u65 Z440 65),Z5576,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z6660,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2649 u60 60),Z3719⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5980,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1868 u98 98),(R (R (R Z7110 u40 40) u88 88) u104 104),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u39 Z2803 39),(R (R Z5082 u14 14) u78 78)⟩,⟨⟨Z1025,Z6206,Z1025,Z1025⟩,⟨Z2224,(R Z7572 u88 88),Z2224,Z2224⟩,(R Z3021 u60 60),Z5196⟩⟩,⟨⟨⟨Z139,Z5404,Z139,Z139⟩,⟨(R Z1357 u92 92),(R (R (R Z6540 u40 40) u98 98) u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3385⟩,⟨⟨(R u12 Z515 12),(R (R Z5677 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1580 93),(R (R Z6798 u40 40) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2678 u124 124),Z3774⟩,⟨⟨Z929,Z6022,Z929,Z929⟩,⟨(R Z1974 u104 104),(R (R Z7219 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2840,(R (R Z5103 u14 14) u78 78)⟩,⟨⟨Z1107,Z6268,Z1107,Z1107⟩,⟨Z2253,(R (R Z7646 u88 88) u98 98),Z2253,Z2253⟩,(R u45 (R u29 Z3115 29) 45),Z5234⟩⟩,⟨⟨⟨Z244,Z5464,Z244,Z244⟩,⟨(R Z1409 u92 92),Z6586,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2531 49),Z3500⟩,⟨⟨(R Z561 u76 76),Z5759,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1735 u33 33),(R Z6842 u98 98),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2750,Z3857⟩,⟨⟨Z970,Z6074,Z970,Z970⟩,⟨Z2136,(R (R (R Z7354 u40 40) u98 98) u104 104),Z2136,Z2136⟩,Z2893,(R (R Z5137 u14 14) u78 78)⟩,⟨⟨Z1155,(R (R Z6369 u40 40) u104 104),Z1155,Z1155⟩,⟨(R u109 Z2314 109),(R (R (R Z7733 u40 40) u98 98) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3205,Z5313⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24038 ok24038)
