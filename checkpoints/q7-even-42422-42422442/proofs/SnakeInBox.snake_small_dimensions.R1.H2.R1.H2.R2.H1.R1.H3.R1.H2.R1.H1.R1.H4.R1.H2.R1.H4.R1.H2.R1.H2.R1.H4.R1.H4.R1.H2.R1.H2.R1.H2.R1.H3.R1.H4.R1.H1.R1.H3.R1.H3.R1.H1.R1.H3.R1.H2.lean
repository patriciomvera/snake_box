import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 9076590807967389319204) (lf 57349)) (node (lf 10330573028832560988180) (lf 7379382255796850196496) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 891797947766325260) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 82472499068936) (lf 876645) (lf 876645))) (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 56628540203047) (lf 8264852997332330070040) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 1130537656821645332) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 738667311682322444) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 900827138058944536) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221927) (lf 6641611579735509680158) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 1130494776941264932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896665) (lf 1153018271562596372) (lf 16577896665) (lf 16577896665))) (node (node (lf 1946329107) (lf 963865983540641827) (lf 1946329107) (lf 1946329107)) (node (lf 9002857884217955877012) (lf 8265006136212335362102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1098979474550980664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3473693) (lf 11812012080) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3539285) (lf 1098968476817358884) (lf 1597575)) (node (lf 972878684850651272) (lf 7084261372214724771856) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 1130485979371716622) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 684626310546522128) (lf 13490004103) (lf 13490004103)) (node (lf 12416589991) (lf 7527091320773662916632) (lf 12416589991) (lf 12416589991)) (node (lf 57730333810761) (lf 85222218137622) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958123) (lf 9530114062) (lf 1958123) (lf 1958123))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460911) (lf 7379562407478526738462) (lf 12953460911) (lf 12953460911)) (node (lf 44535388905489) (lf 792724804284579878) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056427) (lf 7231862349700968775702) (lf 2056427) (lf 2056427))) (node (node (lf 810733705035423890) (lf 963869287243235380) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11437512780695877238806) (lf 8265105227498765598796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384969) (lf 138001863475268) (lf 14564384969) (lf 14564384969)) (node (lf 3309863) (lf 13153992772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 7969876246530466807864) (lf 4630683653)) (node (lf 990895282651873428) (lf 7896017190651223769104) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 1130522263255973902) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 891787499989942280) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 900809545336029200) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 7084261378811794538524) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 11812429872) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 1153011674090078222) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 1008892084880695324) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170899) (lf 7084369475098456277038) (lf 12148170899) (lf 12148170899)) (node (lf 5973254165) (lf 1130534359494672422) (lf 5973254165) (lf 5973254165)) (node (lf 3195139) (lf 140747555340310) (lf 3195139) (lf 3195139))) (node (node (lf 118207768879251) (lf 900825489529700416) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 747682759421771784) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 1130533262130511942) (lf 1826971) (lf 1826971)) (node (lf 3506485) (lf 15972810832) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 8265105194513416765456) (lf 352291) (lf 352291)) (node (lf 918844288368394372) (lf 1130494775867523092) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 96766418878476) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 878288798956634136) (lf 112710479093899) (lf 112710479093899)) (node (lf 1351139265060618252) (lf 8264952078723155656732) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 59928551661581) (lf 851995) (lf 59928551661581) (lf 59928551661581)) (node (lf 134706416615604) (lf 108861583835156) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 96766755176584) (lf 918823944785068062) (lf 96766755176584) (lf 96766755176584)) (node (lf 11363446580124630417428) (lf 7379517383576880857140) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12617969311018801217558) (lf 1130533260654116912) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3211535) (lf 96768163708966) (lf 3211535) (lf 3211535))) (node (node (lf 7896026205551489900690) (lf 963880284506996808) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515701) (lf 1130537656016338952) (lf 1515701) (lf 1515701)) (node (lf 1826975) (lf 1130533263338471512) (lf 1826975) (lf 1826975)) (node (lf 3408193) (lf 135255903092846) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3391821) (lf 7969822192339821985828) (lf 548871)) (node (lf 101715094462613) (lf 5829873768000938803216) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 972862741059141644) (lf 2056363) (lf 2056363)) (node (lf 942147) (lf 675614716265152520) (lf 942147) (lf 942147))) (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 7379481339386699038744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852103) (lf 16845553686) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742797) (lf 9076536751577721241612) (lf 7315742797) (lf 7315742797))) (node (node (lf 9961376916589078724614) (lf 918841536568459288) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384938639) (lf 7527055295275178770462) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 1130504672546062372) (lf 16040681615) (lf 16040681615)) (node (lf 16577667257) (lf 140747421122580) (lf 16577667257) (lf 16577667257))) (node (node (lf 3556974613) (lf 1008901984982138926) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796951) (lf 7896125297933001785398) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288983) (lf 140749837656120) (lf 6510288983) (lf 6510288983)) (node (lf 3408159) (lf 17181311024) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3490135) (lf 7969786164642314584102) (lf 1335443)) (node (lf 1286299) (lf 8264852992934283558928) (lf 1286299) (lf 1286299)) (node (lf 175926222979120) (lf 1130493675953225742) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876069) (lf 7231916385199915925512) (lf 1876069) (lf 1876069))) (node (node (lf 10268778629) (lf 734172510832263184) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 7527136356769936703512) (lf 11879620745) (lf 11879620745)) (node (lf 99135754527527676485877828) (lf 85222218334230) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958063) (lf 130851414065166) (lf 1958063) (lf 1958063))) (node (node (lf 10671480967) (lf 878301993364799516) (lf 10671480967) (lf 10671480967)) (node (lf 12953460911) (lf 7527172388865490616350) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791060496) (lf 882796796832153638) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 3113068) (lf 8781388851895389683734) (lf 3113068) (lf 3113068))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 138005219033115) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 1098986071620747332) (lf 14564270233) (lf 14564270233)) (node (lf 3457325) (lf 134153572876356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 891820483728162884) (lf 11074084997)) (node (lf 1288046537603203086) (lf 7527091316375616405520) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1614019) (lf 1071941932995690510) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 140746615816200) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 918813493921603600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288686629) (lf 8264852999531353325596) (lf 3288686629) (lf 3288686629)) (node (lf 15772262603) (lf 16845832248) (lf 15772262603) (lf 15772262603)) (node (lf 16443662547) (lf 6789194530728616263694) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090457605750796) (lf 783713199668355102) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929043885775664726162) (lf 8264961095818015064110) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1531272257321074708) (lf 1130538757541249062) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3293443) (lf 96768029491236) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834823) (lf 918839888039215168) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 1130504670667014152) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1130538759688732742) (lf 2056395) (lf 2056395)) (node (lf 3424567) (lf 14496366680) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 1400995) (lf 6715317487938654404632) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 882790749048438804) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9395896332) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 810731499300347928) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189349415) (lf 7896026204447548293148) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124496039062568972) (lf 16846258284) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986798679) (lf 129752305074196) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422740499) (lf 963857187447791646) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 7527136372163099492404) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748119) (lf 1130537658700693552) (lf 119311441748119) (lf 119311441748119)) (node (lf 3457297) (lf 11140726822) (lf 3457297) (lf 3457297))) (node (node (lf 1253401) (lf 963882476215304259) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 1130484879725854732) (lf 12953526425) (lf 12953526425)) (node (lf 23623114840) (lf 138004547862632) (lf 23623114840) (lf 23623114840)) (node (lf 3522881) (lf 6789149506826970382372) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 7305793448880598712356) (lf 1106053)) (node (lf 119307280490633) (lf 7084252365015470014480) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559197) (lf 1130533258238197772) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 96766150443016) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143286557491204) (lf 3359103) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282290311) (lf 6715425574329711493144) (lf 12282290311) (lf 12282290311)) (node (lf 48933166964745) (lf 1130494776001740822) (lf 48933166964745) (lf 48933166964745)) (node (lf 893005) (lf 6051207674188580175886) (lf 893005) (lf 893005))) (node (node (lf 96216999387275) (lf 1008889885857701912) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 7379508364282998194206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 1130512369127571492) (lf 16040845455) (lf 16040845455)) (node (lf 17248755897) (lf 108861718052886) (lf 17248755897) (lf 17248755897))) (node (node (lf 99516071190675) (lf 864790088797028387) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 7896107289032050409536) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 1130512371275055172) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522847) (lf 118759604551736) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3473755) (lf 7969822198936891752496) (lf 872488965)) (node (lf 1286173) (lf 7379481334988652527632) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 1130500273023090702) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258149) (lf 828737103596027912) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 711647910458277904) (lf 110511187435657) (lf 110511187435657)) (node (lf 101166882275492) (lf 7896107267041817853976) (lf 101166882275492) (lf 101166882275492)) (node (lf 119310502125705) (lf 1098963531296833558) (lf 119310502125705) (lf 119310502125705)) (node (lf 17248936113) (lf 6125057700878335901710) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187857) (lf 878307490923020316) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 8265060166213724373022) (lf 1450129) (lf 1450129)) (node (lf 679955) (lf 91269867634726) (lf 679955) (lf 679955)) (node (lf 3129454) (lf 7969876227838769135638) (lf 3129454) (lf 3129454))) (node (node (lf 47830836387863) (lf 900819991971561526) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 698139315229851656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 108857020432411) (lf 1827037) (lf 1827037)) (node (lf 3457327) (lf 118760544075846) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 972885278631592004) (lf 13221601413)) (node (lf 855771350710796430) (lf 7527136352371890192400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 1107970730014720014) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957189) (lf 963849490866397200) (lf 1140957189) (lf 1140957189)) (node (lf 7315218469) (lf 7379481341585722294300) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 13288128539) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 82473304375316) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 819741998096760862) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864371) (lf 8265006131814288850990) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 891809493645049904) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 11006509092) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532435) (lf 963875884313002048) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719513) (lf 1130512367248523272) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101304989) (lf 10402725968) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 135254426697816) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3162487) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 7895909108658213191704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430052551) (lf 85222083919892) (lf 14430052551) (lf 14430052551)) (node (lf 1621353597059760200) (lf 135249326424076) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918820095555379338) (lf 819744752580083736) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 61026184060943) (lf 7896071240443822080028) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 16375832692) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880279) (lf 6125057704176870785044) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 810743593928343587) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 7896107282434980642868) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 1130511270958104632) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 134151559610406) (lf 3211543) (lf 3211543))) (node (node (lf 31337759301641) (lf 1008923970718318659) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 738675560435449868) (lf 1564861) (lf 1564861)) (node (lf 141302345474265) (lf 1130534364192292972) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227973) (lf 747687705076613156) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 891802893152731172) (lf 1597573)) (node (lf 972861642219094152) (lf 8264843985735028801552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 1130537656284774412) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 9127460872) (lf 1892547) (lf 1892547))) (node (node (lf 9731907719) (lf 3473791) (lf 9731907719) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 7896017195049270280216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1130504671606538262) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 96766553096206) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 878288799225069596) (lf 9731956871) (lf 9731956871)) (node (lf 4362477615) (lf 7084369466302363254814) (lf 4362477615) (lf 4362477615)) (node (lf 130856783528078) (lf 1130533259848810532) (lf 130856783528078) (lf 130856783528078)) (node (lf 135256306548920) (lf 17181098006) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 99516071190661) (lf 900818886352986164) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 8265105220901695832128) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 972885277557686299) (lf 5973286937) (lf 5973286937)) (node (lf 3162407) (lf 134152767569976) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 891809490222497840) (lf 1409392645)) (node (lf 103914386137229) (lf 6715425569931664982032) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 891797947900542990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 882780300735184904) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 810727102260609040) (lf 1006739467) (lf 1006739467)) (node (lf 101166882259080) (lf 8265105198911463276568) (lf 101166882259080) (lf 101166882259080)) (node (lf 110514207752328) (lf 11007123492) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973843120) (lf 7969732108252646506510) (lf 15973843120) (lf 15973843120))) (node (node (lf 26939175854089) (lf 918823944650850332) (lf 26939175854089) (lf 26939175854089)) (node (lf 3691405331) (lf 7379508373079091216430) (lf 3691405331) (lf 3691405331)) (node (lf 1089988771729391762) (lf 91269867831334) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248821441) (lf 891795196571336726) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 963870381587324982) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 10402988040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 972886381565771846) (lf 1810587) (lf 1810587)) (node (lf 3326259) (lf 17181491270) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7231862348606289805445) (lf 3260777) (lf 972886378143219782) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 7896107262643771342864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 10403086356) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 6051207673089068548108) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946263557) (lf 734172511369134104) (lf 1946263557) (lf 1946263557)) (node (lf 7315267597) (lf 7084360458003596869660) (lf 7315267597) (lf 7315267597)) (node (lf 59928551710733) (lf 1269840) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852564533) (lf 91269397528596) (lf 7852564533) (lf 7852564533))) (node (node (lf 79724123619464) (lf 900809546275553310) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 7896125293534955274286) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 972874286937866288) (lf 65426915254295) (lf 65426915254295)) (node (lf 3227913) (lf 130852890460196) (lf 3227913) (lf 3227913))) (node (node (lf 118209782210711) (lf 1008913531800387648) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 137997836943368) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 138004682096720) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 2097256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 10134610055) (lf 10134610055)) (node (lf 125906229436549) (lf 7084261376612771282968) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503909063) (lf 85222084116500) (lf 15503909063) (lf 15503909063)) (node (lf 7449960523) (lf 6789140486433576091660) (lf 7449960523) (lf 7449960523))) (node (node (lf 17043571204107) (lf 864774695835664408) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142049619144025096206) (lf 8265042150715703230492) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1062970472097464516) (lf 16846340214) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577650871) (lf 7969732111551181389844) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 864786796906020910) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8265105214304626065460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1130522266074546232) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424537) (lf 107763951239216) (lf 3424537) (lf 3424537))) (node (node (lf 48929945329673) (lf 6420151563962208682000) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 792718755963994124) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 1130538762775740532) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227975) (lf 7231916400593078714404) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 1153018272636338212) (lf 155653)) (node (lf 10330573028832560988168) (lf 7526956208386795044880) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 1130512367516958732) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 6124994647185017716744) (lf 827459) (lf 827459))) (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 6641611576436974796824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 1130538756333289492) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 8707601870102859120652) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 918817891967852568) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 6715398556030482104350) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097415308) (lf 792723704772952100) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577896633) (lf 9076626827968315326484) (lf 16577896633) (lf 16577896633))) (node (node (lf 15944596496389) (lf 963865988708352046) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002857885867424645268) (lf 7527172402059630149686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1130537659237564472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3490077) (lf 130853695766576) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1107975676206317604) (lf 1204363)) (node (lf 237595) (lf 7379409277394614468624) (lf 237595) (lf 237595)) (node (lf 864796144030826654) (lf 9529679886) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990851) (lf 135249057988616) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 734170311808974864) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879637129) (lf 7896026202248525037592) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852041) (lf 137998776270870) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943791) (lf 118756785979406) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480971) (lf 810733699330375708) (lf 10671480971) (lf 10671480971)) (node (lf 11879702673) (lf 7527136360068471586846) (lf 11879702673) (lf 11879702673)) (node (lf 53331750395921) (lf 1130500274633703462) (lf 53331750395921) (lf 53331750395921)) (node (lf 25502318700) (lf 7305649325995941199894) (lf 25502318700) (lf 25502318700))) (node (node (lf 810731505810817156) (lf 963869282075697204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 138000520839195) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 1130533261996294212) (lf 14564384921) (lf 14564384921)) (node (lf 3326247) (lf 118760409858116) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 882806689014251576) (lf 4630814725)) (node (lf 990895282651873420) (lf 8264952072126085890064) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 85221681463310) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 972852292208951304) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 900799095143686160) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 7379409283991684235292) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 16845766704) (lf 7181279307) (lf 7181279307)) (node (lf 7986896979) (lf 6789149494732342476814) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398541) (lf 1008895937198424092) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308936883) (lf 7379517380278345973806) (lf 16308936883) (lf 16308936883)) (node (lf 7852466197) (lf 1098969578946330662) (lf 7852466197) (lf 7852466197)) (node (lf 3219847) (lf 972859989864153110) (lf 3219847) (lf 3219847))) (node (node (lf 87421443301511) (lf 900825483422752832) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 1130494775062216712) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 1130534361642156102) (lf 1728715) (lf 1728715)) (node (lf 3522869) (lf 16375513168) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 5829873772398985314328) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 1130500273425743892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720901) (lf 783709901133471768) (lf 86321394720901) (lf 86321394720901)) (node (lf 1351139264657915916) (lf 7084369465202851627036) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12249124497688531386436) (lf 1269864) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023543) (lf 9932767252) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 918821190502998046) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530148) (lf 7527091336166825705524) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419557713788950) (lf 1071953478740197424) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244303) (lf 101166210285606) (lf 3244303) (lf 3244303))) (node (node (lf 7896026202252887867526) (lf 1008916274136809539) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 1130538755527983112) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 1130534362850115672) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 135256305746036) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 828752498369429540) (lf 286739)) (node (lf 119307280507029) (lf 6420169578360718196752) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056347) (lf 1130522263121756172) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 675614717875765256) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9739988966106397196292) (lf 3473789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 7527055291976643887128) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 738675561106538518) (lf 57729796874311) (lf 57729796874311)) (node (lf 893035) (lf 81373390077966) (lf 893035) (lf 893035))) (node (node (lf 9961448974183116652550) (lf 963853888912646168) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 7895990176750040891422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845511) (lf 882795697320525860) (lf 16040845511) (lf 16040845511)) (node (lf 17248985305) (lf 90170020102166) (lf 17248985305) (lf 17248985305))) (node (node (lf 29139004465157) (lf 1008901980485607470) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508531) (lf 8265060179407863906358) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973401673) (lf 140754334187576) (lf 5973401673) (lf 5973401673)) (node (lf 3440927) (lf 107764488110136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1153022670817132582) (lf 1597587)) (node (lf 1302683) (lf 6641611572038928285712) (lf 1302683) (lf 1302683)) (node (lf 21475369016) (lf 747682759824424974) (lf 21475369016) (lf 21475369016)) (node (lf 7315726437) (lf 7305703361494888349704) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370117) (lf 702640711203520528) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416491657) (lf 7896071238244798824472) (lf 12416491657) (lf 12416491657)) (node (lf 99135164195684672269221896) (lf 137998776467478) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911023) (lf 134149948997646) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 864776894657355804) (lf 11745222791) (lf 11745222791)) (node (lf 11879702673) (lf 7896107270340352737310) (lf 11879702673) (lf 11879702673)) (node (lf 1513262256791027728) (lf 1130511269750145062) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 25502318700) (lf 9076536757075279380502) (lf 25502318700) (lf 25502318700))) (node (node (lf 17044108140563) (lf 864791188308672547) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802505322663) (lf 698134917183275016) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008925627905540248) (lf 1130537660042870852) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3506477) (lf 135253084520516) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 972885277557784644) (lf 13221568645)) (node (lf 157232243359766) (lf 7896026197850478526480) (lf 157232243359766) (lf 157232243359766)) (node (lf 1630403) (lf 1130534357884059662) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 972852293282758664) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 918841536031588368) (lf 1155085) (lf 1155085)) (node (lf 3288686605) (lf 6641611578635998052380) (lf 3288686605) (lf 3288686605)) (node (lf 13758980235) (lf 13153894427) (lf 13758980235) (lf 13758980235)) (node (lf 16577880275) (lf 7969786151448175050766) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090457605750792) (lf 783715955963707422) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1482805) (lf 7379562416274619760686) (lf 1482805) (lf 1482805)) (node (lf 1531287650886631444) (lf 1130504673351368752) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 3326211) (lf 101166076067876) (lf 3326211) (lf 3326211))) (node (node (lf 118207768879239) (lf 918839882200670272) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 882790748243132424) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 140754334302278) (lf 1663131) (lf 1663131)) (node (lf 3178809) (lf 129756868477016) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617434119) (lf 3309935) (lf 2617434119) (lf 2617434119)) (node (lf 1466531) (lf 7084252369413516525592) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 1130511268542185492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1108016365720617126) (lf 118756651761676) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 702640716170477700) (lf 810737553325326360) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026184060971) (lf 8264961085922410414108) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124497688531337228) (lf 15973179502) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7986798647) (lf 134150351650836) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 1008895937332641822) (lf 5570224147) (lf 5570224147)) (node (lf 101716973625493) (lf 7896071253637961613364) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1107982275759226928) (lf 122610110881991) (lf 122610110881991)) (node (lf 3522833) (lf 118758396592166) (lf 3522833) (lf 3522833))) (node (node (lf 13745439023113) (lf 1008918477656555596) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515673) (lf 698140415009931276) (lf 1515673) (lf 1515673)) (node (lf 23623114832) (lf 138004682096744) (lf 23623114832) (lf 23623114832)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 7969876235535350530084) (lf 1138821)) (node (lf 119309428007061) (lf 7379400270195359711248) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058205) (lf 1071941932861472780) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143287027277830) (lf 3383707) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 7084360455804573614104) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 792718756635082774) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 6789077437138304417806) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731956875) (lf 1008913529116033048) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959783715618958) (lf 7527082316872943042590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783528134) (lf 972867689868099620) (lf 130856783528134) (lf 130856783528134)) (node (lf 140753999134936) (lf 10066984982) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 8265042170506912530496) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106505241) (lf 107757508788251) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178789) (lf 12348883000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7305793455477668479024) (lf 1409359877)) (node (lf 1279038238836817932) (lf 7527055287578597376016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 1130504671069667342) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 828737105206640648) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490069641) (lf 783705503086960656) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 8265042148516679974936) (lf 96768164659336) (lf 96768164659336)) (node (lf 119310502109321) (lf 1130537656955863062) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248919729) (lf 6789140487533087719438) (lf 17248919729) (lf 17248919729))) (node (node (lf 9346855575561) (lf 900809546141335580) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460881) (lf 8265105202209998159902) (lf 12953460881) (lf 12953460881)) (node (lf 16309215443) (lf 137999850012710) (lf 16309215443) (lf 16309215443)) (node (lf 25636552814) (lf 882787997316579350) (lf 25636552814) (lf 25636552814))) (node (node (lf 47832447000599) (lf 900819985864613942) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 1130484879457419272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 108862053679174) (lf 1810643) (lf 1810643)) (node (lf 3162419) (lf 13288407110) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 1107993268392362052) (lf 11074183301)) (node (lf 999886538786652302) (lf 7896071233846752313360) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5167980613) (lf 1130538755930636302) (lf 5167980613) (lf 5167980613)) (node (lf 7986864231) (lf 6051198665889813790732) (lf 7986864231) (lf 7986864231))) (node (node (lf 1946296333) (lf 1008885487810928656) (lf 1946296333) (lf 1946296333)) (node (lf 7315218445) (lf 7527055294175667142684) (lf 7315218445) (lf 7315218445)) (node (lf 44535388921925) (lf 13288824902) (lf 44535388921925) (lf 44535388921925)) (node (lf 958579) (lf 6051207677487115059220) (lf 958579) (lf 958579))) (node (node (lf 97316511015049) (lf 878301993499017246) (lf 97316511015049) (lf 97316511015049)) (node (lf 29140480991253) (lf 7527172397661583638574) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254355) (lf 1130512369932877872) (lf 65426915254355) (lf 65426915254355)) (node (lf 3547567) (lf 118758262374436) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 963875879145463872) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 85221278613512) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 16845176912) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 17181638744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3211639) (lf 10134560903) (lf 10134560903)) (node (lf 12148056197) (lf 8264843990133075312664) (lf 12148056197) (lf 12148056197)) (node (lf 15503794375) (lf 137998642053140) (lf 15503794375) (lf 15503794375)) (node (lf 197919140266056) (lf 17181016076) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 918820095354028164) (lf 819738699561877528) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 25841409253391) (lf 8265006121918684200988) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 16846323828) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880247) (lf 6493992585651732906004) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 8265042163909842763828) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 891813891691561016) (lf 135804116164807) (lf 135804116164807)) (node (lf 3277079) (lf 135251071254566) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 1008923977362178134) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 1130493675819008012) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 1130537662727225452) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342661) (lf 9002758795676143108132) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 972867686445547556) (lf 1138823)) (node (lf 972878684850667668) (lf 6420178585559972954128) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575583) (lf 1107970729880502284) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 118756383326216) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879637157) (lf 8264952076524132401176) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745221) (lf 882790749182656534) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960495) (lf 101164599672846) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719377) (lf 7379517371482252951582) (lf 3288719377) (lf 3288719377)) (node (lf 130856783495310) (lf 1130534359360454692) (lf 130856783495310) (lf 130856783495310)) (node (lf 140753998905528) (lf 6125057705276382412822) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 99516339626117) (lf 900827139937992756) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437233557518980268054) (lf 7896125307828606435400) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 53332287234073) (lf 972885282054144068) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 135252279214136) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 140749300170800) (lf 2483134469)) (node (lf 121506572181645) (lf 7084360451406527102992) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151792) (lf 1130512367651176462) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443613413) (lf 9076680864566774104072) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 819734301515366416) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 6420178592157042720796) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 16845668388) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17181819056) (lf 738668411193950222) (lf 17181819056) (lf 17181819056))) (node (node (lf 44531361898505) (lf 918820090991370268) (lf 44531361898505) (lf 44531361898505)) (node (lf 7717969971) (lf 7527082325669036064814) (lf 7717969971) (lf 7717969971)) (node (lf 7852466259) (lf 137999850209318) (lf 7852466259) (lf 7852466259)) (node (lf 17248821441) (lf 1153030366324899862) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546404981246148614) (lf 1008906383028650038) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 16845438984) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 1130522267014070342) (lf 1827027) (lf 1827027)) (node (lf 3375413) (lf 14496235600) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3309929) (lf 118754235842640) (lf 1105927)) (node (lf 1335331) (lf 8265042144118633463824) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 16845537300) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 7969669056758351577100) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167620109) (lf 702645109250031640) (lf 5167620109) (lf 5167620109)) (node (lf 7315169293) (lf 7379508363183486566428) (lf 7315169293) (lf 7315169293)) (node (lf 59928820162629) (lf 2056272) (lf 59928820162629) (lf 59928820162629)) (node (lf 958517) (lf 96766955749396) (lf 958517) (lf 958517))) (node (node (lf 792713258540826760) (lf 900806791725080606) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864357) (lf 8265060175009817395246) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 1130522265537675312) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293449) (lf 134151425392676) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145159) (lf 918844280247222339) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 1130533257969762312) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321375) (lf 138005084799056) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 134156257230956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3342711) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682161262724) (lf 7379409281792660979736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430036103) (lf 137998642249748) (lf 14430036103) (lf 14430036103)) (node (lf 13355938164705535279146) (lf 7231862344203410636812) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 25839664226315) (lf 900803493189935128) (lf 25839664226315) (lf 25839664226315)) (node (lf 11142328842871013457958) (lf 7896125283639350624284) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 990904631520952460) (lf 2097179) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 135805995245751) (lf 738671709728833556) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15944596496403) (lf 900815587817930787) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 7379562420672666271798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 138001058168888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375389) (lf 108863462883376) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846101) (lf 6641512492847125954576) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 1130500272888872972) (lf 1564843) (lf 1564843)) (node (lf 140752589668568) (lf 76974940848136) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293511) (lf 7305703376888051138596) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 7231952429390097743908) (lf 548869)) (node (lf 10330573028832560971784) (lf 7895891089861657165840) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 85221547048972) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 7231799291609604079624) (lf 843843) (lf 843843))) (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109418018) (lf 6715398552731947221016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259987013) (lf 10066550806) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 8781388846397831544844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750407) (lf 918823944382414872) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971407) (lf 7084333437505344225310) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 1130500274499485732) (lf 16040681671) (lf 16040681671)) (node (lf 17249001689) (lf 1153029266679037972) (lf 17249001689) (lf 17249001689))) (node (node (lf 29139004497941) (lf 963865983540813870) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1107986673805738040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522845) (lf 134152230699056) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3408215) (lf 140748495061028) (lf 1335435)) (node (lf 253979) (lf 7526983229984559317008) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 10403037198) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 17180983304) (lf 1990819) (lf 1990819))) (node (node (lf 9731907717) (lf 684626312694005776) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 8264961083723387158552) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 972862741730230294) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 9530310670) (lf 1958119) (lf 1958119))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 11745222795) (lf 11745222795)) (node (lf 1450159) (lf 7896071241543333707806) (lf 1450159) (lf 1450159)) (node (lf 53331750363153) (lf 828753601303609382) (lf 53331750363153) (lf 53331750363153)) (node (lf 25502318700) (lf 7969732112650693017622) (lf 25502318700) (lf 25502318700))) (node (node (lf 810733704834072708) (lf 1008905283517022260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 138003205521435) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 1071964473856475204) (lf 15101272265) (lf 15101272265)) (node (lf 3375405) (lf 13154189380) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 101162049732664) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 7084369458605781860368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 137998239596558) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 74773770665992) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 900827137522073616) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 7526983236581629083676) (lf 15771984011) (lf 15771984011)) (node (lf 12175328511995280900106) (lf 12348489755) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986896947) (lf 747675608838094862) (lf 7986896947) (lf 7986896947))) (node (node (lf 44533509398537) (lf 1008892084880957468) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388627) (lf 7527091332868290822190) (lf 12282388627) (lf 12282388627)) (node (lf 7852302357) (lf 1130537658029604902) (lf 7852302357) (lf 7852302357)) (node (lf 3227907) (lf 140747555536918) (lf 3227907) (lf 3227907))) (node (node (lf 100615985504407) (lf 900827140743299136) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405154423445291032) (lf 1130500272620437512) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056403) (lf 1098987171132375110) (lf 2056403) (lf 2056403)) (node (lf 3359031) (lf 16509747280) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3244399) (lf 1543626759) (lf 1543626759)) (node (lf 1351843) (lf 6420169582758764707864) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 828747553519894548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 783715955561054232) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351139265060569100) (lf 7379517370382741323804) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 12248998395249496195084) (lf 2056296) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986896983) (lf 118757188632596) (lf 7986896983) (lf 7986896983))) (node (node (lf 1543675923) (lf 963857187447529502) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 8264961099116549947444) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419007622332438) (lf 1130534360165761072) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3375377) (lf 107763280150566) (lf 3375377) (lf 3375377))) (node (node (lf 7896026205551489900678) (lf 1008916280780783688) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 698136016963354636) (lf 12953526425) (lf 12953526425)) (node (lf 193520556769360) (lf 1130537661385048152) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473729) (lf 17181868148) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 8781478931584518651940) (lf 548883)) (node (lf 101715094462601) (lf 6641530507245635469328) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 85221547245580) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 1153003977105915912) (lf 1892581) (lf 1892581))) (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745419399) (lf 7895990173451506008088) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 1130493676490096662) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 6051198666989325418510) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448981879765196806) (lf 963859940656201752) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8781505959783715651750) (lf 8264925058224903012382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 1130511269615927332) (lf 14966907023) (lf 14966907023)) (node (lf 17248985273) (lf 101165136543766) (lf 17248985273) (lf 17248985273))) (node (node (lf 3557007381) (lf 1008913530592428078) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 8265105215404137693238) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 891820483057057819) (lf 5973401625) (lf 5973401625)) (node (lf 3473695) (lf 108863999754296) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 8781623047872106397734) (lf 7158066364012550996100)) (node (lf 1269907) (lf 6715398548333900709904) (lf 1269907) (lf 1269907)) (node (lf 21475369008) (lf 1130494775464869902) (lf 21475369008) (lf 21475369008)) (node (lf 7852597349) (lf 792708308187611144) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004101) (lf 878287698908119056) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 8265006119719660945432) (lf 12416589961) (lf 12416589961)) (node (lf 119310502125765) (lf 1130533258909286422) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248936173) (lf 135249460641806) (lf 17248936173) (lf 17248936173))) (node (node (lf 11745353871) (lf 864780749122306076) (lf 11745353871) (lf 11745353871)) (node (lf 12953460881) (lf 8265042151815214858270) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 891803996086911014) (lf 1728595) (lf 1728595)) (node (lf 25636552814) (lf 7305658333195195957270) (lf 25636552814) (lf 25636552814))) (node (node (lf 30238247673875) (lf 864791194952532022) (lf 30238247673875) (lf 30238247673875)) (node (lf 135801968320663) (lf 1130480481410842632) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 1107993270875504708) (lf 680011) (lf 680011)) (node (lf 3359023) (lf 17181474884) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 107759119499332) (lf 10000375941)) (node (lf 157232243359758) (lf 8264961079325340647440) (lf 157232243359758) (lf 157232243359758)) (node (lf 1663171) (lf 1098963530759962638) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1107960283043528712) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140957195) (lf 963849490866135056) (lf 1140957195) (lf 1140957195)) (node (lf 7315267627) (lf 6715398554930970476572) (lf 7315267627) (lf 7315267627)) (node (lf 1925323) (lf 13154607172) (lf 1925323) (lf 1925323)) (node (lf 16309182643) (lf 8781478919489890746382) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389090457605734408) (lf 810737553727979550) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339638579237) (lf 7527136368864564609070) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650483863572) (lf 882802294390292528) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 3416479) (lf 107763145932836) (lf 3416479) (lf 3416479))) (node (node (lf 118209782161559) (lf 918841539252813888) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 1130511267736879112) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 118757658394704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211577) (lf 130856380121176) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 7379400274593406222360) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 891797948303196180) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 197919140266084) (lf 9396092940) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7526974222789667537028) (lf 810731500307120152) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189316623) (lf 7379562406379015110684) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871749) (lf 16846274670) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 135249863294996) (lf 7986667575) (lf 7986667575))) (node (node (lf 82814444134824463330082835) (lf 1008893184392585246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 8265006135112823734324) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1130538758212337712) (lf 135804250415303) (lf 135804250415303)) (node (lf 3391763) (lf 11140923430) (lf 3391763) (lf 3391763))) (node (node (lf 31337759301653) (lf 1008918473160097859) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 10403020812) (lf 417835) (lf 417835)) (node (lf 193520556769360) (lf 138005084799080) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178821) (lf 7305658340891777351716) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 882795693897973796) (lf 1204357)) (node (lf 119309428007049) (lf 7526974222785304559632) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565801316508) (lf 1130534357749841932) (lf 105565801316508) (lf 105565801316508)) (node (lf 1925351) (lf 107761266884616) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277828) (lf 3408255) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 100617059360903) (lf 7379508360984463310872) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 1130500273559961622) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676941) (lf 90169483231246) (lf 15906676941) (lf 15906676941))) (node (node (lf 87420906365063) (lf 734173611149213724) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 7896017198347805163550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122059348295822) (lf 1130522264732368932) (lf 122059348295822) (lf 122059348295822)) (node (lf 140753999134904) (lf 118757322850326) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 86321931657349) (lf 864790088998453300) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258023) (lf 7896125303430559924288) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288969) (lf 107762542051396) (lf 6510288969) (lf 6510288969)) (node (lf 3195173) (lf 129754720993336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 882802289357127728) (lf 2483101701)) (node (lf 156132597514260) (lf 7895990169053459496976) (lf 156132597514260) (lf 156132597514260)) (node (lf 869299194305118384) (lf 882790748645785614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 882780299124572168) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490135177) (lf 783715955024183312) (lf 13490135177) (lf 13490135177)) (node (lf 101166211170440) (lf 7896125281440327368728) (lf 101166211170440) (lf 101166211170440)) (node (lf 118760746303684) (lf 1130538756467507222) (lf 118760746303684) (lf 118760746303684)) (node (lf 17181819116) (lf 7231862345302922264590) (lf 17181819116) (lf 17181819116))) (node (node (lf 26939175854093) (lf 900805692213452828) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 6715425586424339398702) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 972868789379727398) (lf 14430134419) (lf 14430134419)) (node (lf 2105569) (lf 1153029266813255702) (lf 2105569) (lf 2105569))) (node (node (lf 30238650327059) (lf 900827140072210486) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 1130485978969063432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 138001997496390) (lf 1810635) (lf 1810635)) (node (lf 3195187) (lf 134153707094086) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 972886377069412422) (lf 13221666949)) (node (lf 999903581552459926) (lf 8265006115321614434320) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 698140415546802196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 666609716033650700) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143965709) (lf 1008885487811190800) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288637453) (lf 7895990175650529263644) (lf 3288637453) (lf 3288637453)) (node (lf 59928820162635) (lf 16845946950) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679221) (lf 6789077440436839301140) (lf 7852679221) (lf 7852679221))) (node (node (lf 97316510998665) (lf 864780749256523806) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 7896107279136445759534) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 96767425773616) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 11006705700) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488007) (lf 1008911880586788928) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 137997836746760) (lf 12416639129) (lf 12416639129)) (node (lf 123160135041180) (lf 138004547862608) (lf 123160135041180) (lf 123160135041180)) (node (lf 3440955) (lf 16375513192) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3228023) (lf 11208302727) (lf 11208302727)) (node (lf 15369412773) (lf 6420178589958019465240) (lf 15369412773) (lf 15369412773)) (node (lf 13490512007) (lf 972862741596012564) (lf 13490512007) (lf 13490512007)) (node (lf 197919140249672) (lf 6125057699778824273932) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 918820095555379332) (lf 864774695634100248) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 61026049810471) (lf 7527172387765978988572) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 16509747227) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 6789140490831622602772) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 819750793317302307) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 7896125296833490157620) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1130512370469748792) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 17181229094) (lf 3326231) (lf 3326231))) (node (node (lf 48932092846103) (lf 5756068777307456864272) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 747682759690207244) (lf 1548459) (lf 1548459)) (node (lf 123709958095064) (lf 1130537662861443182) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 9076545771971115532324) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 8781623046772594769956) (lf 1204359)) (node (lf 7969822186296669536392) (lf 6641539514444890226704) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292335) (lf 1130538755796418572) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 9127657480) (lf 1990891) (lf 1990891))) (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (node (lf 12416508069) (lf 7084369463003828371480) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 1130511268676403222) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927727) (lf 107761669537806) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671497359) (lf 783712101566103580) (lf 10671497359) (lf 10671497359)) (node (lf 35737416622097) (lf 7527091324072197799966) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978770662473870) (lf 1130537657895387172) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140753864687800) (lf 6493992586751244533782) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 6641530511650192507012) (lf 918833290969448500) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512781245968695334) (lf 8265060189303468556360) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101272279) (lf 1130522266879852612) (lf 15101272279) (lf 15101272279)) (node (lf 3227943) (lf 17181376568) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 8781623053369664536624) (lf 4630618117)) (node (lf 846763051944411276) (lf 7379508356586416799760) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231119024) (lf 85221681266702) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676933) (lf 891787498379329544) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 864780748316999696) (lf 5033287691) (lf 5033287691)) (node (lf 385067) (lf 6641539521041959993372) (lf 385067) (lf 385067)) (node (lf 118760746303624) (lf 11141341222) (lf 118760746303624) (lf 118760746303624)) (node (lf 17181802672) (lf 9002749776382260445198) (lf 17181802672) (lf 17181802672))) (node (node (lf 44533509398543) (lf 963859940924637212) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031301390908245950482) (lf 7896017207143898185774) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852417045) (lf 1130533259983028262) (lf 7852417045) (lf 7852417045)) (node (lf 3162371) (lf 972859988790345750) (lf 3162371) (lf 3162371))) (node (node (lf 87421443301523) (lf 1008906378532118582) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 738675560167014408) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 108862053875782) (lf 1827019) (lf 1827019)) (node (lf 3391797) (lf 852048) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 135247849914448) (lf 1006706695)) (node (lf 303139) (lf 7896125277042280857616) (lf 303139) (lf 303139)) (node (lf 125907840311429) (lf 1130493676355878932) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 90169349013516) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 734173610880778264) (lf 86321394720907) (lf 86321394720907)) (node (lf 1351106279309082636) (lf 7527082315773431414812) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 44535388872717) (lf 14496235547) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662517) (lf 101165002326036) (lf 16443662517) (lf 16443662517))) (node (node (lf 96766755192972) (lf 900827138461597726) (lf 96766755192972) (lf 96766755192972)) (node (lf 64325255864341) (lf 8265105211006091182126) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 96767425970224) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 135250937036836) (lf 3326217) (lf 3326217))) (node (node (lf 6715326495144419672198) (lf 918844288233209928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 1130534357481406472) (lf 12953526453) (lf 12953526453)) (node (lf 1827031) (lf 118757658525784) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 7526983234382605828120) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1130533258775068692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 7305649320498383061004) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 900809545872900120) (lf 17043571204103) (lf 17043571204103)) (node (lf 11142328842871013457934) (lf 8265060165114212745244) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1062962225558880396) (lf 2097403) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1112522164304265398) (lf 6789149498030877360148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677893651) (lf 900815593925050414) (lf 1677893651) (lf 1677893651)) (node (lf 9002857885867424759956) (lf 7527136373262611120182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 1130533261190987832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3391773) (lf 11811815472) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846089) (lf 6715299469142098378768) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 1130504670935449612) (lf 1564827) (lf 1564827)) (node (lf 140752589652184) (lf 78074452492296) (lf 140752589652184) (lf 140752589652184)) (node (lf 3342663) (lf 7969786163542802956324) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286727) (lf 3375437) (lf 7305739405685070168100) (lf 286727)) (node (lf 84122774184073) (lf 8264825971336519286800) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 137998105182220) (lf 1400987) (lf 1400987)) (node (lf 876611) (lf 7305586267904576503816) (lf 876611) (lf 876611))) (node (node (lf 40133315338247) (lf 3416479) (lf 40133315338247) (lf 40133315338247)) (node (lf 10847144907794593103878) (lf 7084333434206809341976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 10403102742) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 9002749775282748817420) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 918817891968114712) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 7379481342685233922078) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 828752501791981604) (lf 13624729743) (lf 13624729743)) (node (lf 17249001657) (lf 972858889278717972) (lf 17249001657) (lf 17249001657))) (node (node (lf 1946361877) (lf 1008901980485435427) (lf 1946361877) (lf 1946361877)) (node (lf 31339772796967) (lf 8265042165009354391606) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1130538758749208632) (lf 1777753) (lf 1777753)) (node (lf 3359007) (lf 135251742343216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3424599) (lf 6789194543922755797030) (lf 1597579)) (node (lf 221203) (lf 7895918111459421437968) (lf 221203) (lf 221203)) (node (lf 175926222979120) (lf 16845488142) (lf 175926222979120) (lf 175926222979120)) (node (lf 8929278100447367282850) (lf 7305658325498614562824) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 878285499884830736) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416589989) (lf 7379562404179991855128) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745161) (lf 1130522263792844822) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911023) (lf 129751902421006) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911367) (lf 819740898585133084) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783057) (lf 8265006123018195828766) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513254010118275088) (lf 1130504672680280102) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3113076) (lf 738672809240461334) (lf 3113076) (lf 3113076))) (node (node (lf 810733705035423876) (lf 1008905279020490804) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135801968418983) (lf 138004682096667) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272217) (lf 1130534361507938372) (lf 15101272217) (lf 15101272217)) (node (lf 3391789) (lf 129755526299716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 1153055657374416952) (lf 10000343173)) (node (lf 1302559) (lf 7379517363785671557136) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1130533258372415502) (lf 680003) (lf 680003)) (node (lf 1099008066820014244) (lf 1107960283043332104) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13624270987) (lf 918813493921341456) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981793255562) (lf 7895918118056491204636) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1679563) (lf 12349300792) (lf 1679563) (lf 1679563)) (node (lf 16577896691) (lf 7969741115451901263886) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244958226898321416) (lf 1008913529384468508) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16308953267) (lf 7896026214343152943150) (lf 16308953267) (lf 16308953267)) (node (lf 1531287650886631492) (lf 1107976778201088038) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 3260675) (lf 91270471270436) (lf 3260675) (lf 3260675))) (node (node (lf 118208171548823) (lf 918839882200645667) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 828747552714588168) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1130537660177088582) (lf 1728667) (lf 1728667)) (node (lf 3408183) (lf 2097232) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3260783) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 6641530511643681980440) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 1130504671472320532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 108861046964236) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 783709902542848024) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 7527091322972686172188) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386380) (lf 15838961772) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7986896951) (lf 9932963860) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422724115) (lf 963859941058854942) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 7379562419573154644020) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1098975076504469552) (lf 119311441748167) (lf 119311441748167)) (node (lf 3408145) (lf 108862791794726) (lf 3408145) (lf 3408145))) (node (node (lf 7896026205551422750854) (lf 963882476215304227) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581241) (lf 698139315498287116) (lf 1581241) (lf 1581241)) (node (lf 193520556769360) (lf 1130538760896692312) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506497) (lf 6494001601647080685604) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 9076626836764408348708) (lf 77978150488493595035746308)) (node (lf 119307280507017) (lf 6715317483540607893520) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559221) (lf 137998105378828) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885))) (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 8264925054926368129048) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 747682760361295894) (lf 57730333745223) (lf 57730333745223)) (node (lf 893029) (lf 6789068429939049660430) (lf 893029) (lf 893029))) (node (node (lf 87420906365067) (lf 963853888912908312) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 7084360459103108497438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 891802896575283236) (lf 16040648847) (lf 16040648847)) (node (lf 16443449529) (lf 107762206408726) (lf 16443449529) (lf 16443449529))) (node (node (lf 86321931657363) (lf 819754099167117364) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 7527172407557188288576) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 891820488761327684) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490079) (lf 12348686392) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3440987) (lf 7231952435987167510576) (lf 1089541)) (node (lf 1269899) (lf 7084333429808762830864) (lf 1269899) (lf 1269899)) (node (lf 175926222979120) (lf 792718756098211854) (lf 175926222979120) (lf 175926222979120)) (node (lf 7047258181) (lf 7231952413996934955016) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268844169) (lf 734173610343907344) (lf 10268844169) (lf 10268844169)) (node (lf 828759099600830600) (lf 7527172385566955733016) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 1130534358420930582) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960177) (lf 17181032462) (lf 16040960177) (lf 16040960177))) (node (node (lf 6420178585566483398790) (lf 864776894858919964) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1581233) (lf 7896125284738862252062) (lf 1581233) (lf 1581233)) (node (lf 712787) (lf 1130512369261789222) (lf 712787) (lf 712787)) (node (lf 3129462) (lf 882787995705966614) (lf 3129462) (lf 3129462))) (node (node (lf 30238650343447) (lf 864791188510081078) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 1130481580922486792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 190221015138330) (lf 1130538759554515012) (lf 190221015138330) (lf 190221015138330)) (node (lf 3408175) (lf 13288210502) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 1107993268392165444) (lf 11074117765)) (node (lf 105014031999119) (lf 7379562399781945344016) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 1130537656418992142) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 78074720927756) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946263563) (lf 963859940119330832) (lf 1946263563) (lf 1946263563)) (node (lf 2885984269) (lf 7084333436405832597532) (lf 2885984269) (lf 2885984269)) (node (lf 1663115) (lf 16845930564) (lf 1663115) (lf 1663115)) (node (lf 9224480056519836713138) (lf 8781623034677966864398) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 810734798842003486) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 7896071250339426730030) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531287650886516756) (lf 1130511270421233712) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 3449251) (lf 108862657576996) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 963875879145439267) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 891797947497889800) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 138003205521488) (lf 15101305037) (lf 15101305037)) (node (lf 3277113) (lf 134154915053656) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 3557072901) (lf 7526974227183351070744) (lf 3557072901) (lf 3557072901)) (node (lf 98531217821732469624815622) (lf 1130512368053829652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 134149814779916) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918813498284261508) (lf 819738698689306648) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060967) (lf 7527136358968959959068) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 16375513115) (lf 112713566560397) (lf 112713566560397)) (node (lf 13798700558169410289718) (lf 17181081620) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 7527172400960118521908) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 882806692436803640) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 130853024677926) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 1008918479804039244) (lf 48929945346069) (lf 48929945346069)) (node (lf 172626681348122) (lf 16845471756) (lf 172626681348122) (lf 172626681348122)) (node (lf 141302345490649) (lf 138005219033192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195205) (lf 7969741127546529169444) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 7969885242734605287460) (lf 1335429)) (node (lf 828746454143238280) (lf 7895909104260166680592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 1098963530625744908) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 108860778528776) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875364007) (lf 7527082313574408159256) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 828747553654112278) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233612) (lf 91268994875406) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 96216999387271) (lf 711654507528044572) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450033) (lf 8264952079822667284510) (lf 1450033) (lf 1450033)) (node (lf 130855441318030) (lf 137999715991588) (lf 130855441318030) (lf 130855441318030)) (node (lf 1153056760913395896) (lf 135249997512726) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 99516339658901) (lf 900818892459933748) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258007) (lf 8265060184905422045248) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288921) (lf 138001863278660) (lf 6510288921) (lf 6510288921)) (node (lf 3309861) (lf 130854232637496) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 882802290967740464) (lf 4630585349)) (node (lf 156132597514252) (lf 8264925050528321617936) (lf 156132597514252) (lf 156132597514252)) (node (lf 9445602264933595545776) (lf 1130511268139532302) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564517) (lf 7969876220142187741192) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 810737552788455440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101166882275464) (lf 8265060162915189489688) (lf 101166882275464) (lf 101166882275464)) (node (lf 972888033719779464) (lf 11006148635) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140753462198448) (lf 7305649321597894688782) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 44531361898509) (lf 900827138327379996) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 7084360467899201519662) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1130522264866586662) (lf 16309182611) (lf 16309182611)) (node (lf 2105537) (lf 891795194960723990) (lf 2105537) (lf 2105537))) (node (node (lf 47830836371475) (lf 918834390481076278) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 9127026696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 972886377069330459) (lf 2056413) (lf 2056413)) (node (lf 3277107) (lf 135253218738246) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 108858631127110) (lf 13221798021)) (node (lf 999903581552459918) (lf 7527172381168909221904) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907840344261) (lf 9932333076) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 82472767504396) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167521805) (lf 1008913528579162128) (lf 5167521805) (lf 5167521805)) (node (lf 7315267621) (lf 8264925057125391384604) (lf 7315267621) (lf 7315267621)) (node (lf 59928551710789) (lf 655387) (lf 59928551710789) (lf 59928551710789)) (node (lf 958565) (lf 90169885884436) (lf 958565) (lf 958565))) (node (node (lf 792713258540826760) (lf 864777994370547742) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412501) (lf 8265042160611307880494) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 138000521101360) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 129753378816036) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532423) (lf 1008911876090257472) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515703) (lf 1130522262853320712) (lf 1515703) (lf 1515703)) (node (lf 15101321431) (lf 130852286480464) (lf 15101321431) (lf 15101321431)) (node (lf 3473723) (lf 16509747304) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 15369281669) (lf 6641539518842936737816) (lf 15369281669) (lf 15369281669)) (node (lf 118210990497927) (lf 1130522263658627092) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 6493992581253686394892) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 864780748853870616) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 7896107269240841109532) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 16510050422) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577781943) (lf 7305649324896429572116) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 864786790262095907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 8265060178308352278580) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 138001057972280) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408153) (lf 101166881374256) (lf 3408153) (lf 3408153))) (node (node (lf 31337759285257) (lf 5829855753602429288464) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 1130494775330652172) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942040) (lf 1130538762373087342) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211591) (lf 1153012775078117412) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 9076770951952484466724) (lf 1335431)) (node (lf 972878684850667656) (lf 6715326490739862650896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 698140415144149006) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 112161125400643) (lf 110511187370119) (lf 110511187370119)) (node (lf 11208532105) (lf 7379517368183718068248) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 1130512368188047382) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493627318318) (lf 108861181181966) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11745239183) (lf 810733698323603484) (lf 11745239183) (lf 11745239183)) (node (lf 4362477585) (lf 8264961087021922041886) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 1130538757407031332) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056435) (lf 6789140491931134230550) (lf 2056435) (lf 2056435))) (node (node (lf 702645114753925252) (lf 918833285130903604) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11437512781245968695318) (lf 8265105225299742343240) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709622509721) (lf 107762542248004) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260711) (lf 108864805060676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 882806687403638840) (lf 2483200005)) (node (lf 990878240020267148) (lf 7527082309176361648144) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620096901296) (lf 137998239399950) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676901) (lf 7969885227341442498568) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 864770297789153296) (lf 9597722763) (lf 9597722763)) (node (lf 7181033515) (lf 6715326497336932417564) (lf 7181033515) (lf 7181033515)) (node (lf 118760746287240) (lf 16845684774) (lf 118760746287240) (lf 118760746287240)) (node (lf 7986913395) (lf 9076536752677232869390) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175837705) (lf 963856087936163868) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282405043) (lf 8264952088618760306734) (lf 12282405043) (lf 12282405043)) (node (lf 7852466245) (lf 1071947981182058534) (lf 7852466245) (lf 7852466245)) (node (lf 3187075) (lf 82470352060438) (lf 3187075) (lf 3187075))) (node (node (lf 100615582834835) (lf 1008913531129298998) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 1130493675550572552) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 138001997692998) (lf 2056415) (lf 2056415)) (node (lf 3424565) (lf 15838576720) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3506539) (lf 1543577607) (lf 1543577607)) (node (lf 319523) (lf 8265060158517142978576) (lf 319523) (lf 319523)) (node (lf 1026932878649893058) (lf 747682760227078164) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 91268860657676) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 711652308504789016) (lf 112709673787531) (lf 112709673787531)) (node (lf 1351139265060618276) (lf 7896017197248293535772) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 59928820162573) (lf 16846094424) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547829) (lf 107762072190996) (lf 16443547829) (lf 16443547829))) (node (node (lf 96766755192968) (lf 918821190502735902) (lf 96766755192968) (lf 96766755192968)) (node (lf 64324987297813) (lf 7084369478396991160372) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788998) (lf 138000521297968) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162383) (lf 17181212708) (lf 3162383) (lf 3162383))) (node (node (lf 7895918115861830975622) (lf 963880277192015939) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 1098963530357309448) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 138003205652568) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 17181802604) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 30239724199943) (lf 7895918115857467949080) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 1130534358286712852) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 7969732107153134878732) (lf 15906726091) (lf 15906726091))) (node (node (lf 25839664226311) (lf 900803493190197272) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318524477583) (lf 8265105201110486532124) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097464460) (lf 747687708499165220) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17249001717) (lf 6789194534027151147028) (lf 17249001717) (lf 17249001717))) (node (node (lf 29139004465171) (lf 918829986595848227) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 7896071254737473241142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1130534360702631992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3440925) (lf 118759067680816) (lf 3440925) (lf 3440925))) (node (node (lf 10330573011789929414664) (lf 7084234350616960499728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056383) (lf 882790748511567884) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 81372987424776) (lf 843877) (lf 843877)) (node (lf 3375433) (lf 792723701350400036) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p39339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c643f8870a287097c03080958cb6450a049c09300020252875c20921d5471e32e9126a38b047c0af51c38efa1e22898c2c308191fbe89887eea383097c32e8288a37f0bb414351bd8ff646cc14351bb8fba1ff489d4659888619642aa846ea373216c338485d90ba1e8a3b9c38d06ba44143b951b78ca20e343b9912b235d46d686087f6a23344643d151b3906e1e8239fc73f0fd946c627a80eea35f18ac33851ad8ce246ae8898852a3530bbc14351198fba1ff42364583889612bc88c45818b0216ec2c151a78d8e190431351a58c82446a844c4492111000e02f81bb000602428d1c3990ee521763ee885d0cd946868bd8063233f216c048875b906e1d6a1dbc66500ee11f21dac3b507f20eda8cec0452337053c8ac510984ba44223b9c25f0ee546660f181e1002a047405b519784be0e3c144912b0ce546563ce919390ee1d8a8c8c6230c2e15bc23e518f802a00440ee518d8022077a3b9c65100d60a221c1c8690ee50dfe1c183f306fd092e112872f20da092a8c5c5dd08e215ea8c4c1c70bbe15fa76ec5d90bf107960f28edd03f23e420f2c1f703fa3b920f0c1e5003a07827f2cfe51ebe0d7c7774f15898e1452768ced11dca3e440f68f149da3462476e81f51da146260fd81ef1e19461e0b7819ca30b16948c1c7350bf5460601180e1211d45fe06b91010d220b848bec88b0f5321bc3d440c78a36144c063812ea2f7193c3385179857a0bf28bbc64504f545d605f80eaa2e7048c0164299883e108414c51718892191413d8193005a0384233516f883a0eba8b6c16f03bd41fe83f82fca2d708ac07a8254a2d31f7442e516780de459633891638e7e214a8b0c16f0345457e39b86bca2bb02fc097515b8bba17328acc0bf01dd4276115909d0b99455e13391558cce0a628a9c5b10b6a144a8a8c4490b9e119a2fec3e7087909562f082548bf717f42d885faa29f22743edc3ef0fd61f6a8a6c39f2297225c3e4c87d0f914526224864108cd432e21090ca848708a4121514787ce10d28a2c5db0be9449e0319126a2870e3c14451418232057a89fc7550e7f1cfc3fa846ca27b007c313513b8cba11b6221846ca273110c037846ea26f0cfc206513584ce198c3135133a10e1d522b4c1750ad214e23cac795226322043ab512f8cde44b6143912ba10e214a40ac837102944a68898810a24f110c236808f224b1fd443f8754a247360c1ac8c80a24301c428a511f8a8e4476444881d90fa207288dc449096644660258464a22f189c38f86cb0b9922161f787df11261f423a6c8850e9a445641d85e888ab110422a511390fe1fd2888c073016d443e50289fd037227da364c71f0d914436220862f092e1152885c5d90be91b2636485cca2130d64318803f04e1441e317849b0ce144161e2879910fe1f2a07ac16f033d03c6078801301e9422e20f908aa1fb43f42f45103844a06bc12551018d221ca287fc5eb21fb10b487dc84110861f9a87cc22b04a943362ca85e48d6f158c21fc74f0f15095e2dc85b104ad08d611185e90a8608d20d3c3290d6d06860d08015034d10f621f83f108791d0e02a84608e83003c3a18740a18b17ac3bcc73105ff224441c408790fa1de2003c06302823ebc0a0805f1e260504031805d000e3a848668fc0800f04fc0a0808700c2017402d800700023df47508f6905fe43247de83a3075a0a6c3258f8f1ea218c486286711f4221543a1879504e20d2c1ac82db1dc63efc0b7805503461acc105871aa1ef192c3394303818a0c0c09750f5867e0ec2877d0ef025d43ce02a81a2a1e3437c3e650ef8046077a876c87f10a543ae0b781e28f9f21a43e750e98892099402b802c89e318f4278845ea1cf18f42788466a1cb438c338486190fe2182624cc4b18921732871d0df10a94386322805708c5437e4408794a1bb05bc86dc05306ee068a862c0d72189032611780c8a1b3173c868c4c709f51d4e3c885eb0ea621123c3d0d10f0d435e34c8310a1ab099c14c417382e60772869c16f03b943464498838a19f065401650cd8a1e3eba865c5e1045604b412b50bd845242f2864c2670cd20a62863c4110875431632590b6a18716a483050bb845242ea3e1c7530f85430644087ee9047224c41150bf8efa20ea3d3c8870f4d20a6839883a904f210c414474f8e9e209a85ec5d32177104412150b98f7e21f43bf50b7801200043178455216b19c4859c7ef11022152855c321215542c63df887d111142be3a8888ca15b224444150ab87ca10d2854c3db20d5429e0748242a14b09a4135840ca147425421550a18fc21df6443877ca13f4254214509d82ea095284dc7e10f7b221c3de5099889a113c2e650978a5e158a84ad0730fc1424e2099091832e0902847c243047e104c0d1508d87aa087a845c22b038a0952844c64108c9421e43f8798a10b0c74216508382023a62840c89d08521fa63a987e8908f1cfc423860aa0ff41ec398507d813a072410f507b91321ec643787b08f5b224c3d6507982de00b283bc22b04ad41d613982b4a0e7221c44250718fbe41be4498786a0db226c3c7c8430f1d22464498890a0d7103c21a50698c16214c43f8846a0cf224444987de8f07088c18c842d01a61f9c11b87518ea21e0a3b3c77d110e1d9a120c229048141961118234a0c708941255061816a088282fc4cd0a25) (ReplayFast.packedGroup 6 0xa1a7f3cfe71ff644a6894913aa4a718bc337524d8cc211f2925c0732492083c3008f512496493c92682a52016122c803524da1da0ac42d585d924994946429866ca49f11f44408661056216ac2ec85190b6a493638885f8a4931804924924d249d44a6894852aa49f3d443fe8f4b054a47d2926c60124970ab47a552498c0201cc7a8847d110219847a582ad232a3d2474a8f551e8e3d64923c06710bd46567aa84a11ea5043603382ed050e4654086524589ba443291fc71d0d8e1c6a8face951e9e3d1c7a487a380d21e8a300c60123ea489674a8f551e9e488603491718c9e45c28fac07323de220474a901f9eaa3d1c80f8f5ca3db05bc84751e98b76170c28a46019ea21804039820f016e0cc41dd82b11102469a8dec515089a46ce267802ca34f3d542458f4e8c030eec0398f510c020ac444087fc8c0301cc15187fd23de18042508f54a343037401651998e7610f28cbc5db20ed221e2e8823e8ffb221c80b848b20351e8e89d865d05da1ff43d18286a2e348fc236512f8e6e10f2896c62b0cd9429e2ec8f14a03f019c43e46019d72406c7f7901f00ce180404a508f83be078c20f901d8bc241da300c65100ce1e843fd8601202e122c2364601a10e214c3ce88650ca211f433086012039224e432869e910f12842449018910319a423e460185ee180243fc079233121f6328919690f3124c8d0487784ca45c2437c229211d21a6328912e90bf194489648518ca219ca427c651244921361159220909719548de484380c247b2420c06f236520de24791f4906b01748fe48338892469a3f5c06f23d10936112824c84e3174c853425d84ba09c211bc223046d08ce111823284930894124428384be0a0a237c44308dd0a1e12f8286850b097c14247918fd61e423c2c7eb0f091dae3f5876a8faf210c3eb481f90862102407c843103d1f76421880e8edb1f743b6474b8fba1d2a3aec7dd0eb91f4e41b87d28e9320dc3a447fb906e1fea406c86f1019200643788008ed321bc3b447bf90fa1efa3eac8870fa91ed644387b482db221c0b64809910e20223ecc8930fb11f1644987c48e8f21a43a3483190d221e2262c8770989204e43b8812867b220419e47b390fe1eca39ec87f0e7919ee42f867a8c172144305482f909e182a416c84d0c1520ae425860a8b5f20d42d74805905e16ba401c8310b5d1f6641585ae8faf20cc2d747d5905a16ba262c80309891f4e40284c487df1f641f747b98faa0fba3dbc7d707dd1ed63e983ee867b1ed419e47b38f660cf23b6c7b906791d1e3db833c82db1db40b6400f8e8e003a3a2c745001d1cf639e800e8e931d24007474b8e96003a8e6c069239945162e89144a32302048c851c180de47021dbc44b076d0a661338298a2ef09948bb4569889e15a289dc06f22751d0e224874289e3112427850e78892439a181c07b060505de11681768d9f1c7c36742c784d20b1a11ec229047908fe114823e848b08a4122427b84ca09ea230c44908c1119e22484668d0b1c84342447d889611f21a4c26b069114e6227853884a708ac129425984560962128c22b04a1118e224846288bf112422f51ef8cca47ba864c0832191438622490e0a48701a40378eb0a48310041fd83b0a47f1fec41b885b0ce546b6327846b888646b4235523d837a00b291dc65100ce217404a523987ae0782144c65104be488c14452378df21c6291ac5b50a3148ce35486b8a45316bc1f792291065180634f86010cd948c635486baa45f193491191a2a45b12c4225856d076d48ae02584b4a1db16c42da85148f33193c3cc90ed22f5474e31e91d2a453210c3ec47f58696068a3d1c7dd0f451e6612f84430f321fd4144846f070a15440f1476390ee1d8c084512d84be43dc177912ca44f131c27f512f84be0bbc89751198c9e44628e5c64f22c51dd68e58774a44b0254911d12b0ce14886133829904a1487e317864f22c948762e18584a437178490cc4c70a2546062e99180a42f18b433652159076206e443881aa427099c15a521180c219c48f99202a41f428421351ff888647fa906c25f05ee0a1a905c25f0511476e12f865123b546f612f91cd05ee46f289fc64f227d4826099808ea2ab01fc13383ad22a9481e327846ca40b18043375203806607e40485201824a00b28ffc55708dd46a612f91a8a3fb19448df51fb8c5e47e6325866ea3ef04fc04751f58c5a45ea8b4c75d22d219ba8f9d1690eb9473e0b281ef037515de2bb91cea3e314342e651ef889602042bc847c90f7194c424c6770d3e182c43188811091146e43c886910cd002e32986770dde21cc43d88810fba21243ba860b001606ea28bc5170b7a146a8f6c38f220a02523afc87f0ebd219643b8864a3d71a7c436c7a30fba21b23e8c8930fa20fba8dfc25f237d46ce2ab84430cba46cc8f4c38d2381479e1088047016d46ee03791bb2381479637c83b48cb301bc32c51e380de02548ddd1bb0f45478637c858088cb112423251b3a36611ba8efc5c30b7a15ea3b7c87f0edd47761c886eea3b70e3414451d98b8615ea8e9c44900a2474a32cc659236602528ebc4c70a31025612f8094a3ab0dbc0d0425584aa457230cc6190c3600b28d9d1b30ff5474e27a8462a3a313cc27785cca39f15cc2e651cd8caa11b21d3c3a7075610328e5c7dd10f5472644088490c15)) (q (ReplayFast.packedGroup 6 0x172c28a47a385e21a7a01ec03d1ea918062348516807b00f4034860108fe45c201ec03d0f463d3a426c0c1058d1e8e30084b11ea500f67aa8f4f1ea21e8c01e8601095e19a472c807508fe0a94059813d1e9a3d2c7af867310ae204c2a085271dae136c8f68f57109a3c2c0fa910f0d5a0a2c7ac82f113f1396605a86008f471e8c01e43a5a3ea13741d24e5389a61f623d1c2a31e911cfe20d843a8e07136c88643a59e56149a086c77d20c903ee1fa8242815b01ac8ed403d8c023d4401e80ad08fe3aec7f88fff0f46406425790150962406c15880b5016603ec793810d0cb6408c3839024821b04f4086853f20420e943819022874b0e641eb91a681f73fc415880a1016a12c4257901b202a03ec32d9023074a43ac2a08efa81f73aec7f88fff056204341239238815b00f41588601015a11fc39f8e5900ca03ec729473f88fe12bc39f8eb11d6a18bc9178ebf0e0e3b0239fcf470e7e3fe4317922f20021c1c80140ad807a02b430047eda25247f2056c2b108fe02b43f68e599d6219d475b47ed8fda03ee39f86751ff502b605080b5015a11fc25884af01f63a4475c8eb50a823a340b790eb0792068a07dcf470e7e3ff407d8ff88e7f1cfc8fe40fb8ca2019c31791070a820a244298385210e47f478e90eb1de500f67aa803d055a180423f80fb1d623acc035865123b60e343d087fb051211fc316862f1d7a3ad48d284af1d7247fc75b40fb807a18047a880fb1e8d394e8b88fec81f7396472982ad200a18bc6848d070ca2019405a80b3015a11fc3388289245e21544298385201e4304843911323ea0a1c89d8e7905ee401c80684b11dea1994282850b01f5394e032847f1ca53966156847f095e396433a90069cb30194729c73f23b500f601e8e949143214c3a2d113227500f6300847f1ea200f47938f1b0e8a3c8c89d911310a61d8e23f86728e8b3c9c78d865100ce0ab46458c8d016a02cc056847f096212bc7928f1f1e4219949248541220e0e14769885521821d148fa85050a16396407dc0fb11421d8c2e648a18d961bf23b1c23b033d03ee01181710b9a08ec075403d81f600f430080a1016a02cc056847f0ec640647f891bb070a078c0f080230bc23c54077476388fe1d8c3f6d2211fd91d8e23f8f4f0ceb44ec889867481f700f430080a1016a02cc056847f096212bc7a88f5501f63d1a0b1c8550ce503ee12f80670ca21d8c80984410c5e49241c281e30046058c0b78ef90082228422a87ed0fe2421c39e88130a4e03ec14348a189a203ba3b1c0671e9a49242a0838503c605bc76b473fa10e19d201ec2ad0c02028405a847f1ea23ca47408e830ec6228401e8fed0e7e3faa01ec25f232600f42209010914339f473a8e7b227618bc889885322f500f605c806724c6464c808803d24891d8e23f80b51d02028405980ad096639fc45081fb0ec639f473a8e5302de48948dd4763826e02e47428fed1de201a4327846d22da1fe412387629d0b464c7a74e83a00e3fa48c98e789cff405c7f791931cfd3a0680c8ff123263a02450c8a11cfa39d403486590c9e44ec42591bb1d12444c74283850cbe214c0f18837235e00a47438e830cfa20ca450c137114a28144508ff300ce498c77b816f03c60e14905879f0f9e1fd41e24ff39fda01a42aa864f08da3fd48898ff710a61bfc41b8ff29def02e403391931dee00e4805838503c6058c3a4924b90b619ca805c03924c6019c05c813724161e6c3a0816303be091c805519380ce02e409b913b23761fe41c2919303c2091c0844f29855a180405080b501663d4425884af1e5149263178288a48b47d43f690870e7a482c0b19225870a078a794cf2923da3b5c7a5919583f63d4a794d249211e2284452816302de3d347948ef11ca63bec03380b9007a492a794cf4d1142229402091951fde39fc80d80671e5146562a08f4c8c034654300807511024892902c62d0ce147d601e9244a03f407c59581af1709407e0d981b1163518063008e9490bf214c843920a8c03217c8ca860123e94026293866f09a249a2300c85f232a1804156901e9e5302e4925485f8c02465403b924d076e4024156885e8f3b107c12c47459e4e3c6c794806705ee0a1c3ce908710ca214c902869e82171d14085526d8d52145a931c6510cba40628d3c9fd0362292a8cacf51234e3d449319194821b04f40865263a4c601dc23e860d223546568ca8f50a03f3d3c7858f4b203e3d1a935c411048149a63148462a4cf107c128501f871a46ea804d01f1e953bd68028ef50a824022923c34102ed217e92380651eaa3d1c7ac885f1e91491e7938f1b1e52491c78e52658ba608fa925d24b2489498e7a684971ea91d168c987448e7f193c034803d0e7e4912795c8130fe13c7e7938f1f1e423cac78d862f00ce213a930c7910b5d19d642986738cea17fc339525f8c7a489a92ec4cb0191496e6878d110b9949661c1800ea4af1784129524f8e921e82925c73d0fd9492674a81371cb918060398601002a02a48475243a166494a894d12b24a5402e033810923261e7490591c10ca240627f3c4cf0a31180630080732492083c05b813124960cc49278fe7054a3acc8059221200d3f9e7a885ab0bc63f9c9218eb722523ac2921c52b1022421c8899243203244ec7f85243a3fa3fb49219206a3fb019c8fe52558ca2) (q (ReplayFast.packedGroup 6 0x13e29bbc41f0bbe076487c5375883e071412853738bbe071c12953718bbe071c87c536f883e0754128536d898e4d9c27c536ba6b642fc2f45369a6b642fc2f5476b8ed621129b3c641202611949b2c0e904894d8e2e185bd0afd4d86126935f8f0e17a29abc32526ad4d76448906f0e62093434c80f70a3948762ee921d0a39092e37181a904954d6e0698236a6b34134722848720ad4d5e145830ea6ab046423d8516a6a71b6c395911d26994d46834866ea69f0c8c0af534d8a5e16342a552e7815e0cc4973534b832e0dfa9a4c5b10b6a4ba299fc319267d4d1e057833102c1134e321827a862716b42698548861f0c4c1fd830ea62f104c98b5345823e1aa41958310a68701f423e53418bca440299fc2bd05c14cf614583b4a6771b8c1d853158b4e4c5299cc28b24820c3299bc7e90b5d4cd644b872ea667419c397533181ce08fa997c73b26054cb63d682f8a6570af418d917ea6530f949915327831e4c9629a8176a5031cdc9405323865e44ba855c41921554c7e20c931ea64311ec78a52ff87d24bfa98fc32108694c463769310a63b103c1ed8438a63747bc44083b0a5c74b8c4445319899e032298bc19704794abe0bc92aea5eb106497a5287a50e1b6c3c2888f25e54c562e8910a8d971b2c29c5313874601fc869531183721ccc8368248a1af03dc86b530f8fa21e9416f530d88324c2e1ee8438a6130f9c93f5307881e0f42982c737253542c68588362a607169c2fd53018ba23b7297fc41108714bf6197843ca5f7039c85e52f988320ca421d52f782f2152a97ac32721514bce348872aa5e3174496d52ef898e13e2164c3ed05920d8a976c33725d71b6c95e50cf84f6190c38c4157815e0fac10f8157044205bc03c8111219d4ba6354811f0a314b9e1f582b8a5cb0f7c11052e3903a152a968c4cf25a14b8614a916ea5bf1d2441752dd8da21c9a96dc7351db94b662d391829d13105c744519987d24662952c73725494b5e36d8726a5ab209c2b152d3879e10d2968c11301914b3e0578220a59b0cfc1be52cb8b7a13fa964d0950e4d4b1e31e8464a58b1f5c4464821a13e1c9a3e1c7c310414b0e37181a907694b0614883aea57f4254394527da4fa138a8a5d14b0e5d4af694a8726a577224439852b98d520c3295bc78510414ad63438728a567065c1be52b188f2189a957c6d106f94ab639b83e908794aae0bc837ea55301ec01652a38ba24a8a2f2c88d103e1792953c7390bf94a961ee843ca5471cec76e52a18bb6422a94fd17d05bd4a763d882faa537105c1e98438a507108494152998e5e41b41265297830a419294ad0b106c94a4e3eb889aa52320742a3528f85a21ed2946c6ed0e5d4a2e19b87d0a5130d54171528781b64a160c68232a507046c8cb528187ca49fe196843c904f209c44d527d8fba223293dc417078e41aa93cc1a90dc60eca93bc28b061549d62e890ba9e5b174412143d1882e0f4421c4e278ed21e32701cf2d1c4e01bc0368e029c4f3cb4713806b1c0d3cb602f806100c63cb2939c06109221974048912508dd49c6103916c8f2b401c1ad8ffe808307dc0208795012541e603c9078a4df0514049526982de43a2931c65d050d3ae603d8eb8a4b318c401a87570eaa437c843825d24aa492e15e87b6800f024400380928f6f1944030925524160cdc17e87b10f6d49263288ebea48b013c0b05243806e21e23ddc7d10f760d92917c75b10b648963288670a443129433950238c8a408a3fac6390fe948262ef9076a407057c07851ff809a1124016846701c206928fcc7cf078947c6412855ea3b7014423051b5895a11928d4c0312325469e322805708cd464e878808ea2e31f8421551658c9e124c01a91298c6215aa341c683058d443e01b8090a1e31d6c92550eb8c6247e2844c03100ba4822812c56f095a2202811c05708c94086018864b028215ae8b4808e8acf15ac2b385cca0370bdc92a501990ee03aa80bc1eb012140563259164a027015484450118a0e47c2806c6572351401e1ad9006a01718e422a5009911e1caa803c63704b9401632a80310282449a801c4c90d09400619f83b29fff43c41e24ffd8cae018409d82f7011e44cc1434ffb891619ba7fcc20f22213fde268846d236a11527fad0b508a93fce038814f041e02da020c04106b209727f8c06b071a482a7f7c06f0ca218bc24291649fdb20744024feb84ba438c3394f2580861214792825c9fd33bdc42a4f59867e10741d94f2b8b6215fa794c1c102ed3c9e1f187189e4b437c42a917a8ceb123c33a4f2394b228040d88a229e43194478fd1090c62439278ec5dd23ad3c6e3188f0ba2123bee86f88550cd93be62ee857a9def437c12e4ef5871a4922779c1971de3104c769c5d304813b0602186310cde2154860845509a2467275fc6310ce13af632892528feb010c3fa825c8fdb19443f64eb387463acc864450380c2480a27ec4fd0b6a140a75dd0d1098e16c428947f98c9e122c23687f92226204c42990089d730c2475bc66321a93ad601681cf025d3ace145812d03c13ac692191f49d23107c1d94e8d80da47fa744c3d1086900f601e8e949d0f1a044264e85882e10da741c5e91d031f5441d4e7f82de43ca73ec03902ca07bc8e7890b121e4962161c2c30c4d39ee2dd85c30a3139e62ac86ee9ceb20442934e598b82) (ReplayFast.packedGroup 6 0x20c15b807d0102016c0088d1317f22f940838c43094a30f2083c47f010a339c08392c71779041e6068ca91a72305c6e880310172128c0838ddd0eaa084c0458c7897cb01f4040808300b62f946068ca9188634e460b93a497cb01f42e585c10a32007c673867d0c7e0084330862700fa0204041805b1a4230ac60f8be50ca200c404787550eb6421c42d91a30cde314431686c7189934860418d210eaa421c8fe8cbc9a4342245f64bf980b201f40418081003e339c6908c2f1aba2fe46498d550ca200c42528ffd2112358c3ab87550eb619f433090c1210e216c8fa91a31a9a35ac41992051acd4f1e4148728a78b34c41768c3ca2cb01548b253c3839a086a9d7c14f02a601629d6c0711cb14e9601890890172041c3aa446d890e11b29d1c22d045e099c041802ca743172c11485b9045e03c4075805109f14df60f8809297cf0184047475f8cae4eda39ec22d045e2f9a083c25f0ebe421c1438283020e18140da873ca25312943289128a6a72ef49d08d94a4e741c421552498fc2109a8eac4a50c6240828b3c7a90fc932962c981b1194945961168229033d40168f991ae9d6312348024dcd8c5a459a6cdc1f30aae49ca689c05919822fb409a813f184a01c45dc4cc79a26331c242849b1b71344e6c78d9f091e366a663cdbd09063772658c4850c9e494a63ac02d0896145260dc44b0a252f2e0e68bca980b06249a94059998201646028bec982f310c1768d389827295c06d8a12980b0b5465c4bff914249225f5c6210d2d016666c822f045a43a42e585b909f6099402c8049005a2fac6608bed045e08b41328049005a43a4666814309ba120446580b313b92fae2258cd297cf0994024802c97bf101c1fe822f045604bc287830c979f047c0ad4bcb8df20eca5e3cc7503fa3192109c22d0452014c1b582130339016602c8ce28cab19548934bab80a64df202cc059045a08bc5d590e9177b2ef424f84a51b292ef65e9849717952eae02c8cc11756129460282d51ea12eae5de8baa80b333045dc8059275a2f7c5e3803117ce2fac9cc85cb0b8216e42e38bce97e3363c5e08d0a97d700c45ef85cb045a16e411790e909f612e45f593991b1d2fae0188beb1b66193c9d14beb84ca00c41168229045e47d426e8eb10fe6277457a864f0eba00b4139800700a62dbc0c28c6c97cf2ee49d68cc100b22f1c01885cb045a08a42dc822f08962f9c6e682d51a260994874802d1b3613ec25f805323ea137463a87f315ea061c9d74be7a75a330402c8bb9178e0b5465c93ad19822ee402c8bc717ce2f7c16a844b045a08bc13290e9005a014c5f88da518d22fac87b4bf58c3a1a5a5f5c03110aa216c860875b000e022c0f493bb17d52fc6225803117ea215442d90c10eb62fc48fa8007011607a49dd8ca097eb47ec1d28dd697cf2f7c8788be697e308b4117826521d200b40298c7123ea31a25f5c22d045e322c65090e923ea326a5f3c031000e422404781e900be4eec2878c1e978f2f7c6048bc717ce2fc401a90f12786023c0f4805f17d52f9e5e3844b045a08bc132863f21d200b45ff802f00a62f9c5fa93c3011607a45f5d3bb17d52fd63ad885b0a8a47ec9298c1718261934328867d18362fd43639134978f08b41178c01178e193c03190e917fe00dc9d04bdf828a04fc6024bcf85aa496a5e3cbf118022f0603191649763023c0318cd280b33304116822f00b22ec45d58bcb21d22ef25d8ccc117622ffc339813f0062216c3ad82d5000e023c68581fd00c235bc14e8d28976333041168229045e43a45d88bf10c6200d4339885510b6437c3ad825d27860d2c0f481f303f22fac5f38055230d2ec616a813f045e08b487490f1006208b41158007011e07a40fe81f300c2341c64593a519fd016602c8cc086df018c2374059a1e22ec45e0803708a2150429f8cc706de04fc003808f03d2016403082291a86475462f405986de04fc0478063000e07cc0f4822d045e099c14e8bc718da01649e34bc7845208ac5e3436f84522f9c60b836f034207a4104809100be2faa5e3d31303420dbc6584bb197822eac5d88bc6977b0b545de4bb1845a08a42a08bb10a7e0b545ef8bbd06de014c0d24bc18c5e08b41148bc10ce2150442d875b278a2eac5d882d50a7e2ef45ef805306ee06925e0c6510c9e08b411785410ce6216c3ad93c517562f3c5e08bb105aa099c5de8053278f112c01653c5806e07f49e1c093000e051460253c18cfa44d29dfc26504ce0ac29dec449089612ea9ddc22d045615bc0ef4d038c5e18c46a680571a054ee63268670a76f125c75853b580c64ece0fe80908c3308b41178618a763185434b53af8eba001a9d6ccc1275a339a045c05f03d6022a9d6c2d917d94eae270849f08a91fbe22a87ef011d4ea61d1918ea74f08b411581e903ee07ac6838c8b274b0e8c0ee53a380c64e8604791f324a54e7e225851c9893312417882ed1a7d31262e585c10b72171c61582ef18914e7605984b8a26744cc047539b81660aca9ccc64f224d4e5e06d8236a72b0a2c1ea82b6a7270fac10e805305714e4634986950c4d4e3e2ca8a30a71b428c394538b8bbe1be40ec857ea4db11c4096926ca7130e6c21593878f921f8a9c2c26904ce0c2a9c1c459097d4e060e881d700594dfe11187d4a6fb0ddc269537b85820c429bcc449089a)))) (q (q (ReplayFast.packedGroup 6 0x31462ed873b0bf131362f08c49823a41da17fc5e905fe1cba621c589212d30f620e9276987343ec2f54c35838a107c1d74c2f861a0c4405f92a898572bb406a8b8e9803300428c4c2580aa4b1a60fc5d30485305e06a82369803457403e851297f30c6415e842707de0e1c17c4be5809e09ea5efc63b278121e601b862f10f2193c317917b10a6444c2c6836e978f0a6487c4bb1806a18c443c4a5980c249524d8d0df0fe920d602a84668fe701cc0b7820703c51d5e1af825c8e7b01bc80a46c78c6245ea30ccefb04b91706153837c8807488c14343b9871a0a2202cc07903cd01060208bb90806016403893ae80b3339c1dc84030b82026423f805923a633646668497092a37722e0c4030fe6172c11685c1045e02640598c75198230941fe8267270a25f41768cbc88071fcc201830900b1100e05083b9080e17041fe85c708060164689807700ea01c4039830b0afa186439e8d5d1aa2324c6ac86c70aae296239ec3b90806016468983fd00ea101c038830b0c3201dc2e085c700e615f41158c170d8e1cf404e8f228e7b323c1768c1e8d8f1d5c24584a11b71186603b85c10b8e01cc2be822b146228d450d809d194a27e2201c7f306110ee6363883500ee12c422587f3274608bc116802d0e7a016467391d30c3211f42b7922d08060ff41dc8ce30fe62ec46668cd9045602bc24b8959136223f45dec1af190d2ec605b82150561212e02782b8906b01045dc93ad106a172c2e086a90a2520d611585cb0b8208bc28a93af025d1fce008804500b11dbe037884a8eaf4f146aa46c780822ee2184c229045e03aa109c22f04560c2403d812e820f008489e40ed81da27ec0c38a0c81db06340c489f481171e4c3b781ba808302146738107008211fc8e98bbd0082041c673847f23a6367c24c8dd08083338c0838ce7045208bc0458041005e00dc62180f28083022c020810701da084c5d8844b0d8d084e0838041011603b422582130d8f4e8c0288d948427041c020808b01da1fcc116822f042643a47a88dd71aaa34c43188756842734a436380611a9a30d409c808f1a9a312410947f399ce310c114822f002203ca076c08b008203b43f9805b00fa355441a8d308fe703b404580410fe62ec669880611aaa143c41acc3d027244cc41a47f381da18bc228808b008235543638c490fe6017410987f78272023a109c7550eb6421c42d925504251fce6158dd70eaf018443446c7810a2f7c6eb81310c9634c4030935281db022c020810701da1d5c0988ce704521b1c42a90c1176203c23abc50f1aaa04e461e40ed8082112c9d18107009a013c31787f301160214673822901da1d5c8608bb10d8e143c90140ed88964e8c026804f0c5e1fcc04780ed0a1e1b1e8fd8dd681db017461e408b8082041c07687f700a201340278be517f21b1c287808b0c5e19cc3f9c0110456215442d90df0eb6023c049805f03d21fcc62a93a927762f1a3f9cc01274d022e1158d0b18d218c46d2864b0cde215442d90df0eb64424049808b1ade07a49d48c9a8d8f01445fc804f009a112c67387f31a1631a461a863100ba023c3ab875b21be216c12e866f06be19343258da91b5a1b1c6d247f380a22fe404282290fe6443426892028fe708ac3f990c10eba2154047809324a6017402f81e90c9a307c62883ad231d30060c4825c8d8f19f4363863b22692fe667382290262051409d8d4d185e143c6b1864b24a621548608c7901e12f963fb801100822f94098814502762f7c6174be5820e1fdc026801101da01045f2808f0126018402f81e918be323c9dd81f91a692f9608387f7009e0134028801701da01043ad885b17ca2fe4030912897f31d6c42d844b19ce34a41098c5f0cfa19842a292531a86193431d8d470d8e189a5f2cd0b1d7a33fa3fbc0ed0082112c0838ce7045a08bc9d187f709a213d45f28bf91872023c3ab87552182421c63c910d1a1634a41328835005a01f46004c39845a08bc02d8061005a099467f4bf98082112c9d1808504da0aca5f2c229045e2fe23fbc7f7020d03b6020844b020e02146738229045e00bc01b803500664e8c5f28d0b18d218fc13d836b056d01060838ce7189a03b4020802f006e1fdc27a8ccc8fef08a411780f2808308a411780410fee2fe609880ea8fef1fdc9cc8db2976313446068c428fef01040a287f70eae2ec23fbc229045e43043fb8ccd221a134407947f799ce18f427a84668083339c0088051009e010426880e50fee43046068d8f1886342c5f8c14517811fde5f887f7240e334a5f8c22f0456018c030805d1a5a30e4184812e8083013c0268051045203c40988bf10c5e4e646368d0f008215142a08d731b8a1c3c6dc40ed99ce08a41178d5100c603b45fc808f0eae1d6c860885b18f203cc681917a98f3134427a8d55221a35325fcc229045e2fe2076c06319ce08a4117813118f200bc01b80ed09ea353263cc131045208bc0758131045203c40288d4d1a06193c7fb4c4d8b9617042894c4389ea3652600c229045e2f9461a4bf9805e00dc6a68be589ea03ca083c10700622fb2083cd1300b2016c0838bf900f630046218be5238e34e2600cdbd180236cc01884a52325310e32784931a26449a606c62f08a92fe60838e5897cb12346e8410780b2021404181070565084e69c8d3f23f634a2083c08500b2) (q (ReplayFast.packedGroup 6 0x500ea01872ca883168c0e3821aa87f1774440543b8d321ad2a15c1bd22e5505e36f827506fd4fce36e8718a7434e842be53d9998a1ed2848c27306f140be139837e9dff09b41bd425787c6095a652c0f723ad0b9603880790431095ea0b813127e608a4209819704ae0cfc20e837904e64c5c779909101de16dc160840c84af4fcc0cb8413282e04c412b832528760c7c8d8842d0fbe1f8444887a720e60b945988b8b19361cbc9468eff0dc62e842d190310e321504652902e85cb065c20985d3048a48cc06586870e4a50ac172521fa4aa227212bd4170d524fcc0cb8131064a02d490f93d905720adc1328273051a0a3c2d48257267e087425f84bd08e2079c1a08d6f0dba4e44233543d88e2145aa1dc257287302a4a1bc273057150d636e8d6e84af104c2108ef3262e42448ac825689d7148422984ea990f0fe42008c86a85709b4368934aa7e7505c9f9833f285650ce18f842ca86341b4831542b883a1f7c3f0906f11221df49f3940b24f31cbc93c9062a7e70c7c9f954278bc21aa4a1353f3885a1f8483992dd085a1f843be87df11224fcc946942b0e5e1b8ca17c5a30e3150b6136837ea8574d6c57f54298fc210b2a13c12d23ad509613593caa1af1cc486b824ca847071c649541da15e08da965c5b12595505ea0b831f085a1f843be941d063e10b43f09073067e508c96e8d6ea8470c7c21687df20de4c4c3f0877d28160c7c21687df11220cfc20f81c507665086371872ea83f114c3ee84eaa82f0c7c21687e10efa505ca0ed1b126b62d6c7798ad6a82f0c7c21687e120e61f7c4488131282e104c0cb93ff283e03dc0808b1f251a46c45998b310bba5072a0fc31f085a1f7c3d6889120de04c412691b1057a2cc417e85d3098e1a641228c01163e17749468b32a7ff104c7799317212216c439386d11ade4d2c1fc93fea82f0c7c21687e10efa1f7c83794172626502aa0ed1d728371a6495d5417863e10b43f0877d27e61f7c448928d2746505c0bc8191033241944a3894315fa2bfc2ef92bb0d3250668b991d6a82f10b43f0907325ba1f7c448928d0f4e1df41bf826d26b62bfc15e81c70b464aec16f821d0d321a1c15486b8a82b1a6435c54139106223ca08cc9b24a9503e129923d838648f2a06d3e920c9502e9ad8ac8a8134d6c56b5173825245caa03d07120c5501619a87d0a8070fb417a839ca8031b7c31353ffa0ee013c8ac53fd9de62e5a900c12b24014fee9fb9064a7f30be41f683a0a7b7049c9ed536583364d929fbd0af0e4d4fd63d48780a7e74d6c57553f1a2ba00448ac512ba25602b29f7c45709f94fb66878788a65b10b415e932d0fbd4fae0c9819b00594fa6850842ca7cf071464953e5a0e210b292fc32524bd4f8e838824ca7c302d40d4821c9bbb4e0487c44078b423772161c40107ea101c16153df957206e454053dd88020fd41bd53db824200b29ecc275016a0ae29ebc2750c8d4e7e226939ea7ab43e484e81e2a7a72a945c681b1163d4f461a186cea79f16a438c53cd899a1a129e5c34100594f269ad93c5a15e1ca29ddc64b276d4ed63f093b38efa4d6a9d7c19300594e862e185128993132426582c68b7316e42e593a109fd4eb602884bea74f09049d3824285874294161840ca753013c8ba53a7809a03ba9d2c413048609040269158a74741cc8805385863e46c29b3c1411cc14d4e1a1840ca67f112422584b4a627040412652b38372092260dc44d18354abe9399102a55341c4213527780a2119a938c02303c5499e06282c6a4c7032c913525f851602d415b4ff78d223fda92ac7e90855487e19286b8a40710ac34392bea3ff41cc39451bf906220b28d8d101111e1fa42165193883e10328c0c7a9267d45de0d4821aa27b06e483151338b8613e2894c3251eed409613a82b8a043032c121501b8dc61c6280cc33f202b0a2c1d842978c4e1bdc14b83b0a01709d43134ffd8b521c727fdc6d323911bde37986f70c4d3fde06b82e09e4b1a8435286269e470cfc7484efb8826090272cc5dd0a31377623885808d471a8c35386269baf013413d4dd1894a40826e2c64123fd36f602b901890f3121443c473d89161cf26dcc651235d36ce03093b29b5b12449da4da9891640526d2c6391e49367e3278ffa8fdb125c3f64d95890a487a6c7c013230121de02a8876994b19046524c8f898e323a6b9c62d27711d5e31b875688db018c2364d6f88264aca003c031000d140e25385029ad7018480d4d6780a246c23d9c067237d089e13187b282db089c0b6476d84c61db23a3c2630e8d0cf6131833c898b111426247d3888a1f4a3b9c1ed0ee5358e2ec91d69abb176463a4d598b9e489a6aac04320150c2602783089aa301bc9314d4d81024eea6a3c2092625350e03992709a7f02048124d398836465a138c22904e1324e2f08c9297cb18fc5f248358c8220d2440c083110134d602b91769a6341bc4488d289a5b106c9b84d298e5e418c37181a90afd3486441888f20de22443f48d13849a1cc4178842c9a1f1df48399065255e1c9a685c18720c9340e145916e99831bcc37b939099530c7c2134ca588be174c9b34c9ba0de224483183910e5d324e210812d04b1323e92f84fa990f0d046174c0b907217a2604cc0b1812173263cc1d924cd31d62e785f28d6f1adc8314c6d8362418a634c11d02b1) (ReplayFast.packedGroup 6 0x26fc4dd940917153e564ec89d528111e9677f906929660c6c15e917f0502104c09883f907fe17847ca94ab25824ffc96e837d06f6507c0c9826504da45cc12993fd0f4a528c78a8b8a8f4b1e943ef82dd085a032c60f8b96a583223ca4b87e9085a2e027cac281204241a418d82bd22fe0ffc77f85df295652cc1fd83f908263e541be837b283e064c132826d22e64b02a55c2292132174c4f752c18bbe0af412992c103ae10b43ef87e125761e9c34c82dd273e032c9fa4f959dfe177c810906929660c6c15e917f050204c436886ff0e163e54a558129049e16042bf90c908e216cc77d819b175652e605b82b4a9572fe496054a391224aec946869923ae2e82a4bc883111e22443f4928d085a2e62960cb9713b22754a559408a0d33bfc8108281082626244c69497067e1cdc9ec8b5120d246c4216837d16b61f840cd81930ba641cc3948687258200b40709226a92f0a048108eff0e6e4f645a891b116b626244c69069169210b43ef8891251a2d74a04d47b0bbe131ca0486ad294550262ef85d30826489c07480e1270250240c9917304a53bfe140841329664f64a5c8257292e52f415e833f085a1f8483987a70fbe41bc8d8931308262cc42e9872704861b440658efea97b10b43ef889120de2c3454791b118da09343988b5b16ba52ee07b86991e39525e21687df112241bc09891b12976525c5988b1f0ba64a3495d824316661a6426385dd180152ee5868a8f22062d22a5cd4b327b20a042098b51164e0af4112931322fe1e245cb90730ba61c9c39486d10d0e498ca025279a0de224493c54b38e6e4082a58c3790c860df2a4ec6d10e3950663718584a677107c1d85021a5fa408499d93d9283210b43ef87e1112241cc38a86e30e5a510e34c92df0e51506697e89d513b20a04a0f8131283250b62f09442a83f104c0cd837f009e08f2a0cc5e113aa27642098d6f06f60df4029819322e641dc129841f0e2a1c742b8908f27fa006c8768f15274d50262f0837f06fa505c139834306823c94a0c53fd8102078a9fad31900594cee99d828125fa4f6481086d1057a529c80e841313b227545cb85d304e209040c994aea677408497e93d90502104c1148b511312263412b8a8f23622d6c2e98f9d1b1e09c412083c103262d24016833f2583107c9605193867e464a834c6d120d1408697e93d905024fd415e933b27fa104c593842d236233ec3f08b31280a174c81054058f4e52cc3da53fda5fa4fd414093d90202104c989906f27fa1f7c06580d70486174c2168b96a7fb0af49ec87890f1a1e9c3d882fd0d321ad434382e087df0fbc98953f5a5fa4f645a8842d0fbe2244834872f0da21b8c38a53d9863e0c6c5a8533ba5fa1b44834831b26764074593533ba5fa1b44834831b057a040498987890f1a41cc3d882fd0d321cac96fc6870d6941a65a8831f203b4b242164f958502095c5a8831b057a529c9fe43ef8f1e0fba713c7a911161caa4a0c2b1057201d486a44c9899210323eece27028d139e3ee84e686774fd41704281a6460a04579825715ae0af418d94b1085a1f7c83788910f5a4c4c56485e1203a0cec19f841f20ee03dc397933b05f10cee579842d0fc21f7c56b82bd128a2504575941f25763ddc9ec869d0d361acc19d8f951f261a3c834866ca03b508438a4635833240ba140c2810f060c7c9f494088503088ca58834b26462d44069831b057a4d6ca169405293a0fc431a80f702024074593427f850209fc96f54b780f20772a16c77b0f4a08cca1682dca93b0dec1be826d02f25272a01c8910f8a500c3e854b5857a0b72a59c3351dff3bfc16e549da93a08caa16c179285952c6a58932315e60c7c5798bf9885a1f8483992dc8c6b0af418d877b0f021df43a887ad0fa21da43d487e105fa0be4131814705c20b7434e869b00c218d401a825d0f26421c905833b17f2275c42354b18da24fdaa55c5e12956112c78a54afa2e652aaa56c41b20ed52ae2f091d729531b7c36e8f24a94f4bcc8be8ff6a94b17848eb506b883641aaa51d39108f2144aa50c5e121154cee13e933aa93f1d4444d53f7a7ee4d6aa4ed3f505b940263c29008a937034c3b354998ef6525e8379312a92b088410b85a303cd524e1f0837ea9234284215548f8386495aa46d0712625522e0e492e0a913041c86a5487803200ac0cf5485883610e2a41d4530e29520619f83b1049651c2700c1b11c0151fe8b99256a8fb11cc28b547b8a661bc4a3cc6dd27a150c6a188730a8ef3dd41c78f9ca8eb08741bb8718a8e7121471e5471867e0ebaa37d0f900f241daa36c88311224a32a35c1770b7643e27b0cf611d320bdc7c1546988e2519e2ee8512a8cb011405b53a18bba4e82a31c013025d518629c85cc8ecf08dc3b38146a8bf1cbc1cc8f62a8bb4a340dc9430a8b70d9c206542f8da250baa2cc1a9037208742d18b98a8af05e410e542b8bc243e4a159076a8ab168c10f54538dc61cca836d06d04991dde40d8776a8a30ae4158807522ad3ade03a8eb6a0db41b439852c183aa4b02a27c5430e4d425e2288548835b1664102417d8b1a425a0b6c1ad02fa05b20ecc6f903b20ecaa26c4df0e514d4637386eb26a1512e2e99226a89347a42be5447878210aaa22c04706f1507e53983c115d51eae3d58521283d510e1fc834122e641da652c6991949))) (q (ReplayFast.packedGroup 6 0x40c2ab2c59b011214942555271803649c2ab1ca8713fe4cac5545561a9c2470c89e555f823a4dca0d2c01d00220692aaec11d26e94fa69f49396a69f02bc9a7555b883e3132624c5e108363122aacc1c9052a0ed2aabc293056d4f7e28486c9020d4f4e9ef93d2820f547c0838626a8c701c4a3180b6aaab0f5c14592411879532e31f827a80b3553c02c54b7aa9e52da9efd4cb27bd554e1f09416aaa3065411e420d841a43e2aa7c023003a04ba083c107004e04baaa6c50f0969552e32086e0aa930f7c13980a9055d551e0d48248aa8b04ac187554387d6087aaa0c223044a2b22a9fc63b0dc1340e2e981951a051a0e0df8682a1034204946553d877a54ee84f92d6a29b06e48a65539839601c410f4ddd8bbe3772a9bc41d21ad54d637c81de9a0703a411f472d868a340a32dc6570cb61cb2a99cb3f077a2d2294ad2950e5554c629985ccaa5f1bc4299857aaa5b1b44389548fa2e6523c01651178cca445aa95c189269954a615e87b48e7f104439f55278c1a18fc4a04d0387ae340a3dec7890f7a0d92a92c41d0516340c12583b08e4b41cc39287a70f6a0d5416f55238822106c1f38438a70f0f0c9079296873b0cdc2159387073954861f582b6aa17542ca70551f804a007c097551d877e0e7a366c2f702910d26366853506910d8e19b8362a46b16c491a45378a6e1b3aa8dc7052a354e2619b9388aa371c2c3675519aa1e1cc29c4c3bd2711545e36d818925794b4e20b92d2aa2b30049135513a9c242bc96b55118786524494b550f912a227492ad4e924a954362d48880aa17063485c550983664532a83c34507650d5e441877b20ca0d5c3934d5188863542a82c0b50439540e16987d0aa03011410e54ff831a3942a77c2b129de0ada8a7c2d1229d53f620b83cf086d493e1f983b286a70d4c16e4d5180de493c6a854f9a9f230f2a7dc3250bfb1cdc2fe54f98802340aa7bc6a926ad53d619794f3879e44ba810d0210efd53c60e2933ca2230c7c8884683868a340a182c3050d0553be02484d2a9db09f417d43ed87da0d3416e52fd8e6e0f9c97e514d8dda453494650d7a0de224493c840121ad53ae34384fca9d31df483994e7a0ca53961ae8726a9c70d7c39354e1831a4192975c18d25d50d863bf87bf06c142e685c8364a013402411b54df809e01341bc54dd9f76386c09d8ea2a9b704ec708540b830e37fa2e0c5c107014c7e1be805306f50a0600d801101dd095e14090cb04ad44a62d484be9a874564110870b2809095e12b83cd22520a0412b841d067e0a2c68183250762502c593831f263e3e2437c84130dfe0adc6a1837ca8170a049dac41d0516520298fd31f164e4fa4a05531fa4f21dec3ef935b085a2bca894c25705020c8493d425787c2095a888d3b5085930be8c7911084af0a0412b8c2f263e2c7c5938a81063e0f04894531f985e0a04192931f17020c7c21687e129b341cca6bc7290d0e48ca98fc257185e0a04192931f22061e243c7889b0e621a64a66d0730e52516634386b8a63f2ab4a668f77085a42a664d87dea0e341c48814c2f8502103c98f4257a152535c12b8b27050204c4a2c832506860fe40cb8257282e27544ec9317050230bc3518635190d51660cb94171de62e5c3488b2713aa276498b84131ade0de484886d10dba03bc395801b0046220ca4a906f05521a8ca2c54d7a152104c8558280a1530a0409890a904ae27644ea8b81164e2bcc9ad877b20de093483180f7035206e45cc85a30bba087c10d81990322027401682c129ad42a6a6c8281064242a2a6cc28102620fec20c825713b227545c08b2715e64d6c3bd906f049a418c07b81a903722e642d185dd043e086c0cc8191013a00b4a6bd31901e2535635491d6a4bb0b04070925ca9a703bc12252ab8da24aaaa68c47128931774a2454cf8c761a5aa66c31f1559532e0d981af166539de34c80f7061d09e60cd827906fd30be1a0834308020cd413583690da208944ec86df0d460c4407b824d0f1241cc3da92f30e562e5c16882d3059a4d946178e76a993487c39854599702093483180f728b20a7c18754c785824c62a62c26904ce0c32a04d201281145f68be82e2a9870a3c18754c18b5212f2a5fc6ed0e6552f6a4f8730a9670cfc36f86dd052d44c63909130a95f50148ba42bb91220aeca55c6990e610aee112906f112209341cb80f70fa20aec18854a383aa073c0165409861e4dec14a802c872f1cbc1cb9062a6a71c7c9a95405809a013c1bf53ff8b6a133c9d3428187c20a02341c0c50d054d962e9841326c94ebe29a85cca123104c0cd9090a5830e440ff52b1a0de1eb4834c24905f206a413e83aea043021c1004f95882608a42e98ef304e2363c9d78efa9dff0994135837a93df020478a47a58a32145c26692b08503408477f906929660c6c15e917f05021e9420f833f0826178487c946f20ee073c09194a3283e0dec4f582650ba645cc9bc86ad1835076620f81d88f4b408477f906929660c6c15e917f0502104c09887a50bc243e4a37907701ee048c4f792c127fe078c00a816f048208f42e9915893df0af420981d12946507c7ca842d265a1f7c3f0889113d6174c12180cb280a3314a04838f0e5d27ae4f589ef00593e567ca8b96a9471b4480e8413172e27644ea8271295d525e376928d0b1a14bc0d992d4a813) (q (ReplayFast.packedGroup 6 0x45748ba83070826516c77d53f3889619a4440947b0c4d4f9639184c70bc2144c1f082af056e0ae433482732b8d1c8e14783e11d221cdc07b8723062e1acc19295cf27e213849ea85072ba256fc9f2824ca7ab4f549f955cf87c217840918129183657541f08e912b9e1382aeac0f122b2104c9ff909120ea144c19f90c8ab9f0f8474895cf0b0e141cae8842d0fbe224439786e30e321b44aba55d1aac6166c52755cfab9e56ecaea870b2ba157567d18e1b1f96126426d8a568e470a3c1f08e9101ee0abc15b82b90d7209cc13a86872762456434b93672baa1c8c7de8f8f1c323e8424f8a01144607f49b0472381ee4fcc2c395bf049a4a643c486e320e61c643688722a7e74fcc28f9361144557562f095c720bd574e0318d94a80b50148ac55d1a83e56e2acad153048955d6aca9574ab9f149429190fd171d573615b95cb8d7242ce9d890d489c33f0470c8e691f423ef47df803109c2127c325925321663032708c5e9107220ec837877d1c213ca629a8f28ab830c6421655bbab6656ec2f4883b0efa4e5c34255bbab76147c9f48a4eab7743f452855b3942a147c5095599863e0c6c56755918a4a148cab59591171d50069cb8785111e44029f9d36114494f56292852326c22ca2972d02306fd3de633493909c230934ad94c1381e24d9c7308f791efa384424c8c12a297178460d959aa1df408cadb4e91a1c2117c3a1864106fd2ee6ad386b88d0b561c52845078a4614942cb8aae8757564c230428f851e0cbc35983250756454c25c84bd0892161c1f085a90b421c1438586850a0e0d063429175244e469c233837f056a18340cf80f500f643541a08e912a9d141e8a9831701ee104c2838243017e56e409490fd26c20bfc58c86ed16491a16139805506fd141e19f837b05360ed403c90ee8743452c1d043ab851e0c94359832f062e11a422585070a1a01f4239847107c20eac2c385a9095a1c1438592e5219241d415a826504ea4fcc8ba84fd0bc64fcc2ea917501ee4d845dc95bb21fa55b48b985370c4e1c8434283fb27a94fceadc80c502464f3421195c0a5cb1c2c382858707c20c5c19f90ef04ce0a6c9ee837b06fe191c9e683f1082605e431383b32a3606a429690fd0bd220e441d88230efa15848328af0a1df0ec41da841f21dd0eae1f0847108e601f4286844b097e0eac972821f03324fcc8649055056a048c132923ca7e70f8410f908b27e6547c1819155279a1c6436e940087570f8403e850d0a0e112c18b83ab219241d415a826504ea469c864807d0896572c38c86d11f2a45d4acc901d2b85572e2dc90c908961b8c37e861d222e13ccacc9597ab864cce999842c87570f8419f93f304ce0a6c1d587190dba1b7c313868507ea03141fd830306f20ecc02a94a287570cfc37f915507560dec1bf90f908260154aa7819ea7e70f8483a82b504ca09d4acb93cd0c4e1bdc9f9559787f60314acb55c5ab360882ae1c5970b122aaa7bdc0f11cd50a3e07b86b907c21cdc15782b70572571425c84bd0892469c2c387050e16131c27a851326ce16ec2f08f7b27a24e4414793612b8557161f082b904ea09cc15786b90d0e0104283850d08e65714ae4c587278f4f1c2f455c78a1a112c03d812d22e62f1c0e790c8ab8b112c25f90e7234e1a4c9c8911727e5570eab88a20ab83499c31355bf8b2e27daadec59713e9564e209819b00a208f29b3d59326cd56ee1a095ba97eb183c5fa55bb880a0d0ca3052e58b524b92adcc413284a0df41bd826527d556de2e984f8ab6b0cc40af5213a2aa15ea7c1c26524250abe13282ae9ef739847c184ad1ef556ce5049397144956c618c8a309f0303c47c08e611efa38442528141182556be0788f7f1c363eec7358fc92b26129460953bb88c6005c31348b5863e0c6445a4f839f0239847be8f8327763de2a6fd4df01e556b6072802c97d7184c5f54f2986823ca29d8c60d276156aea6d8139027a38627bdcf7d1f0638447588f7a8027004c008812eab2b147c2929594aaeb4074527932d8a462e3a82ac221043e06440f342af84ce0aba6e8c0f302c133ae18c932c99c755d425f84bd2192469c1e482b8997b415482d84931c852ee66738ceb19b2338c65e8bb91ba22fb28ecd1d90a2556a67e4864f1f61569e31e845ea4ef18f493b55a39d363e3c09b8e628267568cad28e6902663862ad2c137027637eaad1cea11c9e05046fe55839d463dac0339582a9b73a64a6d8f7ca6bf4d7c83155a181ae034c562559f80d60ee2acec20721f1566e0cc819122e556667358fc91f763f347b58fcb1c36374631580611ba1565e132829b1d6a51c2acad01d14a155f6ab8957cab27564c734813f1c31564e0a181451bf54d9e7be93671c2156463c18af4ab1f11f430b8538ab1b06440cc9200ab1701e403d9470ab1318f434b5587863228caac2c31b169d560e7dd8fa31ed63e447e48fd1092e21f2ac0c41304524f2e85293cb081955b6ab68b049edf0bc41768f6eaaff207c2f5557d960a0c6c510502d85e20bb4816503d85ee40f2abdc07900e20872abcc0e7183d55de34883c1271955d615991a7097d55ce18e956aa71f0c6418f938eaae30c6418f8a1a8f0f17ac3c3824ca4cf104c114861d24ce4d4aab7c78f049955b6510932b164555ae292852316a555a62d98176aacf170c28e50318632) (ReplayFast.packedGroup 6 0x3ac01280c1279a189c37b94789ef71ae431e84671f063a8e9c88cc128f139f62dd95669c5b020423e4e2b803600440754e298cd2189a70dc58914a537f63bd877d20de20ec126813d0bd5141e93c8882855f0f840f287370a0e1ab435486b111960abc4628e1b1f763f247bf84a52b62293a157c4bf19c6115c7c182ae8a0f0f840f28517246a141c6fe8877118a232c09986b301e2131c72c84f91102384681182b490ef386c7dd8fc9094a21da6fec50703ca145c2259235051e1cdc1f0847f28fa12fc23888772b8637f422c84571c220c5c359922701d6009406093cd0c4e1b7438c86e32b2d384635c88cb0d0e56fcade872911062234a09906f11221d44831824d0e5e08dc832855900ca02e473e4dfda34e03c409995bd23260ae418b93e890ef537470d8ea31f763f24339885710b6204c3ad8527211213447bd450783ca145c1f088770a0e131c72c88811bfa231446582b50d6643ba6fed4dd1c363a8c7dd8fcd1f923dac25282f7056e0c94518450787c2079428b84130e6e21dc7488dfd276219a423c86650d72560c18b850690ef48d420982431df601341148517089651f425f847108ea21dc7088d8f1f060c0a708c467106a183c38c837b067e1bf26fed2350486145c9ff82811827396423e4bc789ea49da462c5951189232ea6d95ab1bfa051475046f3a06e121c81c4507ab861654462850721fd14267168e29090a38aa1b3c60d08f90abe1b382b6851f17840f2828f0d5a14648eb84cd055e1c4428442af83ca0a3c15786ad0bc2146426691d70a2e0f8434b86df0c7e1c641d391ef04a10abe35685e10a3213348eb82af2b1212fc284c70b0d2e18fc28442af8d5a178428c84cd23ae1c4434b863d097d0a3e2f081e50bc60f8415786b123ae14642e188cb0de61c1438593d12196178428c84cf0a2e4e7c1478f83056a41d413a87a5281e16aa379c1e50bc20abc35891d707c2232c74894ad178e432c36885e10a32133c2da8517062e1bcc078957509c12f1e2f085170e3247bc12948cb8bc2146426685c3273e51f45e384bf0e0a1c2c9e888cb04ca402a5e3d1a711961b7436f8627002e119a465c5e10a111bce209828f056a41d41bb94d2855f0f842f081e5057209cc37982af0e1641dc92b83f907e20df410580f4914f1cbcabf889a855f0f8415782b7204a0d9c2f081e50d7248cc1478515089a52a4465871886cf12f49de86b9246652a4350913506ce4322379c3e1204a0adc2f081e50bc6229c38586f3178e16aca3d8c790d7248cc35286a129112f1e45383e1057209cc81282b70bc2079435c8bc7098e3c5425695b6978f1a942f081e508ce12e423a829920ed1de63bc85e8914f0f8481282b9055e229c8118bc7098e56da5e3c3e105720abc81288a708260adc2f081e50d721aa414793ff0a29232e8aa8252914f178411584bf097a4ef435c91a70a0a1a84a5485d3222e1c62379cd6f07f241da2dcc4cf0a29142683b83a787f20fc41bd4305832e0882147d0c918f22202109c023002a03ba0f2c3e1051e1ac435086a50a121aa435681e50426229c2dc8ef31b1e04bc03d82b68427144407b85e327e24d9c18285d51c22161c15b902504263ae49ef810706cf1bcc38c4305a7e20c141148413274a08f42d985b7056e0ae48128eb906ce0ddc08383a72a361c621a0d1a7057107961f0828f0d62143c28486ad024604a40f28341114f229ca0b82b8914f143c35684bd0972115c382870b089252bc91385b327a23e0c7924341a6da4d94adb84bd08921c2cadc41e58252048c39b83e1051e144435886a50d521ab42f188cb0baa03c49b383411d22304c34282af056e0ae41398eb905322f1c9bb908b22d6528c2d588a703ca56ba1a0c50f097a12e4a6087050e160d02465c3e1051e0c143588413274a16dc4658eb9056d4f562aa91aca6db104c2e993652b6e4de4232861306054d2e2df85c90a254d0e13393f29bf70adc03d95cc83cb16440f28a1701b637ea8c9ca030b222972825c78314dd3aee291852515e9350e24f904a919708ac8c948c58b2e2802391c8cb0a3e2312181d3eb04810a3e147830307c61c8c3598d43098e505c75d934b0b461c2c1bf94af033213f4913846522a618349a1534b87c6088410f819922ea13f4913901322a6452e8f787189d77104c2e9936d2695350e147873706061c8c3598ebb07c603dc7488d4301e213849ea85870442087c0bc81a9062e03dc19295912b6641943bd877d20de1f84124842d2ad93aee1f185e10246306c7c1914b2b8a1c2c31a923d042d350e1f181971a864c5a391c303051e1c8c35c86872b923bcc1f18221043e066496391751d7647bc9f2c71906ee0ae2460d0c9056d1c8e18183e3051e03dc35c87231182161c3859405262e4d9c70848c197d60f8c10f8221056e0ae413a83770d2e1c6430f958d22a91c8e5f593b107c61784094914b0442168c385847d06fe417c31f8696860f16544604303851e1c8c26383030d660f849f28325060d505e81195b7275213f2183c5b92a9e004c183807b22ba04bc27e8d8f08ca067ca0b4307856a43bc18353e5898e178409681291836144c7c18f95060e43249bb8880860f41d415a9175204613f2181c28f0e46131c9f283e10d721a1c34a869300820abc15b82b900f60c0c139902327e6454c2898ebb0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x99402c830b10fe4ef48fe82ef189619849cf8627186e18fc85b8c4709b630fa9dec44b0e421c7c1328c2d05e23504330939f0c4e34ac31f90b71a7a136c699487f850a2d0c61680b31a6604f45164059853e4e948438059050a32fa02cc29f197e0a7c15482ab274a30c4177840507fe0ec49ef85c500b212bc8c5850f0fe6378c6d3854118fd016614f82ab05ce10141ff83b127be112c02487210e3e099438c86430c4e112c23c887f015e50ac02c4c31a10e0ffc2028d231a9602b464a93bd076235b41c780952382019c6a98c3127ae4f7e258856f041e21fa9ebcd5b27ae353c9eec6450b054f5e02485410a7e318c6b4837727a3081c8b053bda2261c842e4840b0b7e16dc13293bd1ab644ec6a9844b0cca445c9cf86431a9e14fc6b453bda22648b489d8d52a74b214c3398ce4a73f1c8438f826508921914313539385da143c622538fa35e48146f9536d8c9e194469753439b7e36842438bd89b5718bc3168daaa63701bc201530d80ce0bb420152e38e6e4c3293bc4110479100e3288402a1f717a487d842aa043061c8108d0aa4bf173c76e51f7815e56d28f0c7e10fce47663be9073103e470e11a8726a20b176c20d90f890db44148e0428785e2195c143886d0f4546f607384fca36700c48fb5139806a023a32ec65d2271464e2c485e8a2d71d448324437881e0e9c21b4ddd88363772844c1af26bd40f64148726a06720ec3be9073046e1ca406594eaa05b41948e19062a0534a5c8e18c6ca0170cdca844f7ba7c610ba7bcc5eb107220ec422889120e61fa4397872708561b8c36883bb0e31321e1a186a3190d3ca61de84289d6b4b5c36d92e29827304c28b46f38de6127c24990329d4721cc3774e8787aa497a6d6c0351b59363e1148d8e8d070f54341463587be18d26e8c41129091d5e01f875691c30494a63479980de1e62425c0791d691a4e05493928c3f020498d453792ce164446e45118b2a165c55340c187c203021b4c11d02bd03061b486b11f060adc81282b904e6187c75c85110a1e030408981190d32422425e8537089e1de470886f90af514de19f86a129521bdc79285370059187e805836889c315bc716436981820cc41b443a98bba47621b4c0c102be044c08c811f02c20da42258dd109c2104c07180e72b72509436f91490d7212fc74393b117d63ca434b847d005a1c8429a8177056e57341d4958089c303040af811302c20da46e886b9109603cc349869509ea12fc9a182b686d303040b085170226046408f811d01ee4d2c39b8dd109c212f435c86871d0e010430f84c70a2616ec2ee82b9056e1a1c13383690e32199c8ab8ea31c224f1a1b4c26706d20ddc1b9840d08460ea41498ed11d46238470893608c3f454c5f58f791df64fac308861f0d2d3de642580f29e532fac9f594de9dff112c1338f789c6f38dc24b8e4a9d9f0dec765d01306f13b1e77f8ec71d9e0bbc7654effa05a40f48144dd181823bfc08c81130d723e0c15b82b904e63ca42258669284a00b438587050a6e56e49c88dd09e53178c06084e10d7240940b08bc7097216ac2ee905f0a26131c34b44e187c63ca427086b10d520adc7bd82b8a1df07348f05037a93e4192794c4e10d621a8435680c10b0e40dc07b811d02260f7c15b902505723ae4139833f0e161c142d48d6f08ca058406580f325de16cc36791350bd23ca441c883b07e241bc3be9001046e06a48318918a06f1384805c6b11dfd1386060833109c137eea09910089c3030427084c72a424b9c35c8dfb023e402c7bdc3e30442087c1bb91550e313ca62f4883b0efa0df40bc9361046624626fdc5171cb254346fd4eff82be0302708c5950b122782671c6650df913861f180c11f06548481292e70d721a5c13993b10c3e1334270808310ee37ec08f8113005a079467188809bf7056c72c8bc7097e220243bc5a90b4611f2270c6b9204a1a5c30f8f830a2e417c08f8119022616ec6fd802d284a06440df8176851f524411b41e583223ca2060c5e303ca0a3c81b86b10d66145c91a84e10182131c9778e5908e712b42d540c183ca40dc3588e7b051e178c359851709c21c1438593d10e22112c91a8e110826090c77d941f1dfe064c43b85ab08e612b407780c1279a4f5c3134e1183ca40dc1478737062e161c078813321fa17a44148f7a89c3079481b86b1246a145c359828f0e2216a42d1888109c2384497744e1851e16a481b86b103ca1c448778737246a1acc2c38e91212603c409995bb09c143be1929036a1131a6482a5037a06e1a6414790558b0e1de281cc10126c140de147900b8d72161c7e6c687278d3e0603f916c9ef744045284e1b9102145a43bc44b1cb211ec8d943078b7e172428c42af8bba15f2147c7371ef61ac435486ad055e0f8411081970322066410f81e511960a3c43b83071f9a43b470d85dd039646f270dce1b1f02131c27c902508c93e069c78f809f9b112c8f794a90e310a3e15783e104420a3c7bd86b10d421aa425e93bd097e11c423a8ce320aa115c9f28f830ded3dee0f2851708960abc1f08221032e087c1478f7b23de1c6443b86dd0dbe0ddc7e685dd23ae1e940788133060d3f3644082b49ef7087c28b8081089639ec91a8221032e06440cc947d097e11c482a8f7b0d663f348d3846701e220d430993dd27e93f36263845709fe) (ReplayFast.packedGroup 6 0x35c4929885b176a1d6c6ba83b90cca07cc37e856d1af12ed6328806110a6216c84391130eb6470423781b307711fae02c8bc91af60aac03087210b92102c2df85b704ca112432291171aea472c02c8bc91af60aac42187eb1b05210e32892048fd716fc13284490b6e1c842e4840b0c8a445c6ba8bab18ce00cc6cd87011af10aae24f84931ae235d4332939e850b01640018bc91a4e018464c8d7b23461e84843875b10a60a1423f849f204635c2142cd731b062eac6338033202d00be018862b2755000e001802f050a34ec6558061228607c43d0875b0556368401b80910f9f12646e942ab9a7607c469a834b10850a16001802f050a19cc23f84a5093e408c6cb428590a6216442d90870f9e1d6c8a18c9100be0e440f883c507720d2c69a8d2a80d736ec6ce8de30cc24e7a017c05917b22f0c5da91a3210e214c035865100b221f4336847f0c5e0aaa001c40507fe0ebc02c871f000600bc5ec8bc3176a2f8c32880ad0cca421c9cf86fd10a62f342b6910717ad00be22587210b921c7c20585bf0b6e09940178d490cca445c9cf86fd0c8634ac2b68d450a7e34da017c061005e19243328def196a02b40f887a1210e1d6c42983b91b5e0a143cfc47f20450ee624f910e805f018422587210e3e09949cf86270c52190c017879f07721bf42b687ea87730ee465a47eb80c20ee464e8cb30a7e329a3cfc71f1bde36846f686fd0ada14fc6ef402f8e3e00bc6f78da10dfa12742b68dde805f1c7c253849f1b5e36742b686fc800710141ff83af00b200bc9cf800326861e7c249849f1b211e7e02c8c2117a1000e701879f00062f645e18ef51799000e3cf800318611e7e38f8cab196a327c64e936d0dfa154423791ab1961000e1c681f100061fac0568dbe80071c7c3cf87a107061d6c00180910aa200dc37e8dae986334ec6488d2f1a5607c43179242805f01647018649005e34ec5e18c911a5e3524249865f1a8230c43aa875b2226216c74692051a6e1c046a24c3183e2124c048803318c22eac6a2862d1b5234ca017c64900b2380c017865f1bde2f8c65a8dc9092602b40f887a1210e1d6c4298285812248140198df91756320a017c0591c0619ac017838d176a32ac64f849323960a12610c47f00b22f6424282aba0462f32017c6492416421c429802f00b236fc6e190f717a2129c32c8dba805f1924905908710a61e843ad879f0f9e183402c8285005e0aac5ec848b17a90aae02c81f109260f149a1834b1a6900be02c867317b207c41e28091069600bc13d4285976a32ac657849321ed016614f82ab00b233941428c3118424944332939f186730cc6ce84971b9d494661092511b7612846da5251891e485e2458dce9bd735e42478d74984311fc916902326da30842428c9d1a5635c4056908710a61c04627cdab0cd930869b68c2098630a14672805908fe0aac14f8c3126da408c6278c219aea34bc64f8d91184202b2627c485199d30c614f82ab050a016423f82a90b7e171403b8c310afe493420483ff061a16fc2e2857f080a0ebc66f8cc3199233e46448cbf19da0e3c2ac82ef168d311666f84a119b530c61428ce500b20aac14f8cdb199233e46448cbf092e19340568ccf210e4694429921719e53086843862f24a10a1602c847f05560a7c1ff840500e630848f783b1050a15bc9ef924d060d0a16618805908fe30848f7844b19ca0aac154829f0e421c7c13287190c86189c3248661050a30ce24d8cce850b34dc6ad8d791bce378c6ce838f05de18bc42e828498634f74610c05919ca11fc8118ccf090a33523d9c7b3090a123c6ce47b39b76126c6c846598e0a372a02cc0590f6619646df47b380b24e9414f87451a75196602c93a5210e0aac6bd829f1a760aa46af865919561c7c6108c4505da019c3d98283012a19241c293e51bdd308614f82a9055601646af844b274a421c6bd8d3b0e42172420585bf0b6e09942878deb0cae0bbc1428c21071e445c6f74c218c7e1ae232cc06b0fd60e348068dbf05064e4c6f54059a74a444c84382ab05520a7c1ff8405186201641d793bd0ca247f4627865900d63fc48068c331afe35e4746850f1ae9196638f85bf0b8a32646108ca70cb232d49e88c9f0afa01bc37e900d0cbe32ba9e8c7210b92102c2df85b704ca112c3329117273e190c64e853f19651966653838f0cb24f5a627d1fd0ca2313c64c8c2127a232d41c791c127af0a1464f82ef0a1e32ba9e8d22d2276327a627c6511fe2468c6c3922d227635d202cc29f00b219243288c4f26d9016614f82a905564e9461890870e3e01649de91fd24160e149e893d727e719949f2c5790df94f5e8899087201a482c1c2871f27ae1bf432f913b1b854f5e2a8846f19a94f469d29087201a0aac9e88c331afe143c3a28d74a7a34e94843900d222602546298df70a1e44ec6e453bd853e32fa627c29f08960124390871f04ca4e7c3138d2b0c8609d46a2854527a2318202cc29f05520aac9d28c31210e1c842e4871f081616fc2db826500b24ef42258665245a15e48f79117273e1bf43218385189e34dc695853f1a89313e8fe828505de4f5c6208c370a7e313a9ebd54d19d94ef614f887e80b30a7c02c887f99aa01bc65f4059853e0aac02c8cbf19920e3c67c4059889610141ff829f05560ec415493a51862421c39084090e3e)) (q (ReplayFast.packedGroup 6 0x3702326c7210e3e112c71445ff80a6000c390871f04ca36fc6f4844b0cd219322bcc36d00a6000c14e829b0e421c7c1328649273e17fc2bc8dbf1bd2112c326c63f0c4d15e6001829b053a014c1b68649273e09942ff85790e421c7c326864b0cba0514332863f0c4e112c6e186ad1b9519966be8fdd1be619cc42d875b0a7e4df46f084e719591976029800305361c842e4840b0b7e16dc1328d531ada3584225863f222d17fe2ff85799ae236846a78d910c9a05146d7867310b61d6c9be8c9d0af20e3a2ffc5ff006e136c22a87f12182204c42a86731abe15c60a2852680a701640298bba89cf15c41c7405380a63392261c37717c90e3e38f8667075a1bf2001ccbf00060db602c8bba80d72f542508bd6800733941c780030926018488c4003871e421c4298ce50006130c1b684510cba373c03584a521ed0db61b684e68cbb129c42844c3871e421c42987a10eb633943288003054e1c3c32e866d00c218ac31684c31ad2371c6f984a5236612b48e98c188cbb000c387838f210e214c67284e78ca2313a1c7c06119ca000c153838f094a127c24983e109ce34d46a744e7a3fa40346ec8db50a1e30fa261c62d1bb50e3e001836d19ca0e3c32e84e7098633ca273c06100060a9c672838f1986214c80691fd1b4e30dc28787451b21130e672838f0cba21546d5865104be11047fd8003054e33941c78cc30cba216c3ad803717ce051442a90c100c230348d98a5905d2403434484c309ce19ea32ecdab24490db638f836d0c861b821c7c003054e330c0308ce50ca2000c806838f1bb2051432e836d06d637d463f862d0066197e33791f317cd1976030900d23fa312c32284490ca2482c39085c9081616fc2db82650cca37dc88b8dc321e246cc0498c1517ca37c46dc8853222619740d98caf00f2197a332c061201a47f4625939f0dc6468c3358caf00fa197c60a90f12365197e0308be5017e37c48748db902de216c63f875b0066023a1c7cce50ce6339403091cb273e197c33091fd187637246da91a3028a327c878807900c246cc0478c03006602fc9348c6e8007000c672406f83ee31ea017c1e922c1000e664800300b20adc037802f17862f34328862f071e00040338baf0cda194442a90c100b22f5402c93b7221a2eb42688659809e17060a89158871f01647f78bd10ca21c7c1c78853210e02549058be3070a4fca1c7c62f0ca219b2017c02f00a7124c339849300c6472a017c06f1992000c132802f1a560184029887d055712946cb40539b221c7c6d7838f0af219948f786290dfa11fc1c28288805f000c664802f0cea127c31780530eb6216c9128d450ede1702029c003199200bc33a80530cb20aac6a285c18a8a3182155c49f0c5e1c7c030828907720e140fb85c118de15c467140538c5e00dc24f8003199200bc33a826500a605bc3b7806105560a241dc838503d2068c13a8cd50e42172420585bf0b6e112c9fe91170ade379a3b7c16f00a61c842e4840b0b7e16dc1328d2f1a8a3524225853f23de445c69b85a904ea068a33ac49f0c5e0ffc20286e30c9a0ec43388853210e450c6978d45010214fc2a28d3718c215bc0b7820b03c500be24f862f006e1c8438f86430cea1934338885510a6216c86090870eb611548a184d10dc209cc1bb869718c234f40fb802f0122024c5fb805d0262456461646758c86127c31787210b921c7c20585bf0b6e099433a844b0c4e445c324867110b61d6c32c83770dc119d624f862f006e34bc6e4922510b61d6c15587011b7519666a48c8300c207dc1dc438f8e42172420585bf0b6e36bc6c8844b222d01be1c7806f08d2016425e90228b8307f40fb8c7680df0e3c037849300c61914664871f0b8219646a286e106ee19d46304659a73e19248b192048b8301bc1c7939f00b20adc00186590cbe1c041fb84050b82124c9cf86490c8a015c0b7820b08ce1fac6ec8ddb0ede18b461f80790f311fae249874510a648146fa8eb11b72306427a8df28cb30e3c037849300c64e7c3248cc90cb21fac6e68df88fd7191438f86e106ee320c33ac03303ee467c33946598926478a037c38f00b233245e1806f0cb219d4811847f0e0221f45f14675a73e01645f0862d204601bc23f884f17aa2f8c39e865f17b9196602c867517ad0e3e322844900b20adc66487210b92102c2df85b704ca19645e18bd1222e2f8c1c787eb176a2f5c38c939f0c9201643598d3517562f6c1a58bb3225a07ec8fc88588fd716fc3228265089216dc39085c90816445c5da871a8cb34e7c32c87eb1a5e370403093b109ea36d460184a5028246a23f5c6591992016415b864508921c842e4840b0b7e16dc1329117176a1fac359871a8fd734f47ee8de100c2129c43e46599992000c32c87eb176b12b481145c18b8234d23f5d39f0cc216fc3228265089216dc39085c90816445c040862b0c922ed43f58cbe976b18ac9cf86491a9237dc6f38061094e07f48d7840310b60bdc3ad8c530a06001c0498c831842307232cc62b19924e7c32480031a5e1fac6e4865f1b862ed4429885b210e1d6c6b58c3b00f219646dd84a703fa140c003809318de300c610c131017e36f25dad39f0c9244b23f5c85d22850aae2538db2850b00c40a0808e8007016438f83ff080a0ebc0018bc91a4e35ec64c80610ca20a146c382ab0fd6) (q (ReplayFast.packedGroup 6 0x251a4b7cce31336244c0c488d70b62112c60d90ed17c61a6407b906d12dd338e4cd891302f206246714d2b8ba6039c1224d27878e3a12671cefb1351327e2078c9e99a7174c99849c5815e085a4cdccd3015e266c2d489e5089611244e28cc79f3e38542498fa4938b266c2d489e50a8a331c38589c499b3121c70e4cc7889611247108cc71f69334e46b8ccd933616a44f286110c460d2c37086db089611247d48fb5090a3f52663c4871f5132d67098f8b090e3e32657d09525ad32ae8509064993f0cfc1e3837c9933105c1d74c9188364c2a4e2c44b1f7212147ec49b5a17e17b24a9cfcf1f220d6c7a9444f83521b8c2c041e7983a079c61693291389079e0f3844f183a254a227cc2d230630744f2844f136a31fe41d8c7ba0e64b5a449cc7f0bd1079e0f384b7183a30b449b41e787c6113c01580210032104c0cb889318f61b446b783f9067e09041108ef304364c5c2d881e7233641da63fd33f1c21224e1a59183183a279444988d698f7113c393888d103e30b44dace110bd1113e60e844b21de113c61689b49337307461689e4912702c4182444f983a113c44983bd12a730b44cd444f896e113c3948687183a11342248c2d126e1a44adb89dc9253148c2f5444f9106223c3f4842b12522244225844f19361cbc371857b231216c4849891892532244837844b21de0f8c49481970e5e510437189530b0206a4831489388561f7c4488892897702cc25d4c738b9e442a635c41b241131862d88240989f192c8964c4ba42a152261dd03d0bd12ed621090768bdf17bc25b92db0ba2461449b49f38bb217322f7c44b089227cc5da85ef198e334c2408c3a976b112c66a848519c917be5da844d089e30742f785f10b9930762258664976b27cc2258fb9176a120c61d8fd293e727cc2258449199e3eb47cf8ccd091230747d144b7896e11246258fa0896f12dc6258c4f18a712147de4c4f88963ebc625c4b7186f112c2248c371f3e122c7d24c378902125c7d94bb5889611247d684811f710a1e0338286975f127ca394909a78a419242ec26104c61ed226cc40f25c512de26c8909175e2ed461b951310ba235c6258231089600ac00c8449096e02c4489819f030e3c1a625cbb5186e242426c823118963b8c2d494869897061c2d48912986f242461b8c3b99b2336c60e8fc6986f4cfc26c4c318b0e4cfa5dac9090bd62ebc5da883a985b112c22480b509753086225844927392ebe48489f388923e82484c4d9267e2ebc48485870b4216942d489f3122614bc5fb4c1d8be217bc84c4be3889611342f08be297ef342c0c3877f103a1522484d33f0b0e242429e911497c7047428a4909a67e161c88a933f08921df483982370e52032c34384fd12112f0e207843a9213342c2d48908975f136499f858708961124a898bb510762ebc2f4939d11ad2ebe2d2933e91af235c12b89a88a7b1df4839944d046d136629e89e509b211245d78fa3222a2ed63be907320ca15143934baf8a7a279426c88511c222254449c44b089e1cbc3718ef88a7b460c26cc53d0b0e224c4ee8231044600ac00c844909b214bc2d38901033e342c0c387350ef63c147298f0889b314f42c3889313ba088c4f285e910761df483982370e52136429787d48a7b161c44989dd044627842ce89e50bd220ec3be907320ca08dc393872909b214f43ea48938892224c2e789e5206617a2449c44d08924de427d8687019621f6a0e872890bb14fc2a093fa90a341cc3be8727102f150c8324107a436041a3f8c04527591fbe8fa849721691fae02e813b094a023a3e7c05f006a07c4048476f88224be2379c5db0bed142637985088ccb19947e48fbb09163ec233ac6751dbe14fc77546758a8615047d446658cca3ef42478fae8ccb12842448fb28cbf2f1c35c465d8ca2051432f463f8b9216fc89045ff80c2100a1b6c2ef14b10aae034920684ef018c903406f80c600cc0fb809080b316fc2e4851c80a71bbc33b889310e900be42e91fc80070164001802f0cca19a49cf805300de1f3c5ec406f893e125c5ea4053979a0aac6d0402f8cca014c017836d00060a6c132864d0c7e09dc2ff806e8c87017c0f883b88bff04c42e485b71aae04fc09c84f9180e456461f406f84ca000c32682770c86020c0378053005e0db414e80590bfe374c6bb8ca321e24df22ffcddb0cea15146394579a1e2024a037cccf00a7014c00182650bfd00be1b6805300060a7414d8265005e190c3268d751b7e354c0a2867310b61d6c9be8093193e07a40fb90dd18dd00be1b68003053a0a6c02c82650af200bc33286690c9a4e7c314827700de1dbc337885510b643043ad865d1ae2353c64e814526f91dbe6af8da11956051401b84db00be1fba037c64d0c52020c33a806f1ae2360c2a28c6680df1fac0a2806f0a4e1dbc26d875b23723682037c817102a1d7442d8093235e01ba3f5cd4f1ad21514631476f8a4e024c26d81f718d519ee3488aae8ceb112c0b7802d0cea12fc8a546758b7e0ffc2b7820b22da048c83b466580a6335232ec0370e0500be029800304ca00bc2ffc6450c9a3352017c5ff0af20db4001829d0536197431f827704ea35f46d18d611be64e3c0a2885b0eb615149be809318fa00bc656465d8bfe15e41b6805300061c84132864d1b8e3644902803710aa430488684d10d2e) (ReplayFast.packedGroup 6 0x18ec6b4853f0a4f1c446ad430b8542357c6ab84a5054a2f12017c919005e474c106c00319760b545f7402f8a4e0a940178cfd0a4e1fe418b840907fe0834173830d0616143c16b8de91b8234f4318931a841b33f429387f9005e08345d68c150c620b5c623930d1a79083631f89190a4e012c2e485bf0a2a08345ef463f8c7e149a017ccfd0a4e1c4433287f9182a0a940178d3309421c4469b402f8ff218c45d6802f187e12843888c40805f19440174bad862e27aa106c5bf07fe053c10647f980063d4468b87f9094238a23fcc5c50b92000c2df85b71a2e1fe492d8d190c560c5c1528d01261a30a44f5c50f0d711fe60018f51091634643158d9f10a60a943a28d008a4f246467e852700061fe48e986ad13d63d445df8d1117e63ac468d49eb85aa303c6038bad17e2300a3fcc317000627ac60881450ff234646f48bc11b811fe6608814517be014400182d71a2e344403187f88a4f24640018bdd1822149c68b8c1585ae37a2608c003177e0b5c5ed452792322f74674831713d6051425289eb0ce6215c40986910a4d27ae4f58dd497bf000c5ef8df91a312f7e16b82d518212f7618b80030e421c7c31e86971dfe0aca48ccce51a1a33f4001872117ba3d446cb86ad1bb2192c708891909a21a5c31d8ddb0a7e1c446e74bdd9a1a33f46678bdd0d5a2f7a31fc0770c7d2f7e6768e810c96125c39082d51232134434b863b17be3b041834bdf8b9216fc2db85c5183214fc3888c0897bb33f46868ccf092e18bc00187210b9216dc5ee84fb0d2e18ec3568bdf0c9647ec9db885517e637dc60c4bdf8006346c16a8c1497bb006467e8d0d199e125c31780030e3e380c7298bbf1d0a2f745ef8be11bee058a742c003177e1c84325891909a21a5c31d8be10a7e1c445eb4e539a1a333c7298e81800632ea729ccfd1c06051401b84970c5e1c843568ced0c9647ec48c885510b6134486f875b04ba024c047818900be1a5c31d801904ce17242df8519017e37dc6408cb3009a41e2701c31700060aca106c0b7041a4572686ce030006343416b8da29c231c446194e0399fa380c708800305ae347429f8e298e223452708c70d19f9380e3868df30a7e1c446f04df985b22fca6fbc04321be1b6c12e4837a35620da6fac6410c99186631886189be3000c1584def808e01cc10380b69bdb21549124c25803217442ec8123184a0ffc1fb90f904e241e41204c258032131c2e882290bb2173461280e922e605c60b8909d07e20902612c5d109fe13ec61288869bc708dc3be8dfd2851366e1e1898c9a77061c1194c3189fe30948684c1da91a421260dc4792439273620083f506f1257600c80df2b59251e00c80e3234124c606e819c9127570c4494913802a4632449cb990b1a2ab22f7c32b02b512de7d385451fb5112e54c91931535079e1e58f588033079c41c85ef0032112c44941e7a0de12dc4a38c1d03ce306c4ae476f87b254da25bcd9b0499113619e87d08893207440541e79226079c618876e83cf079c69d85e9107641cc25b8931089a112439491010d0e56dc4e64dcd8dc6310a0f3c1e721fa17a418b94cd1075372e18f90fc9b7f043441d444fa0de2244831844f0e5d36f661c842a9b5f0f0c2154dab8fd2107421583bb21ad369e9b090fd05e21de26d0c5df126d224e2f485871125112e0f3844b089a519a6c8c0f71b2135ee20b8d7a878f0f1c87a4d9b81ee079c22585169b233dbc7b04c1d83ce112c22685e10a251dbe2c38c1d0edd35ee1e390009ad71cdc38d43ef844a0fba1f2c3e5064244ba6a4c11f061d34ee0f38be38e6e0cbc35d4bb588223a224f5c0031ea20b5c6ab49dd8e6a17e20f3c1e7122717bc00c49018a5e062475a48ad883e43e2189c52f030e0c4c3ec476f8b2e2402391c7370edd079e5da872317c622b434c89eb03ce277482a8c1c83cf27ac34c844b0a3e257439887791136161c3c7824d20c603dc0d4944903ce244a4f5c69913d51c8e456869913d61c8a693c411199b106c65ac32f228d1c8e39185230a4a2772629d2a918d930de2078d2698431b8ca9648ad915a2ed634c90c4923318bc0218ff4915b113422489e509f256dc45684b70d32112c5f190ed123203dc836493782362ed2456c699115a149425b89eb126d22b625b88ac93d730c43bc49e58d0e1a644f0c7292576220a4ecc0cb02b926fe058815e93530b6411b499b882242aa21ac411086926369398c6c92df0f5c99e4913922624024a3cc37089611247d08c531f5d244e2c889e091af124c71a45e79d02179a308c80d107d12ee0d9902080571c042d081df0769009e20f81c520010086a7092b70a95006630888d71842279425d899b11ae26a44b7802b0042006422480271a76065c4f584531dbd12ee25d92fd13b2184446b802b0042006401384b7085a251c3f08d3b20e644044f544bba5fa276425d83191319188e690872689774bf44ec86111352235c19883e1184227944898623097632d41e089bf051610742d586f921e932d604289130b0e4bf44ec896f040a021c3f1842a8c47112c2248509056e0c644c6828b137e0f0465a44bb8896112460e84bb13c91846666834b12de184401580190c461b840d18d458db63baa69dc44d089234be2e980e709f5338e19992a4985b1a1c2804c1b8b5230b233ac6751dc925be4b7899b896e)))) (q (q (ReplayFast.packedGroup 6 0x3b2c38c455580320afc31d830b0b8a172400185bf0b6e496c1c78ce500d6099c390871f1a3e199c313862923590e3e00185510aaa155c68f838f19190c2e00c802f19ca0afc183806b04ce000c390871f07ee16fc20285c50c6219ec32090130c4e0de432486670ce215ec42a90df06162dc412e8293007e2d843768c82861700646728631005e0afc035871f0e42099c183867b0c82189c80986670c760c2c9ea8d7506b231ba185c30b1b0d19ee00c802f057e0c1c13387210e3e19ec31e86270cce1c6233dc02f19ca18c415f863b00d619ec6be8dc11be6193c8bd835b10aa214c86f91130e3209747468001195a11bc2a8838e8cf7000c20283f7005e0dec6728631057e18ec183806b0cf62e8c293864f22f60154429885b22261d6c16d8e8d19920064133835b1b5a30646598be100fe05bc103802d126202da33dc003080a0fdc017837b0e321b8c0358cfd05ae1cdc9998b668c770c1c03582bf19ca00bc00185c90b7e16dc2e28d151af218c431d8dbb22f6215486f910918ee404c6f29007006a00ec5eb8c090546474c6ad82d71bc118ee0018d15005e35e45d2830700d60afc13383f7080a1934440863d0c8237841bd8ba70e321be437191ef16c2329c1c4914f0e5d0c1e03582bf04ce339401783071b3a19ec32681630006345402186312182437c6aa825d0c762e9a33dc0031a2a18c438f8dbb1b4a45ec1a58ba710aa43046aa86e10c7718ec3488de0860f01ac15f8ce519fa0c1c7408ccf0c6214fc33d8bad10f2371c3d980430c621c7c86090df1aaa09741a586e10c761a446e04bad8c621c7c5e88be11b4a45ec1a5885521823554370863b0d222f6a33dc67b19a91ece42a93b90dfe372233dc5410a7e18c438f864f1b4a45ec1a5885510a6444c746867b19021b84151863b178919ee64484f982de081c02389b0860f3a0415f806b19ca00bc67e87b304ce19345d6867310aa216c86f875b22120a8c133864d0106220433480030b9216dc35986b10c8e13e41838325066243545e58bcd178207f43e7867b039a32725e5c3ff080a17149c58bcb0026553c3fa8c5a975b18a46b880430d661ac46be8d771afe136c3258ff48f6700bc00182b919ca0afc133864d0c5201ac66780431fd60afc133864d0f66333c4408cfd069633cc2a0863b0b7e171437f857f175a2f140239160978b31f416b8c62975b17142df857f040e316a3d9c53f199d01ae6728c33005e339415f800304ce1ecc68a8bad0c9a18f46f08bdd00d52eb690b8dba8f67123c2508db509421ecc3688881175a376438c86f90d5243225d6c06b0d32099c326863d05461ae23d9c2670f6635e46f58d83093619343208d708f67099c5d6848f0942126c3d98bc51bb62f043268db49783190431d8da28f671284247826717820064390871f0f66371c6e1864122692f165d6848f0006192c5e287b31b8e34448098c6f225a2f7e8719108978b2eb42508267178319346ed864118652eb65e08bad04ce000c68a8de5178a1ecc326863b1bc22f7616b82a31ab52f1600c80031a2a18c413387210e3e1904809862718ee19247854bc184ce129c249849f1bca36ec6fa8d9c975b099c5eb8be1091e126c5e88df517990afe0178003056a16dc2e48cfd175a1acc1988bdd005e339462282bf178213fc5ef846117892f7e0258bc497830fdc2db8045048245d215fc2bf17812f7667e8ce5175a31143588003197632fc6768c2717b318c42014bc599be316c2a08cce9783322465f8cc9236e33a25d6c02f1be12ea61de842a857f011c10382be974f35e41ad8de4923324646644ba39b8e0d6c6ba4a5987824aba48cc35b19e51f1e0018d4b1a0a0d6c6b445278006149c6848d1d06ba3172293d12306b60d7c633439f80062f7c6828bfb05b63582185c0031a3e0d6464142bf80e60cc405b420980c244e2017ccfd19ca00bc3868664805f246467e830b0a4e33945d18cbf00c20eec001802f244a2154429885b21be421c3ad8a590e0e347c5d4803504ba024419b95290f8e0e7c0f987111bcd00be672830b0a4e32fc6f682bf041233941858cbf0ca2097c86f802f23910afe1858527174632fc1ca83bb07d60f8447f9517133108263738ba2805f33f4017830b0412149c6728919197e1944001867110a6216c843875b14b21a6c15f8dd91a362e9c01a825d0fd61eda5d1c91919ca149c67e802f061608240018ba31a363504318806105112e8e48c8ce50a4e33f40018bc100c22eb45d187071a3d2f061858cbe975b192c00180612416421c4298d7317461c3468e4ba38c620a2248ccbbb005e2462201c2f700ce100a48cc2ad1985149e67e802f0a4e357c3888dd31bbe128c1568bd88a4f33f401785270e220ab403547f986aa54a43f045278a4e355a104c6b11abe355c10485278942149a104c6b11aae357c0018d050c62348c32886990b7e0ffc38687070ce235a46b6885510a6437c84387572346318c64a816f04121fe403983d70f3207746a9850f20ed1fe642d875b10a6421c42a90df1abe000c68286311a462e8c5e2803514b21fac925825c8ccb000c318862d1a3901ae03584a5094e373a185c02f19fa0c2c3588cc2861733f401782a1061518fe9d187e086174d2c6b28d5f0c96355c18582670c9a18fc6a7863d0d7118fe0018d050c62010c7fa84db1ac2) (q (ReplayFast.packedGroup 6 0x99c1358c3504ca24846408c870352081c6448915044a099483187890f6a54a416582cf12360c947a44c89869e0d3476b4c87922a0eec098826704d609948b7951f1236040415e8e95069a0fba640c26504ce0eec15a4c7d877631f40659317077607a406880d704ca0e143ca8c831902383c0a08f5099071b6c4ce4c8184ce09ac2e992650486081c1f883ae98fb032c98b86130c4a1b84310826704d609947ad82db1fb61a5c2e9926504863f0c1f88141075e081c7104c77882e10448524c6f81a62362631c3372a3901e603c808121d9052e0a5876b0bd5317612b8a5a98b717742388f14988f49cc8314c45867e4b82620c33f07960df22d6c1871a76114c3c0877f101a207427285ad0a9121e62ed8878987f0c649f44c33912a226c44e877d0f1e1fa411b824d026a10b2614c58f184f14942f64c258a4643fa60cc1b10b224d7a60ac11d24ad304634c8516981f512428b81a90d3250c2604c3190851301e9d1883a98071dac0a54bfd8d224f1a35bc6e30d6d2f8620885d11e5a2f841204bfb8a6a07442bf4bf3804600743e34be98b2217a25f0d105179234e25efc0d306764d6a5eed2bf08591d363a692d697b70f8c10d4bd7995610aa086c179021921c683790628043063401040aba00e1afc3c988710ddd027e055809f00592f468f4918a979b18a431785831e992f2e3178061245e0ee25e4c0bf009a00625e2d07717830fc4121461580e2053c8f342978c2a0f3419f86170c1a0a5a5dfc06720192eee33e8696976700fc337885503123bda3fbc05d0fed2eb633e8661060d2e9e7e28ead0276388a3b8c16907120cf43b881ba974b1cd435d44fb8ef6220c5b8445988b203a427d4ba3a28a08a426385d90b9e16942ce85a7005e30942e691971e2a495c0ba841f27f92dc611b872901961a1c6ac4931a0de2244126873101ee1a646b149198a5e158243cc5cf0bf10dce0df81c912b9013e027837309a521de246926e8033006483c484f8032321a425c0191bb920ce00c93ba8607006418147c7803256e23d9c0192b351e9600c93ca8def0064ac046a380324faa33dc019294519c600c948e8ccb006491e464d803251fa324c0192811191e00c94b28c7700647ca462780321e922dfc0191e4915e600c942a8adb0064a164557803248022aac01922e5139e00c93da85870064161446f80323302205c01927810a5e00c8296875b0064351439f80321bda1c7c01927010dbe00c939082af00640ab430b8032212a183c0190c4d00b600c802c84ef19440308631006a09dc905830701220efc7f49224860f18c48b442778ca218c4911420d80c2496410440758276449a02cc16f041615bc9fe808122da107c69f805900d70f3487a4069828a15e202cc20b1cfd00be0348cfd0e0a01d4035802f19ca01640348cfd00060ac465f870b080a0ffc1d88cc919e60c2c66d807d094a2eec0a993df23ce32243b98c5a80eb00bc672805900d233f438586650e0a32fc6648c27247633e2035c05900d233940178cfd00d6000c65f8cbb1992309c3188067109e01d2035c02f00b2000c03582b480eb1c1467c406b805e016400182b100e2021407b802f00d2054c8f38003080a0fdc1bc83170b6e32ec664824118b60d6456d949b14790166017800304ee0ae413b830719fa00bc034806b08160ffc03a836f041e02bc1cf820d04aa01621b7c27706de33f40178ce500d201ac1c7839f075908361068cc2875b000c66a8cbb19da336c644863100da36a21cfc3ff0b7e01d41838cfd005e01a403585c9081614541cf814f04a90e7e13b8cfd0d5a0e7a1c7c06b0b9216fc1c786ad0a2a0eb41cf438f80d6000c1c783ad08de2fec6828d53007618c48bd885521be097438587c688df0e3c33988551d02437c1d683f70b6e0b545fe910917d2011c12180f4875b01147f9438f99da19cc66a8853222647346134277854600bc1c7836f19fa3394034806b0e16149c1d684e704ed0eb6001840507ee0de410b8c89152a2eec0f58c5a84ef000c13b8d751a22371c6e48c6f17be35ca13bc665000645ec42a885321be444c13b8bbf179244245d9438f99fa00bc034800307ee1014151838f0e160dea1c7ccfd005e33940348307071e1c2c035800319aa32ec66789191b490e3e03583ff080a0154232860d071e43cc00e816f21aa1c141d9438f800607a466a8cbb17622eea1b7ccfd005e3394034806b061733542458cda860f1aa467e802f00d24d2c035c3ff080a19a444084e10ada0ecc86486a900d50afe025846080d71c2c20288810ada0ffc33484e10766432404182670c9a01ac31e800308120ffc19282b90622047c8f38c5b19e61514667406b800610241ff864710ee0c9415c83110096047c05b4069860e0afc133802f00d219343208719005e0c1c15f826700d219343208003080a0fdc1bd888100d616fc2e286e323de0c2c37c90c919262c446989299110603dc88094d516dd0c2e133864d0c8224647404069803218ec183806b057e099c672802f00061c842e4871f0b7e16dc2e2830b24b6193c1c785550696155c3338627106618a4293917b00aa214c8898e8d06de11bc6468bbf00b601a48aa83ad02de081c61493db21a5155e38f954b0e31155615f863b061617142e480030b7e16dc92d838f005e0c1c03583f7080a1554371857b16e2) (ReplayFast.packedGroup 6 0xf5c01586d1012a00f411c83af02661f1c1bf80eb040e397472f80b708fe18dc7368673051221540008ef68267099c1eb826b04720ebc01e8095010a041c0999377186a09a413789730636051c3b487e5277e0cbc216899284df0f5c01e8239020e025404290cb026509a600f802901ee423a099c26704d22534137828302661f74126428384ce09a418b92b884df25341358973116a0af418d814725621d9211cc03d012a021401586d107ae041c1328417083e10741d38993129a22d44b9831f0fba4c4a01ec09500560f5c0838131002e00a4132834b007a02d411c826f05060fc40d183748507099c13586f9076109be0988265020e0f5c0158239012a00f436880b5002e0d2c01481a3004a005c07784c701d6174c1148267003e00a4312826b0a4e0dd41f883af03be1784a3042399cba0d6c731403d8262007c1eb826704d6025400b80b7186a00ac01e8ff9039a322413286d112a604c4a8f823904de04044ac858b12cd09be4be858b130500f61eb826704d602540988017003e02dc61a802b0c36096c132916f2a3e08e4141810101f2479423e8983007a0d6c1378f631e1a3e340db8d50807b099401e428384ca0f5c015813104ce09ac8b7951f075e105c04a895512964794141835b00790a0e7a58cc50ff232a211cce9b06b63a5204ac3d71f0500ae1eb826704ca0ad4015810707ae08e4098861b0c26099c00b801f0c4a009405b80950506086c8f2901308fa0bb407581970dc10bb672f8e631cd6399c72b8e6d1cca126c4204283805604c400b801f016e07a41c2810707ae0bb420f841d07e2186c1358265040e07341bc847d05060dd47318e511cce39741ac886c86eb005c01280eb1da603ba141c1312a3e099c1328f631e8e3a5c1ba8ed8812b099c00b87011ff20ed2015c3d704720bb420f8267003e00a47c180b5005604c4176841d07ae0e1420f8f83016a11fca8f826704ca02547b18f471ed63db474b885f0ce63b64429887f222612bc1558f66812b04c4176841d07ae0e1420f8f8308fe547c04a84af050646ec7d942838ca219cc42990872382482c0338e9e812b0e1408383d705da107c20e8131230a3e0c05a847f2a3e005c01280950ca219cc42990872416019c7278e9d01de134485b4095802e00a413283851f263f247aa8ea51f4a19b403389b10f3602541418fd702021be429b896a90ff11fc4b0806710fe12d24b0c267002e00a41328f471eda3d944d8816290ff0994328920b210e214c3378ebf17990dd61ac88b485db08e41eb81070262099c00b826904d600941c283b1075e0bb40758bef17da103473182651cba005c3808e6b1f0639b442f8e5106ea081c8c3485f86b244240fd8ffe85db099c1eb826b075e04c4309801704d2007c3128025070a3e0c17686f70dc119b67e48fa50a823b9a176c267002e007c13280250b6e0fdc65d8cbf19ca09049d386310ca2081c26880b708fe0a2485b887f095e333a11cc3d7020e04c400b8269003e09ac13280251cde33c47cc8cf31eb603ac4b087c70cda3e14176840d04723bac1ac831f13250bb61338f71083e1074a8f82ed1d5519b6012801707ae007c09881071cde03ac67982671ee209947ad8f9919e209a41358385064a19b420f8c351f063f5420680b70ca208e423f8f1f1dd519b61338f7104ca3d6ca8f8eab00ce3f54318865110be19b245ac94d020225ca176c8b505da25e24b0c22918ed041e640813112c2091ca8f810701960f5cad14bd98636420a4b0c0d301ae032c5ec83f1083e245460f896097b3320406980d7020e032c1328c950bc2422c5ec83cf1e960b541978f7697b3034c06b80cb193a24b45ec89c8993b0c7c133826b07ae32341d84c95929624544b0831b0ba642f41218c9512a9323637193329903034c06b81070196432c6408c8d122a25844aa85d3063e090c64ac4132a762532640c3cf1901323613583d72a49322619293be99030c849df4c7d875e0b3ea9a83b0826703dc3548314820f0eec065801704d200a4135826501ae034c1678c7d020e32046448c8d05b632ec20681331ea213f40a08e0f17b2067c2598c6f232a3b5a646c0cb002e09a4014826b19d210340998fbf09fa050470f8bd9033e12cc6378ee903f63f2a644c131002e007c05b8f82990f0b6c16c8f48990332e416d8ce697b3005c01485d310dd04ce49c8905082610444ce83c31391041e16783bb18fa04cc133826b075e2f646408131002e007c05b83bb0c42186c30982670c4a09949df83250d5e1acc34b8fd9190e3d1c74a8651020e4edc2578f4c990f11fc06886310ce6215486f825d200e44241a58613002e00a431281a30dc23baa5ecc3bb1f06034406b8131002e007c05b847f04ce007c01482651ed23d447de86310ca23fd47d08799095e3eba099c3bb019604c400b801f04ca03dc09b8c870d0e04cc05b8bd91ea1321e1328fbf05b63d4263ec13118fa04dc1328f5105b6099c00b801f04ca52e45ecc26708fe4efc7df86af1ed23ef45ec8fc098fb107c20e951f04ce005c00f82651d2a3a5c16d82d51d4e3a643578f831d4a3a8475480b70c621d7c39e8e9d095e3a7a167c0d30776099c1358c3518fa24541678c8728e245bc20b891b183a24b2643c0d304ce09ac61a891504ca321c1bc82070569321e13383f129010b3e63e80d30776))) (q (ReplayFast.packedGroup 6 0xb3a083c3d9020d24162ef8bfa8c9300545f943c7882e0f1a155c48b05550b0e1fd82c284ff097c13f41578646055a1cec3bd0739191ea6286488c4f1074323456d8bba189a181c41306051026135856c858710241614347868e1b3a47ec5dd29a91896312842a91e30934178873091d70994209810d0c4100f61f0803c91cb36447b08ea905de3a5a46ec3bd066e0d9209bd0ff085a04dc9f148d98182095a467c47117a122d621687e10efa08da457d40d06be4072454c3d3076121e63be883b17d120862ac872e84d3188443c882104d21f742a190fa84d30eec134901d1147150c87e487985061884a8989a49067032c942470d8b4e357233ac3c92031043680e842d0da21f84086837e8507188438683bb084a0a0c13286750da20dfc0bc8821a0ca1df43f088208ceb19d480e470d884a0a0c1f084250506188413287dd25562f5a310c70d11b218844a185970cea43f2310c6210e6a21e448a89310fbe208633a842c8c4b1f7c83788910dfd188649c87350c42186c3098625230a24cc41984531f591c364108c8d0e1921fe36883eb0e3121b6431869e90430c5c29347f9877a1f72386c8210da21fe4386831720391fe63fc892510421b44393888311224a3449e85a30c26189437083e30e3520863fc8925104221b449083e30e2e161c2d3867521fa250a436c3bd0db60fac823482187d6208439a8942904319d49e789330b2a43f23fcc26707b209ac61a89150ff206a4831906f0fbe09a421647f984ce09ac8b783b512361b8c3e2c319266519d618b81dd83ba149e1f593be83bb005c0148265004a12dc0ee93bf01d60f840ce87c50a4e3b5c16a8e508a4f0c7c45188b7030a22a20eec4b7002e00a433a819d0a4e07747774527896e19d40148017033a184c13382650ff20acc05981dd08ca149c7738edf09363b923fcc711277d1c3638693be8f8b12dc0148017033a077476d44b7896e19d61f093be8bef321c72e82d71cc112de2fb85fd05064efc33a87110052005c0d188210ff2334c5f584b7002e00a40d182650f89208641088eb134a0c7c2cb8f7e90431b6c18f8f848ff3228c17488b68ceb00a400b81a304ca3e247f2831f0ce91f9619b95168fbb4b242154765a922342a37fc24d1cee1cc2336c1a90ac117de30986250dc114b62cb890c84df165c2f441dd84de0772175c8910fa20bac39844338e6e4c221fec1851db60b5c76b4399892e3fd2167c3e7277d0776475818d11b100f6141853705064b643098017003e00a4312803d082206740ee85a50dc202dc29384650a5a0b3c044866c859f005c01280eb0052067447588a311b231bca7f41dd80524b6400b8283007a10440ce87390c42184c31281dd0bb61b842fb85cf22a21a5c1fe88eb11b206343b241dd85064b640ee83d3059d077600b8025050600f420880eb00524b640ce801f04ca07741cc84331da223ac4518c6f1cba39441ac8e6287334a9c141403d85061ce494d92d90c26005c00f80290c4a461405b85fb0b3a1b840d184650a4e078c2968375220a49d41cc808911d61ce494d88f107ce00f21ccd2d9116e228c1cc88ae8a6f1ce49844283a5b20a0c25dc8f71326184c00b80290c4a1b840d184ba85074b643108613002e00a4312826505061bfc37081a30a6e334c34b87c58eca1f14348818912091f167ab835f1fb51d967748eeb0d22320a29bd2d90dfe14dc17488a28dff0a0c29b92d90ceb22dc25bc6210c26005c01486250dc2068c669899d08ce1a5c34884b71dd10a0e96c8613002e00a4312819d0dc20a0c25d8921030e1cd4777466d916e22a40c28d448c6f099c00f802904d6077c99d81e28a6f4614309801725b2119401481a30c4a1b84098801f016e1cd413285270a5a02247f288ea8a5b38546ff85451c41149e00b80290346184c31286e111fa265c25dc1891a890ff6137867485074b64141438d87d64b3a167c267003e00a41358417059e0e321d7c77d20e62dc21ccc8cf205222a21c6c26704d63262179d0b920c90bb62c684ba85d34b5c144d0951b5d0a0e475951311b109be0c38189124106b604481ac847314b42a641338a5a1522083c1cd23c902563da9248807b041c0148017012a067401e8265026623dc11c90a518ce34241af882104d30c5c9df4239826623dc46c8223066e041c0148017012a067411c82690842239413781a9049e10ac3ef87c50fa20e6c17982e905ea3b243588ecc84df2394111833704ca09bc14186e3280651443ef831708510a0e111833704ca0a0c7819403201e220ca7142838732063476a426f84ce063477e426991ee099c46e842b188e1f7c448945e8473041c7ce4133866e041c014801f0266106c20c81dd0e6e49fc46e88e504ce228ca8f83ef262604043c78ec31d26226c17a83990e6504ce01e90a50e6e362a083c095020e04cc1df83bd11ed04ce47583c11325041e19793be807b005c00f8029045608a404a819d007a0774083813311d62ef44a641338052007c115803d03ba099c13281331a4a341c64b8c6507320d7c6c28d810dfe3622099c26704ca04cc1ac8c8b071a33fa099cc5f071a3152083c029007a005c1148095033a23c4492898f030a316201ec3fd045600f204ac017005209ac132819f06f100f6133801f005209ac63e402b8262099c00b801f04d609940128385020e) (q (ReplayFast.packedGroup 6 0x21541064059853e3d7201dc03b006601541519023258e3e1c4cb8f5c807700cc8098fe300de18b47b990231eba00ecacf82771e2e388c1038150807700cc0aa90231eba3dcc03790131fc600ec7118493006a3edc80380590f263c5c84380ac80773dcc019815500de08440a88f17015a1e6c86f803a82a30154232861302de01cc0a9403b806605541088f7320463d7431c8f8700aa01bc8098fe30076054405b415580de0eec01990130e3100ee15481551eba39c401d900680df13bc7cd803300aa01bc7b982a11f0e4b1c4cb4153805a01543a181399b1e03d2037cf9b0c723e1c156806f02a63dcc31c8f87055a04e20a9c2a5027310c4711406f9c46018432880350066404c7f1862d1f8a01f45d3856a806700cc27a8fb702a63e6c09c8fd71dda11fc2598e2300c601ba27ac139095a00ce01984efa0463d72019c03302a63e6c7eb8f1b1dd9022e1518f728067054c7cd813900663e1c7eb8eed0c9e19443258fb71ee63f84256829b1a7e220415183011eba3c5c2a88e232192442402f81eb02ca0e14045415380663e1c7eb836d00663e1c0fc8eed02a63d7427784f51c46018428180511ce21b1c30a8fe28d8f1c3c09c46158eae1e5c3ad85ff850a3f12281c1531eba3f5c27784f51c4618c477685031fc643943ab45039fae3bb401f81390c8211942568fc51f6e01f403a8eac89eb00cc1568f8689df00cc7c384ef055a388a277c4311fad054e01982a71f0d054603b8fc509163eda09cc0331f0e05447cd81531fae00cc7c381511f360db47e881391c46129c776863109de48447b944ef80663e1c0a882a11f350db632881f985423dca0a8c1511f6e3f5c7e881391c46129c0198f871dda07e47ae82771e3e217c7b9864b070a3f8418090c883f33f5c7e881391c46129c0198f871dda0a6c7b990f10a0505467768fd10272388c7eb84a700c605447cd806fa27e01ba0a8cfd71dda3f4409c8e2300663e1c0a88153854e3d720a8c1f9176104e67e881391eba05440198f871fae3bb415182ad1ee63c847cd41519fae12847e2413980660aa47c3403382723edc7eb8fc509163f5c019836d234a3f8c31681391f6e193c3378853006605447ae813902a63eda1b6c03302723edc0a88f5d1fae3f44247867310a6054e14f87451ee504e6019815127ba3d72019c1511eba04e47568eed1c4600cc0a984ef1f6e1e7c7118f7300c23f5c7e28145011e1d54843836d130513be71181531ee63f5c77680330926259c7e241539fae054c3ad885b041b48847e241539fae05447ae8eed1f8a12940a2809303ee0a747cd415182723ab47eb8eed007e18e43188f7302a2388c16b8fdd0c7a054c42a90df05aa44247388f9b09ea2eec7e286551fc1054e7118fd7041a054c7db420d9c463f5c218850f041910c62528fc482a7124c363415185aa0b5c7388fdd09ea467209ccfd702723d74318815102a6388c2578fb71f8a0aac8d58d9e82a7054423f81391eba3f5c776803f0fee0b540a9875b1ce23f7442d863d09ea2eec106d0eb1fc1054e09c82d71eb9054609c899d1eb904e67eb8eed027200cc711829f02a104e609c8e23053e04e47118fd702a33dcc8fe87a10ff64f747db82ab1f8904e632280571fae3bb409c815103ee3e6c14e8f7323fa1e843ad8be708fe11920a8d02308fe01a47e24075891a01d203ec6391f0e054c738805102a201f4711820d08fe12847e882ad234a3fe430a8b711f35083603886391f0e054402886510c6219bc42a885321be421c3a28fb7095e02dc1568f9b22123fc44a6407d82a639c431c8f8702a202fc6b38fdd00a2194431880f719ea33dc67c8061006a129413b8db90bfe3e6c42a885310b60b9c86f90870eb60974905809105a20cdc8ac87b90f6a1edc27784f30f921f8439e8c63084e3edc0d481f3036601f412a8fd1086212b42b38b9082a703dc31c8cf502a6388c03084a50282475410641538ca218c431c8f8700e2054c4b08fb7091626c42598fd1016a0ab47cd88411e3e3c5c776816f0f3126c602586391f0e02dc1568f9b13623f448d28ff923ce2dc67f18f170ee63bb24d8c65110823c7c4a64961809618e47c3815300e2194431884af016e0b6c1568fdd1f3618f488d8fd109423c7cacf894d9dda081c78b46398c72388c4b08fb7129a3eac257899d85aa39c48e9899785ae3f724a6cfc512b23ab44b08fb71306256475686391c46195c4cb82d5129a39c24cbc4971fad260e2878fe092b33f143f68fd68c733f5c4ac8fab0c7200d424f897d8cba3f124acc06112c23edc7eb865112b240348fe8fe112d7143c7564959a10e256416a82d708fe39c48e98fdc92cf05148e349619fae2ffc7eb848b1f89256631888530cdd22864508d9e92a70b54738494d9d823f5a32ac64b04ce051425286550ad619bc7db805f10b63c5c3ad8bc901263bb40f481f91d6615bc7e8494b85520a7c7c38f73233a2efc75643998c96125c9298855218218bc1cc8d55000200dc7ae8e2305520a7c7c388691ee5250e77684f910a924f65e48eec9273094c12885b11781078e00a801103c524ce2c8877890f321e494b492582f245ac44641ef8fbe1f84837877d20c607bc8324647883a191a313c3cd0c4d24662c4891888b3174c22c4921881e324248dc497175d245603091b2921b0efc80542cf865e) (ReplayFast.packedGroup 6 0x192c1cc84dd0cde39c442a8bc921be4424776405d8076001c00084b9097e388c0268f9b1f563f5c3218f170ade00dc7e287eb1d5a024414281e903ee39c431b893c809b001c0008fc500663e1c7d58e23006e3f5c036807d00ba215442d90c10eb630348fa808f09a239c40268ba680bb001c0198f8700da3eac9298fd68067000471180071f5600dc03a885b0eb61fdc7568855218200cc7b9826700763f5c3178fc5097205148fa850f011e024c7388fe100be195478b8f9b179201fa02ccc6121f1010e02e896a8067001c7d580011c4600dc7eb862f12f900067e280011fba01bc7c380331ee618e47ae804904ca3f5c32880071f564edc03187ed1ce23edc756814f017e2f9403b919d22ea13dc18140019fae00cc7b9865100de3e1c0038fab0c5e19bc986885510a63ab486087451f6e3f14381800110d2260a019c06f1f0e00cc7ee82d700b100ce7eb803b0066193c7db84b11fa2192c7f080071f5619f4339885521820a7c7ae8d550a7e1344a678fe28067010c01d80071f563f5c317866f1fea214c26891131f8a4edc738803309623edc155919d1d5900ce0038fab1fae010c317866f1f8a4edc7388ff510aa430486f84d100763f4429f85411fc63bb40198f5d016a01143fa80b30425010e0038fab0086016201dcfd70ce602b47db808b000e3eac01d8e23006e3f5c317885510b643043ad8c0d09a204e47388fc50fd63ab42878fe10c9601347c3865d0caa3dca026c0071f563f5c317807d0cb217041dc8f5d009a2ecc77641399fae001c7d58855218247d47e240ad800e3eac01d8e232ba63f5a045c03b1c463f5c0038fab015a022cae98fb6815b43c47eb408b9f8a3e6c0038fab0076388c01b8fd70c5e1fac3218ead1e2e143c7f0864b0fde39c40458fd10a8236cc7768f7304ce2f22045c03b1c463f5c0038fab0ade1384440861b1ee62f245e5807f83ee3bb203ec06103f101b61b68fd680773f5c03e8fb70c9e00ec7b980071f560a7c1528f5d1f3601b46588f1f128501b678b806d1fae001c6ca8faa80fb01f42c3806f1f0e00ec7b988811fae33dc67c829f054a3d747cd82d51ce23f1403f8fe10a0a159c0b180071f56010c7eb862f21be442412e8eed0696084411d81a080ff3f5c0038fab0c9647ec76088571d5a204c09e82ff0a5501f67e880071f5600ec7b9829f1eba15047768fd700de3e1ca1f888100fa13e40b1407d800e3eac7e8829f1eba14fc7f18fd7008618bc2bf853300ea215486f82d704ba3f741a5953e80eb19cc7eb406f8076022a034c345264900ee01d8fb71f8a018e7eb80071f5618bc450403b80763d741548f8700d2018c7564069800e25647d5406380763d741548f871fae19440038fab0c5e143c7f0886923f600044298ff5210e13444a58e71276e3f1201dcfd700c6215401d40639fae001c7d580432182303403186911fb9018e31c8f871fae19440038fab0c5e1abc7f08fc50ebe100c7388ec11d5900ee0038ebd1f5500ce0038fab08aa150426d84dd1dda3f742618e70800f3f5c0348f5d000e388c01d8fc509663f4423f80631f6e193c019806f10a6444c74682ab1e2e3ab403e8f7304ce0a8c5e489531f0d01be0348f5d0c6200ec23f806322f63eda034c033015a00ec23f80631f6e193c0038e2309663f440348f17106e3a32034c0071c4601a414f8f7280d3001c711803b006605bc10390db1fc618b4039847f00c61e647db4063800e388c257803b1fad001e7eb806f1ee6001c7db803b08fe02147e280631eba01a414e807b00fe3e6c7568ba71e2e0aac892937c80c701bc7b980071f6e193c01a80751d5a01ec0318bf11f0d01be01d813f09a204e43ac881300de11fc7e281411eba0a9c2b88f86828304e43ad885b0ca200ec23f8ebe827f04e43ad885b007611fc019883510863f8a09cc03b08fe021409c8f5d04123f1403e8ba6827301bc01d847f006619141b582a71f0e24546eb8e7080df194401d847f00663e6c13b8f5d04ca04e40378e7117563f8c31692052b3e214c78b9113179211fc0428ba72276024c7db81fd095a3f4209cc651007611fc019875b10b64814056cbab1fc501be030847f0bfd001e041800680d3018c7c380071f6e193c133803b08fe0a747cd80691ce200c409f912680d33edc0348f1703e2193c01d847f178e3f147ee900510ed01a6019805502de00b40348fd1041604e48d34069810a00ec2c384bc80c7001c7db864f04ce00ec23f803319ee018c7f0866306020a6c7ae80351f8a01d47568069026205047388bc904aa0a648ae4069806a4e62031c0071f6e018c7e28da91d6218ac7388bc71fb9001e133803b08fe00cc2568fd11f8a01bc7f0864b00d23e1c14d8f5d006a3afc42d875b0fd63ab41508f9b03fa1f3c0038f17179239c2034c03b1f8a01bc2568fd10cd211fc18b806904ce00cc02a81fd03e63e6c78b816f1a8e0e8c016829921aa139c9bd406f80763f142568fd10cd211fc019806f1f360a847c3806903e63c5c6a383a30a160a6475c907680df00ec7e284ad1fa2099c23f803300aa33dc0fe80691f0e0a6c1808f5d219218c401a83850f2a3f8c41a806f1fba0b6c3398e7110aa216c86f875b04ba1f3c1a58f1702de3712037c6410816439c276850b0d9100ee01990131fc601bc01d8e2320463d7401a900721be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15221b7c52d050e274c8c289c30b16111c221836f0ac2255c0d481b30bb614fa2a0c5d1050e05e40c48efb1329117e223844308bd14fe45689ae8a5b16748c1452b8882111493e91008a4f088c112850b915624bc6248916896f111c22184b68a0b563c2e64503844a111c22287d909f31dec6854287850e460c2c384f70e6a169c4838455260224ea27bc73524bd13d64108402825b131c2e7822b0bb2324c0968d631e2a1aac7168575005e1732276c441088e4b5c36d911e850f0a1c8c1445f86aa47c2143c5a7050d0046230845f00220d9a273cfed0a910a1e14385870e6a13448c2844109ce237c22a82e9122e253c1d58fac89cf13442ed8fc70bf23eb427891db1fbe137c7394287844a161c26891850882111c3038443088a139c27687d906aa1f7c40c8883112a1e24398824d0a8e1524368817909ea167c44391db1f3e10b414388811ec913d60bc859d121e517496b842b11e623b41dd84ef88264b32276c4e7044a111c22287d90ef6169c9cb88da89cf16742c3843f044a1104223844508aa1f64201893f0fbe20640d78daf0a8e15244dc89a30da205e420983cd2599137699b842a887f0dbc21f8c6c89b7111c22292932519130e1e0876483b30cfc0ec44bb8e6a17ca22dc471055e4e84a2485330a6a55340ce845b02ad12de1aa88250ac111be88086911116203427444558882111c5fb44318bb617442fc442f899e12d425e804b02810ee61128447088a16343ea83b88817111c22186ed0ac9100e1128447088a16bc3c8906287fb11c48ef9468877320941b743ad8ba217d21d3c55926650e8e3048605112a1e243f0872f20c64774215439f816205621ccc225088e111460787d501ee1e24126438f88e224fa1bac471181d0dce948880486df111c22181b10ac1025615e8094861b1074145830d0c4a10041dd952486db4b5c55e436ba0de2244478435b925242fc60b4355888a111c3ea4345883a4ce2185d2d7111a0c1e40f826e81f709a407d80c88607063c1344301841243e20b8c2d3059a22d200cc5e1098e174c0ab817107fe0fdc87c8019048105c611481710b990b56685859713690b3e62e8b7285571bb417f42a78b4e1bca150c2a10312063453642a195b6061c54a403b8d7e39e200bc01700750a7600b8bc8813f005c04f4297802e0dca142c01717590a0e00b829684ef005c5d1426b802e2f82134c017128d099e00b895c8033005c00c4265802e213a12dc0171095095600b8302841b005c3d9420b802e1a8a104c0170cf507f600b867083f3005c33241f3802e19320efc0170c4d077600b863a833f005c2b6419d802e16fa0b7c0170af1058e00b855682af005c2aa4155802e139a0a9c01708dd054600b83ac828b005c1cf4141802e0e3a09fc01706dd04e600b8156821b005c185403d802e0c1a016c017005900a63439414804b08f411f83f1003f16c487c4017802e007c9df83eb059e0f8425d801f096d005e00f85fd002e007c0ee4017821a009447b803d13aa007c13280170196321c0b080b31382166c9e34017925a005c01482370f0a223c43e87270da204e40cf8265292504e647b892d003e005c0148265033a0ff44c94025925a005c01288bd01d6007c13285f7279100f600f803d277d043600f852682170e9cace837e815b104cabc401f8662007a045c0e70ba6178408e8bc480ff039ca25407582ca00e4003406d8b4a17ea02fd1010d224a7a00fc32f003d00ae2f292d6803f022c03f801f00be099c1928979005626b403a80ad132601b447b859705fe0f84a3b40ad857a33ec19b87d10127220c96b4075802e009403a892c80ff022c1328f5f04ce3dd418b807f0c4222bc13480930776043203fc32500be00ac04582651ebe099c7ba8cfb062e01fc04983bb015a25cc4c782bd085a0e1c44240ad84d609942098bf906f5024e7ce82ad1c4a3f6401a86510c3101fe04582651ebe0c5c03f835b203901fe04582651ebe0c5c21787e120e61c9c39483550d0e01fa00fc08b003e017c4ea8257005626944dd83bd066e32a43f08325131233eca94408b803e022c4ea805f062e095c01589a52a7a26ea045c05f01161ac404985230a4a27244e084c728d227442c485e910722244946802b1359024e35986b1062e099c1328fbf1f823da47a885eb107e0c943b4897905b61b32045c31721fe017c35986b1062e148c292802b085a407487e8bdd0fbe18cc448872f22221a2c310808b002e096c1328025136e03bc44f93511eaa0b6c736408b8c26005c26395b708ca131ca3485890a5a01b436d89a0803f007c9788282803f4b6402f91830116255447b8017003e00a48c2859d016e27044e881df01123802045c08b011f1744031408ba5b2017c49688f7002e007c0149185016e2704044819f281501fe67d8f5f251e3f7a03ec1a9283101d6075806f81a639ca02fc32f00bd01b6209819706ea4c5a031c5db13b9017e45e8317085a1f84839826b04ca4b5c80e88b70da20f84475837a80bb41bc448906325861cba026c28d2a89010e35d867d0d7900ee0938121005a19ec3964037864a00ce15b80490561001e03280b9021500067eb80071f56000424b8fc480033f5c878804d1f36001c000803b09723f140198f871f56388c01b8fd70c5e1fac3218ead1e2e01740308f7304ce010c14d8fe11eba) (ReplayFast.packedGroup 6 0x111407d8381071e15ac48b438f848e142a1c0c0fb125e09ac4a2801f127e11042238443088a3a0c2f48225107e1de448b88010d3234b446d9565126a0e3c90d8db10a4624ea07dc26b128a15b448b801f127e111c22282ff1d0643ec1dd80fb11b615541e0892303b2249a07dc5df038e422c6428391124d007e00f80fb122e0e042ff94a1124d03ee00f80fb125e0e0411284b708be0fa40d481b90dc6249c20b83b307e64c1207dc01f04d625142b6826b003e251407d87e7087f207c2f440fb803e245c1c085410bfe1b8c49381c501f622ac216831d12de247207dc917124e0714098843e803f0e0407d85b7003e11cc2ab856d116252842ff88ba8aaf372c4e585278a464d02239c26b11aa09ac2768257134d007e2ab826b0882111493b80cb003e27b41e8826b0882111c403880b112220742a386d10db6269c64f928d1379007e2ab927701961104222801f119211cc28f85e51185007e293801f0a4a276c2f2c5410dc60fa42d48d6a803f111c222801f0bce258a00fd26b0b6249dc220801f083641dca3781a9037a02fc25b802d00a2364a293d2770196149a2abc19704d6155c0ca8441088e110c2228e8319ba332c2f28cd08bcf08942f345bd837e072413445b7870203ec2db85fd02f2110422385491032208c2fb819704d6155c0cb818f032a05e42218919035216f4308c10f127117fe37685408bfb111c22185f7262e17f4412856103520094276894e8bfb1104223881b20e6151c36d9101133d17de06580e301ba17cc0fc8c1488df1104222846e8be71104222846f12c516de1c080fb0b6d179625684608b6f08941358441088e11142db931701961f64403856d07a227b22dbc2250ada0dce1358373134d03ee1c0826b0ba616dc073909319a6340c0c780fb0bca25b44d3822506e517960bc856d0b7903ee12183f1021e09445e281c301f607e2087c115021e00b22dec4471d6a253a2dbc3810b6e3bcc27688b88b6f16dc2de8ef31a06372c22084430bca0dcc36d8ccb19ba33446778641236917964ca85bf129d170642287e9286516fe20d816e8b7b15b42dbc26b1de6155a2cfc2e504a115e6210815504a10dce2208447088a1b6c1b944e78882111c22284e687030e0446d85790dc615022bcc54104d62444220844708861bb447984ed11da104c1e6857903522464412881b0a92151c0bc86d1259915e619f826b12220ecc20f857191be15b622384450ad70894741456588224c122a0c44708861502205c40b1d0515561e190fa8a4f1104222852308e717a430884e48893104465a43d18d2213a207dc5bd01f50ee68519100870309ac1dc83d1128a25b423983810a4e23521c0c26b0aaa27b422485b10b6e0e042abc4ed134d0e068d38441088e104cac991490aae20642a48179070208f41fc840101ba51bc37b45578aa2102c29f444984d6110422384450d2230144d384131df6090c0bc80cb0a921124274455584d6149c46a9579082624044d345278aa209ac22084470816095c29f89a7103206242a4447388e61544135844108863e8c7cf8e15096216aa239c55108161104223853f096e206423943d187a21544205447383d615221b3c07706ce160a21fc9171156249c2f0811d0f39102e135844108863374668847319950f4629f8c0a86df1cdc490401f8836007c93542878666431a135c36f0882111c2aa826b044614fc40c828707a2162c25b845f0a92151c0d486ed02f20634368910512a2327c4a743d186aa20941b7918512b644140d484b7081616344d992a111fd0a1e2aa826b04460d543c4853f0ef610fc1b7918518da0a1c47f913d29c226cc9838998850f09ac2aa822306aa1e24636853f10321ffc118828706de110422384430b1612ac25b845f0a9202140d481b90dc605e429383e9042d09ae21f925f0aaa10fc1b791850aae276c49d858b0ba209ac1e889630772241a2abc55506de461422084470aca08942ab88071016208c40e856b0ba209ac935895b02f2162c2a4456b86de46142238443126a245c2c5866d2209155e1438441088a155a2b2c2870882111429f88070aaf1a4427145558a5a155449f852d06de09ac4b4822524ea032c21f82870882111c2228803101a139492f89e88aab088c22284471006203421f82870a5a110492f89e901b6139221fc73906dd0a1e1b787390a5a461414389df087e14b48c289df0bf6161c1b785d1126a4cbc2aa4287850e3b721e8c36f0882111c221926b082205e41e88556887f17e42ed85fb0b0e0dbc220844708864cbc2aa843f24d610440bc929b0aaf152440c88230a7e157c11286ed12a110fe48b843f11b515561b782230aaa117c25b841707a64a6c37181a9249d15562208447088a088c402845f103a1bb42a4818711e50a1e2fd8587050d149e1b788db11e606346bd88ec850f0a1c2e885cf0a4e0dbc2968441088e1114402881d0a9215540d491050aae24fc48b932f0362236a2abc44708821114402881d0a8e1b442a4817906de061c0c6855708be1bb499788ed193e23ca2abc36f0a5a4cbc487455586de14b425b893f265e061c4874527844624ec29085268a83157c3a7933486df1cd4143836f260623e21b7c2870a5a274c1b7892f230a270c2c584548a7f111c22287d886df14b414389d3230a270c2c58441088e15041b788251036)) (q (ReplayFast.packedGroup 6 0x66c12189110b6241dc285810f11a90dce002826b128a08ec20d9277217616c483b946f02f209ac0028945001a269c091820a847709ac0028945003e0dcc0bc823b09de275c1f489f10b1a2444849800d134d0fa620d85df07d231aa277c26b000a13bc488800504d6251428588d501ce13d2277c26b000a25141b9823b02f211042239093134e178484589bd0db615343e188dc86e709ac0028945003e161c1b989ed0ba603a407082411df60fcc1f889a7001a062448881f928d613ba285c26b000a095c17489a689eb0dcc4f644ef9a06038422181f90b3d13b60548683013a00b2274c6a90c8d09662ef814104b10a2614487288733055c73d4005800a007c1cc859512690e66002801f0732162449f4399800a13a400f858708e20e6448b81c708b513a600288db0b2e007a273c47b088513769b18e5888870384074802c880717ac055c42d027a0932006c441088e1b6c96b911d0a9900260068009088e111411287d908061f7c0dd83910855001600f80ab0b1200121afc447088a089494984f482771b6c2a64005888e11140028969044a1f64441813b220227a209dc445088e00144b482250fb21f543c488830e521a1c03f88d106be4c4c4e987231309001600289d30822106c09d82710bc2006483b413b800a274c62488d1088e11144f48523125220e466b87d8800b04ec2cb890f11a216544ef80b1000a111c22287d90faa1f7c4418895011b10b43948731062e00a2002c009000a18143018bb7011a45a4670413b8882110c1af8cd11996165c487859513be12bc66b8bb70a4604ec4f48c231a060062205c58913a50d7e22384450fb21f7ca1940ab8156007c2c3859506be34b40e393770766102c2388999138626cc259c6db0ff1102e2238443088a1604371872f112a33443ea42e5817e0864172804500590d7e2ca858706be424c2d885b30816111c22282250faa22543c48d2888174c5c0658ef30be50d7e1af8447088a26644ad92d7044a4b121afc35f11064b5c4a7847107310d7e2238443088a0d7a1fec19703ca4c5c13481cb012e08621d1c447088a08943ea83a28157007c2cb80aa87571cbc39886e30d320ff21afc7d908e2334212dd52f096a115c0ce40ab803e02ac483825b0d2214aa12dc0ab120e111c22184450a3e23fc2388cd104031f6408ac883220102ae05588a52af24bec20988f911da045446f93771b4223cc47383bd063254ea08ac447088a08943ec87df110610ac21687270e520d4416692288157161c055890701f7301c49440ab8156111c22280fb0bd620e43ec8cfb0e6e3de447c40fb8a4a23fc2638c5b08b2006609180188157111c22288df044a1f643ea8839112a1e244948731049a52ec483401f803e03ec100840b0156096c2b8811504b622942ef937711e60d7c47c841b28de13b447681dd0a4e241a1afc4470886111474182ff21f6337466883910ade321212dc447088a3a0c2d18cdc822b096c6698115120e11042238443088a440434893411106222c28f87d9101a23fc11284e908e20d7c0658db71b1a04742598158822b04542b6835f99a62ff44b14115838e4dc49b9802507f20fc408a82412ad209a212dc17906be015427684e7044a0eac0cb818f04b6253a1d5c8ed11be0e042ef810f04a641dc0eb814107f609a498c435f82f2110422184e7044a36646c6856f0b46305446f425b821e4dca055c40b0882111c22184450ada02ac74185e910760bfc83986e30e4e137497d8ccb19ba334425683ab21c232dc3a1825b18ae0d7c4a744dd8bd220ec83987270da220fc40084410886137412d88b12aca256c276894f07ba168438c44dd82f21372055c4ed081611042238443088a3a0c2f484dd107e05e440080ab132a104c27788bf2aca270c2d084711b6d13be22084432af2332c66e8cd1047a12b48ed40ab888e11042f4883b1036151c36888450fd2111474182ff0ef213740bc81e90c12001430290fb288e0eec05586ef10ea2194285855709dd142e2f488450fd2181430390850d3d13be28584ef1175155e6698ccb234e32da205c40b17fa27a2205c447088a102c77984ed1345142e45c8daf114913762208447189617a2100c0fb003e08021b9c0cb08dd0d56135831908521f848399101011627b2100c26b13e208041aa84dd12da08941b989110a1615944de437384d60dcc2a0c25725022352285c225088e1114930910289bb0eec39b8dd086ab09ac4f8820113ae0d544b685df096e269c9bb89bd07820ecc48844b784d60f0c1de8911211626f21aac26b13e208041e887df085a089430486050c0e0d5420188950f121cbc398824d07221e8c239c51b0ddd0f46112853e840309ac100896d07a2275c22fc225088e111426e43d184d608044b6822507a224441b983db0b463e421e8c26b040225b41128441088e1114239845f0312269c12b88d525f649dc4f680cb0fb2201c1e8447384d608044b6817908bf0894273420184d6177c22f8179096e275c696841b122243e40d484730eee080225bc45f02f210ac3f0881b08e71104223854888bf09ac12d89d709da10ac4d387e11df641cc2e987290d2227b212dc5df0882110c635841b24ee02fc87c825b00a23e8c2b78f9e87d30a7487c43b3838e168c0cb8bda871f440418c909e870314d40e88193248d03ee1358945088e) (q (ReplayFast.packedGroup 6 0xaf439887d10d32475c07b835714a60c6496f8bdc86af1cbc03a8a2708360cd437182bd06ae0be413e83951152292a220ca17203a228ca064357862e0d7ca0d86ba84cb1f84ae0409386ae54a203ac26500ea28d415e809314a6089421687df0fa20e5c8379063049a2244398872f0ca61b1434d80f70d32001421687e120e623348808a5d1ac6298439390fd17ba00ec34791be812701d451a82bd09b629042208a4b072e024a220c4410aca285a26dc075146a110450b92a314c20af41ee846f14961cdc1cb8839110617a439384b78b0e52721cbc22520de22441cb87d088df0cbc93d444180ea28d415e82252802297415d906f11221f441cb83351496105c1e7927885771dec41c888309f61c9c11a8a6084cb01d451a836b04ca024c520426580ea28d41b5831914a6220c41c910106be297450b85d32546424c530826f140901d603a82bb0e46294c1328a41062e1154220445f8dc61b4438c445587ae0c34a92869908021cc461e8447913603dcab7444588321cdc863426585760c5c13243c9867e0f24a92426589b2294c20983e1276a292c52c9413140a44040cb8a5d2aa6174c9b28727048a1b441328d6e8883292c205d41325ad0f461f593ce8577285c15d8a53062e08941af906f11221bfc1458a4b28260e5c39481710fa10aee50b8419062e0d7c15d8a4b07a654da1afc77b1106071203ac35f00ea23341738a4114a60e8e002842d0fbe2244398872f0ca640745ee86d50db2212203ac72306be290450b82e7119a0e8c529940d085a40743f0835d0efa3dec1478075188d0e8e19487371f110d7e00282e7119a13645298bdd203a10b41aac6330fbe224439787310d7e21ea03ac00500ea4192135c3f124f10806134955082771dec41c8883046e51342f540098b0e1372002c447088a00149bf88950e5e1b8c11187d7111a4b7409d8005088e11141118e830012161c39b8712801304ec0028447088a4dfc41d82231d06161c44a8009040223e45f4859b06a908060028447088a4dfc11187d7111a08043c287e1085a07164d48728801307a40e283d104d604ec2238445000a4dfc44a872f04463a0c1af80090eea0e8a135c26b088e1114002937f112a1f84216872f044610ac1008785046e25441c582cb0fb50f4609d8005088e11149bf82231d06161c3c4889512ae1cc41af824d20c61cbc34c89d301ee06a41ccc6e309b909ae09d8005088e11149bf82231d061f5c44687e10f122254397842b0dc60eec13581a9039a418c4b4858f12b61c9c36893ce84d7111c222813b000a4dfc100878520ca05e43f0842b0776088c741858704350716135955b04d6107c0e2813b000a111c222937f107617ac1118e830b0e22541cc88bf0a4a270c1d5840a873304ec0028447088a4dfc41d85eb04461f5c44682010f0a1f8444a872f0856419411b842d0dc60eec0a1900129ca22e2135c26b02760014223844526fe20ec2f582231d06161c10087850fc222541e8872f046e10b439886e3062e050c34c88bb09b623440e39189120a1a4c1cc43d182760014223844526fe20ec2f582231d06161c44a89af117e136c292835593a60eac4e1426b800a111c222937f04021e1444a85e1182a047439886990a32133c0fc80a318d2032c11b4201800a088c22384450b5d04ee1358201122204ec4eb800508aa16344f883550eca54441dd83c1134e07644de4209858208221b9c5e1023a475a1aac26b04022444002850312d90806135820113da001409d89d70446111c22287d90fae1f7c44d87310d320d544b68373131617848eb811d210a23521b9c26b06aa25b42228447000a088c3ec87df0ef604ec4eb8237085610b4065831706e6269c12b88d5023605721b9c3bb04d60d544b6813b13ae00141118445088e1f5c44d872f0dc60ef4a7889bc86ab09ac09d89d7000a088c22284470fae226c39786e30b5e1e443ec87df08560d54831824d085a262c1c880f7062e55544de4201800a088c223844504010d56002826b0276275c1118447088a1f643eb85af0fbe226c3c88d12827709ac0028441088e0d54488818706e6235412b89a729c21dfc40e813a86e700141358355122213e413583d1189225b21aac00504d60d543bd94e10a82269a1aac005044614fa00fc471098e519a006c18f03e500161358005128a007c2c38447088a00344b6822506aa27c42c5858d13c624443ec888309b64b5c4de89a707b2065c830424f8ba6093a1aac00504d6007c237891106aa00344b6837308bd11be1358005001a25b44a2801f0b0e0f4444192d7134e0ff412b88d488bf1cdc4eb435584d600141aa891104d60014006896d044a007c2c38447088a0f443ea8883112a4b5c393872f134e1b4437183e30e2d0d56002826b001a25b400f8355134e0dcc4eb8445088e09ac002800d12da08943ea8789128a104c881929b13790dce2228447044a1f543c4906303ea117a1aac441088e062436d854d07a22062127c229098e177462d84590b9a044c08c823b8a6a00b2006c26b000a251411d837313ae003411f9265047a16c44f68413134e11bc25b80d711aa24dc1aa898a801b09ac00289450476007c0bc84ef07e20fec12185b5001a269c0cb8193033624440f9858d049e27c4064814089df05e4135800506e6275c4a2823b001a269c20981970326) (ReplayFast.packedGroup 6 0x2dac22c92d7110641bc126906301ee06a492e85171cf611d4016818f02ee0fe4200832506210c56a138b2507c6065c18a86d10e4e220c446906f103e17ac2f485250b0e2e449f09062862b174c0cb8413048a03849b286491ade1f1c1fc84010d52058c28b831508ea220222bcb9908ae01d2048cc070bd501860309329000d018603a8b4f17321894592931320de20e43c687b10ed21e2483987a70efa04041128621000e07a415e935b05fa0be43da8af10cae174c4e787270e5217ac31986c10d0e1a2c292853f244e1d7406582dd028e00d403080908c4b1884003807517321104578936b26b64fdc2c3877b0f0a1b44448888f0e5e4b5c3718f2716d511062f08d030ba6006492b8441178918860039329172a01d49958b4e8c371cd435e40d581d6035227bcbdd203a10b434686890fbe224439787310ca61afc0994007807601b40038075063e10b43f09073256a1aa439a86b482671a7c432860a800f001c27b803a800f01b403a813326b61df43f09385210a2d62002c005000d18660028ffa84ff001413f4615800a4d42007c005001d184e002874a80170014005460b800a20aa304c005105d181600291c88a7f00143054527800a20b225bc005108d0aee0028748829300143a04133807601b403a873502924e14099414988624e1457d413396b23074597406d807601b4555860500da2aac01d8a8d00ea04cc27a8a7f02024a8c538824d27661e22099c73b00ea2a349518a71156a05240998a7e8293526460b4133956a4a8c5388921250e2a62036c149026600ec15d806c81ab356496390d880db00ec036860500ea03545ac84b7165e0404126850b0f1112de03a80d3096d035639d8075182e03543bd87810f0a41bc3d4888f096e149c29f83d325e61b442fb85f30b5a2d522f9c5a50e39149e60b87810f522c2c29385f2896f1cec49080f10342061c728406d807612dc03646078db61caa25bc07509ea1cec6ae85a515ee022425b85ff865248c225bcac700ea2b5408093130f1a1da43d882bd06360bf40a386990196358c6ac84b721b101b657d806d0bfe181619486038d522e922ffc075158e2b542fed3130f121e9c2fb406d95f61cec03a892100da2b7c0d080f115ee062406b85211ca904ce0a48133007517de18d85f3857a3fda2f3c6dd0dbe06722d6c0d50a4216642d6413380ea2bc40998b2528022e549ad89310ef504ce2f385cf15e2176c1158c730b4a161c0178d0b030e1dfc3c2881d111e1ca434384c725de173422881328bcf2bc4a008b948bcb06bc2dbc187205912de00992c688931fc407791591fcd0526978803b8076112403a8b991572095c1748b788077112401d8075096e052455585e5151a509c2db45e5863a42145ee87df0fc21f9c343889120e6207c87f89290e62149455a869924362ac42e992ef25ae12bc35a88d9153116de9c28ab48a63165455841498a6205222d7c3070fcd14c60a18074829301d4224803b0292509c22bc0fb172905262248b4f007612dc2f080750ad64cac5ca85d3098e05242928b9108b2115c5b592d71106224439886990032475a22bc5d308ae1a1cae193c688af4bbc22b95c304de1de434c921b0a36160c06041498bd6431441d883f0d3241cc3b491d70e5203dc3439263029105b600286bf0dae20b441788310e921bbc298816c8aaf055492e44b7889201d401d84b7155629c42ab90cb1519155e8f09084896f112403a856d096d151e41d826e896f050c5784449896e00ec2248b5d1a4e01d455c8aff04ae2de494b87810f521cdc069831b057a0b843438546896f432c01d4449807601d42ab841b096e112453844b7896e544c54c44b78e6e0f749fb84b726d5155e39b85568adb165c9b545578a3609ba2a3c32f0d79146e41c883b112241cca21873086ab53bc333828b0df900ee03a92fd00762ae45998b9904ae2de41e18a59183a53246d78b8d16ba1a643ef906f049a03dc9ab403b8ada4bf403a855705ce00ec48580ab800a0c7ca198bdd06aa407201dc07525fa155c2a3856d05ce29642cf80ab0bd20c7ca198bdd203a1f7c345906f1122418c39787310ca61a7c28d803a815720e4422906f0fd202aa2cfc31f21fd15b697e855705ce2aac4e7826f000a20e441d889120e615b43984571800a17ac862883910762244839856d8e5e1c9c39486bf0ca618cc4244547964a29fc0a1c31f0a8d04de6f18137026b04d40a187868aaf01d42ab856d15563074546456d8ad615b42a38b4e8adb307408095c326c115ae18f95848aaf2c9453f957d0a8f165c87e4541867e343a29fd31322062d1a295c8630f45149e18d8b0a8a07514438c4435882e0f3c21a42bb8e72497a153c735054d01d615d8a6100ea4bc450b407580ea294c15d8a610a064b6450245038a06142e3be8d0a8a070aec53088950fc21cc421684fb8d3213e618b8ba480eb500403a8a5c89eb173c6284075857629842e7807518a2289a220c0e103f10d5e9e380290ef10aee03a8a270882294c1ab8075144e178415d8319085a2f743ef86870d22224452e87310ba6131c9778699244e1464028801888830aec39b80752a46289a15dca172802297415d8075144e509c51a873714a60c6422044ef82a20c4226dd43b0e610d5e8658a34857701d451385e1142e500452e82230576509c44887ad146a)))) (q (q (ReplayFast.packedGroup 6 0x31c23d847121920a8423883bb0e220aa431d80ef0d8d0aa67dd8dbd0a210a8615882b7009202da09ac8c50ef103be3ff95730ce1031e07786b10d66177409a947b01820aa415180710542417c289866b018e00f42e184cf2aa615f4023814085430f84a3d847108f202dc0239553139a4f3401e413581de1ac435983170bba154409a85130b86133c2be94b702820b1c37b82a0858f16843cc42a19f7a3efc7d785b90fd904d635886b3062e11c409a90c90ffe43fc2888fbb0e2215bc1504135918a04d2077c0ef07e20fe4358851708f650f416380c107c20aa4a2280b6858f03bc21183f10bba1ac428c84cf246a145ca1e9257274e15bc3a2875f0ea504d62f4883b108a41cc3f4842d0de503be358851708f211ec2ee8519099a50f4077947b018200f405b80472aa503be2ee86b10a32133426782c70a2e11ec86485cb246a39eca1e87050d660c5c09a841520ee03bc0b982a10def18ec3ff8a4f2362295a150cfbd1ed23efc7e08f8f1e2644ac62741738e0e1c442bf40efa31e434c077823e826b11ec8648551081a48240b993a7026a1bdc3a54135834204d43a082a08fff148c292867116de54f45c147f1a1921fc415747f793f20c2c51547f58096119a3f8d0c924251fbe50e94e1141119ae37a866a8fdb18ac8d643478a660d1a37dc4b1118101a60e98068868f1bec1a3471d8e3a1fae25a84bd009645223f2c07b00e20ada3ebc78920de1f3e3be90731072470a3e1d0c922ae16023dcc59515111ede96390d08f670a540ed91e48e0b1724a34802e8afb1614382857c8f4711dc25e472ba1621caa3d0c4a7093638d23cfc89523b2226a3cec26f0f3742fc6854799896a012c25e4797845a058a07ac33f0df210741e681e720020df498f80f48f2316cc8994777833a11e490c4775838e4dcc106864088b748ac22d477388e24e823b5c69929790a860d08fbb1dc6165415047538a221d4a3aed4e9107504d629281350eb9096e2d0825a8ebf1d7c2928f788ebf1d7c291956b15ea2abc5b7831d270d1d7e2f590ff10760c743be8a8915a24a5c59c425b8bba11c412d801e826b1d7ca8991e1162204d4216475f95b61974561475d95da544c5b3475ba10a55aa37bc1a101da3b8c37b851f14a118ee292851f0c7516e67d78fbd090a124c7d0804b1c31116e23885dd08b6050409185b88eb341bc4488757849a329439847558b2e29ea3a9c1a11dca3eec29282a08e97284ca898a3c8e93331c3a4848519b11d267d9849f1c2d08b611693ae8e8b068446280ed1dc91d067e38ee31ed23c4c38587111f7a3f0c3b98f8e8e7b280ca238a488c7718ec501472d87c21c6238bd1e90b091c4e0ed81d300591c0e41c941110891bde46285e905fe1de441c883b108a194c83987e9085a1c0c9e387270dee0c5c1b590fb070a19dc31986bf07761bbca9b887311661812381c8c50bd243ec38988450fd21c0a389c74d14711c0ea2383bd13f51bf62ca8a2283b30f340ec46f7a5ae2872379d2d714751b362d98f2a8d931a643bc46c7947a280431b8a468bdb300c2f646ab8006516a351d3591236235c824467d82ae14d480882ae8cf711e437a85808ce717b43b5814c8ce3149499645b58b6a0322337c6e305fd19b680885848cd311c425e46679cfa0aba332c89b0c99198e448864c83cf07340f3465da5ae100e441888d111e41bc40f87e90805196637c81cd12dd190e0e5864284971774157824b0af5014e32987270e521afc029465591221cbc83790630e4e1ca421586bf0c66326c0054651a5ae2da2239c6530e521c9ca2386890da611ca327c5df084241dc87c81d102a919362d083aa8c9711ec2c046478a3e4332321c1c1005919062d18bda8c77292431b8a3e8c731b6c0bc8337077a4af231bc3bf0fc900360e383eb001a5102318c753262515ae267820a8707007423e4355835e2e221a9c7a7057a0d4ca9441bb837604f61c1800e80c30f347ac400780c20c5c0038075027a466418b856b0b4e1cd41f58355247e1c7436f81510d750d561f5923f0e3a0d5438d462798661cba146c28d013a548209ec00700c204f4312c317255904d66fe8135046d04f6313806100ea189418f813c8c5f504ca6b413d85ce0c5c5cc89cf164a15c409e824d29b21e22316c83b24aa2112313d0cb0c4901660de818f00b11896030856b00e9116620d873725fd018603092d9000d0186030845905ce18945ee901d085a1f7c44886330e5e1cc435f86530cee1a7c43188670c0a20c41308965072e1bba312d0cb08b111ce239869e88b31164030807504ae2de430accaf08591166030800700ea116480e842d0fbe41bc31286150c4e188230ad1e1158d116603a84590c4e2f7480e8633085a1f9c40f87df11221104a50892921fe1cbc3988b7517122d644f385250d360ef419b861519c20252313d01d0da210b43f3881f0fbe2244779892921fe1cbc29286e307c64f3c5cd4625a62626040554459a03a444422c86db15bd116621687df1122407436890ff0e5e1494371845915ed188636d8b1487cb1c2c1104315a15a4b5a030c00700c20f9418a44758fa6182222bc2bb0c110c565cc8061000e01d422b89cf05ce15c42928b91062a2bc49fb935b0da21dec44895130e5e2dac371845987c64f3a18ac2e7284e2c944e785710d52131c2928b91062a) (q (ReplayFast.packedGroup 6 0x26c089823a802712cc2cb8031082a004c17784b3018a17a442287e91b5e1d6c9bb873d058e511c5b144b3802600c4062841505de2abc2928a032ab60b1c55084b3152d004e0628415096a135427183bb0026144c2cd81fb03ea2bd48168b288a2717a441d877d1a162b4c6d38ac489cb07b46df401388e2168425e87eb0e321c7437c80b30025138e2d7842a89ab031420a84b526ee0bbc26a83c11706166c16a44d585de031420a84b508561f9c40f84d515ea166c2f444d5818a1d9425ac415018a2a2c53784aba3c25702100c01504011056268841486e30dc435544a987d6430a146c325051911fe192860288e71cd42f940638b9e018a235c58d12010d9e257836688b7107433a4283883a0a0a223c6330c31105601880c5082a111c22d851f0aa2103458380090b2e09bc839877905fe21143f4847288b7147c5448a7b044a00246908da70e4e1ca426a853b0fa90ea635286f508f20ea2223c4150062148c28f80c5088e116c2068a3088b7147c08e8c79081a55dc5a14457863243f2223c51f081a2a2220ac0310a46168417784150b4211c425e864d1136207c2f480b32b7d1056326844706e90d5e44883aa85ab43f418b8356818f031c9c640c580620b5433884150bba115c5548b2314a22e3c2cd82ff0ef200249b0935f21121b8c34c877d20e603dc0d48b7d26aa146460d8d0b099a133c57786510826082c1e680c52599115e20a803105aa147c590842fa746002644a878910761cbc3989063049a17a43718699035203dc004441580620b543388415155229445c7859b0bd220ec3be90731a162bbc1638650882b00c416a851f154e147c3388a4f082a2bb41638580882b14f42a342d588fe00c42a8847105aa168417784150b4211c42178a79097a303c1258799029e16cc29a886e885f2aa429189fe85ab11c423f855105aa168420ac4bd096a1fd431485971f6256a42358fc885df11c422d42d594d61e7c32642bb844a440c0d78337077e1e243c594310f6a1f2415d41ab830a40b20b9c5dd0e2d053623885dd20de2244126906301ee06a4a1e91e90d32514c2c240538bbe11c42d08515085e5342018c0530aa200c40a682d502e6229c86286530bd620e48379103107641cc2a881ab12fe1ca439386770dae1afc30c8ea28357229c86286530bd620e48379063035621143f48daf220620ec83982250aa21ca439386890d1a1afc3778873067a181413087d085ab29d486287870bd620e441d884520de41cc3f4906300ca19520b9c091161105360a68031806217ac41d9073218a1a6487f8729062e5162018c0310aa217ac41c883b107e41bc40490731002431445386990d3a1b8c20a82250f0e418c88180f7035205cc203921d08d2396426e84c10b0e1f5432885810d861bbc418885908a612a462784e282e7105431882ef0bd620e48379063035243143c380f706d6229c3718699006251ec2ee921d08f6147473d8e5909ba067c3858173099e0b5413c87c6882b014c0488b2282d706740cf4031882a00c2081c8450fd25702018c053155223d453c85dd218a229c11285eb0f0e1a6434d869d107220ec41f80f7020a040ca1e906f1012200473d85171cb22a9c8318d3108d213042c387d502d61b0c22984e309ca12ac25480310c56115a177c09114a1075e554910316f904d60e881d704d1014e2a8813505de15f42898385218a229c2f5882900a515f609a841598725702177c135023a31e4177857d012210545a2457d81222a2a28ec33120750bbe09a811d18f20bba09ac14d0a3a17ac41d907301221c9c52886db026a07645b4456f81222aa228ec11d18f2305475081d7016e431417b8f6885ab0b540488aee8a2704d451689f9082b0f046de42efa18a43fc34c82ef05e2145c8648ec4881b0c648d8439ba80229921a4d39714c90b1e2ef8381058e038c06e810f0282094a163c5df07020aa43088141021e04ba15dc2f507350aa6209819b047904d62cf8135063605360488b4c826b167c09a88a7218a17ac41c88910c9a0a8404885eb107e1da441d90730dce194c2a889c7169a2e3c34d87270e520224319814b029a182405c80ff01a20aec19c816c85432aa49958a86826b2df49958b40825f41dc1fd85b51789031e01494c8818b51ec36f803c816f432486a86a50a2d004e0638013016e168423884b5018a15bc33d91a712810316238845b28f652dc062943d01df09d40ce40b78026177405b812f018230bca318134816f004c06380b7025203bc75c95ca816f04bc00980c70bba02dc09ad1e90af902de06085dd03ae03bc05b8def00920a948aa8eb706fe147438591de825f031c00990c908f603be1f082a08027031c16380130b4212f422d84b51a6a0314a5b80710ade1f0c15840c58b42177428a88cf05525142009c02f058e031c2ee813501de4fc4aa78013296e108c2be856f0b66171c1a4886f082a103406287e5025d03be09a812901de031c16385dd0a260aa435c90b3054103be09a8129018e3ae40778711054103be09a80c71d7204a415083bb01dd04d616385b9018e177428b91e90d3215f461788cb026916e692b81d70bba41dc16380c70a2a145c15486a505320a8222dc5a108b612f22c0c30b16cd15be38387110b010aa6383871123bd03be07788c5026a1fdc7bf82ef1ed503be07782a8858f) (ReplayFast.packedGroup 6 0x20e4448859102e206bc39b80ab251a2b9c39383d30da20dc6337871481574a5c9468b6301564d6c20a41af835e2bba193c23b02e2004c5ca801302e22bec193929706de2dd2193c7370f0a223c0038333256a1af211dc23b02e22fa41aa8839107641bc448877d064e3064591840f088a4a3458e432798da0c9a1aacc19158908ee009817115f62e540098171165e0dc439b833304762dd42aa840f07ba2f0c5c483f927da440a11dd297030a1dec816823b06a915f61e1842686271dec189877e8ad7082c1224555866630da21bc11d182a48d428b92711df60204105417d83661bb40be4313903a088c18942e3881e4a6a021c0432a4e1a5a119c40f086e0df4136817904661e043d482e28a831b6ca9545278f1e226ca5f44e585821352259c7470a4d05c61048170895f164416a42098b2e0b5200bc3d7064a0a2c01b8017187a0824a7c444787da54a20d1d1612a0e068a222c3cd0a810b8618b82e0886b1bb496a417182e20dc42c88bfc86e3004c003414982921d82196c32d08690c4635286ba83eb0cac2224171802610cc2f1889317f9031e04d815a81570ccca794029895e145a009c1f5096a00a4554890300260b9c055802903ea12d455480c71542004c1958da114fa1c0ca0985e90e524b5c2ca8687152e2abca3d86b90d320544a6483bb016640920aac12128260e5c0b8872882431f7c1af842c818f07d425a80291552240c00982e7096602ae0558a02805307d40148121018e165c87e90fb0782049a063c12100261be435484e307760c941a2402982aa004c19581f5024200a4063947b023e1774354819f0a324d542b5955284f31afc2238ea2818f031c1e1857c82ab004c19581f5024200a40eb85970aaa05520ebc6f9083a08a420983cd05060cfca3d80610f6644c401e81d303be52c413c802d06f60b041b841559b422c4c2c0826e824f0c7c524412183ae12d40fa84e514a2004c090926d0ce1048625a81f50026075c01485eb218a20ec34c90730e4e1b44328838106220484093815504160f8481741d7896a07d459181d7002607d425a86f90b0a2c8a272c4b503ea004c272801303ea12d42da81d783ae41bc41c826e8b6b1be42c2c59706164d7c2c28b6889cb3684591402989ca00a40fa85b5028628522dac1f50052139400981ef2196444451244e5896a00a40fa801314a22bbc9ad877d2196002459141ef83de17a487d84e526bd06be94b8b688053004c0fa84b50052046c63c832b035e16e42da8ae68b7309bc41d88450efa1fa4832842b085a07ec4d493c68afb0f045b141af8f3a2bba014c4b300260cac0fa80290afa06bc0f78b1d0b6b0f0406341af8f3617a2014c4b300260cac0fa84b51646075c5be8789035e41cca1880290e5116160d480608b0320e46d588448afb2b1452c8ae68adf0cac91944b58e6e12d220aca15252e28fa193cac5252e2c4a188c3e1064a1084188937b0802424412c41f58026432c0fa424b8166056a0fac1f5082a092c53c8327270a27da193c1f5082a004c19380908497004c20a81f5049627dc194852326d2111453143278a3e0c9c53d44b58bfe004a20ac4b503ea15bc28f84148adf15442f590c50f0e20e441d884520de41cc3f4906300ca19542b744b5849612d22a3c737067114ee19286a72985147607681a11ca1144e190843483eb07d425a44d5883a44da19cc32b246107d600981f509aa17ac28f85e90d520ce43aa44d5907641cc009832b29ad07d6125801303ea09bc41c88910e5e1b8c398869920de093407b9063035213742c382d483eb301c2f4811f0d5250f428841ef89aa07bc215877b03ea21c226ad06503de07ec21544b38026106608f94f68497004c391824a8673047ca1e4327823e1aa4a1e41ab835e06aa125c013064e106408f86a926f603ce0ae815f008a03ca07fc70501fd0926059816082db03dc124402b8b2a00aa07fc5dd08e251a4a1e91530b8603dcaa3866c81a34e5c06d833a819b1a449cb80db0ef61e0480487d10f524a22037c6e31ad5004e25980cd1516004c03780d116120dbc1858b3a81a310442cb9089260a2d12037c0130e6e12cc12580cd146603c40378ad2819b12cc12580cd1406004c0688a6f082203fc6668a7c81ff18c498985250f1e199455740d1a6b64dac9b4877b0b0e149444883ab155d033626a824b0966004c2cb8513082215442f488391122193466685e9107641cc3bc869d0d3640e417f895f16520c6c39386d3278e14940448633088e14fc339814b10e6033406880ff0dde05b419c86128a271cdc2cb88c70aa20bfc2f48779278e20e441d869b0d3a41bc839872706161b4c2238a3f10e60f743778dd12206289226ac0130e6e135418d832f1f111356259824b0f3a2852259c4b3096b024429191010d22220c9e388910b0e0eac46244b38026024428f8c49082b4404348888320e64f1c44880090c9a1d52183cbe50d71092e21980128477105c1e994fd07e649e2062c09902bd01f62cb87b88063224483785dd26ba418c39785c300f9004e06284150026165c2a885e90ef20bfc41d88450ca641cc3f490fd0e4e1ca4a2386330d7e19dc37788730c0a0c644bf40138062004c0628415151629f455785951b4d00c62d0803107560c1c44d4031882a004c2d08471018a2a2c53e8c1d097a0dd41258a030f32))) (q (ReplayFast.packedGroup 6 0x1cec38e8a2a8e7716bc383873d0e76178c01d831f0b3e10b487e85250fbe161c1ab8b388e7b178c0ec803b0e7716446e5471d83b212bc01d47078e0e178c38e8a8513fa0c7487f90fd0a4a148c54f873d15411c7638385af028628b22d7c5af2b811c1e38385e30e761c744fc85c1125217a42f58a8b0a4a2a2439ec25b0b1200ea375d38d08561f74a6486330fbe19dc448872f0d7e1bac099471d87821c74a23473b8e0e1cb63968319203a43f43688587077657043ef889120361cba396c42b0e3b1f743ef87e70da2224440f87178e5e17a437185870e59139e2e985df098e055c91384e70a291c1e2f1870714722cd4548831d210a02ac3f3881f17d200ec12d8b610b3643f2383c71707822a0c4fd90850fbe1f9c448881f0e0d1c5e21587df0fce224440f826f0e0f178c4fd928d12520c7c87f803b152e149437bc25b15291bd655286ed15710e860dc86ed07411bbe073815c8dcf04849c69503051d1b5e34880db22fa4402363c2250e62278444a82cd0f6917ce0df950682b34b442f981588d8713042288c2c8c37174c30d42dfa61e0d4471382de814f1254053407b80f6145a0bbc3f302ed125624a87a1078d125624a84a1094638e2355ce45197a123c71e40a79c6e390a04dc0a7013600b20bec17d104e52fa0a4c36508a616643e0880f0a9d04260338149021115562aa8dae8d4f555c01e410fa6e60794087468d814607e206cc2bd2b821f7c1cb87df0fc241bc3be824d20c608dc832806501b2033c0c04689912a1e24478468586561aa46a4467586621af2339cd35057119be83788910cdb17743ab466b823a094232ac11f0c7702cc0af462b815e4232314c3d90b85186e1278d2a86ab4a7444c41bb86aa57020c0c1810375093e07384c7049e30c230cc2bd2b82459c16f4613970e06e45cf4611865602bc9ca46098662180e05783688bff09b497345f9866202bca9045f3823200b22e5c3172a6d171e19b83bd2299170e0e6945486c70ef41b145b9812e00b22c2c191033200b229bc1a928ad147606d8af284c7098413187d088e717e403ccc15023a01e491a924d21d90b2634882c922010d261988248864f51b488042c9a302222a143c7cd078908ce16487da819b0f5c1a240c582320312021c043050e11fc29b80cd1516280c95180f114de034c9d98789262629f41b781a129fe2a5a066c537254603c419380cd0466299453a869106de402436d8a82846708cc18d832f1cc108ce4fb836f0a390336193873b019a0d2453289f90d221e04804880d0da24a1c2758a8315120f7423940cd864e089415e85fd13ea1a4411b9009019a1dec36889fb07ce0cbc3e883350465149e293913c80431b6c010439b8ef61df41b5942880870a1c23f80428577569c35e40d188263bec0c982690485010e143804301a22aa45458a0325e2412a068c0d1150e4e144fc40d1881a558a021c28700862aa454583190e6a0cc47c44043850e0aec39a843107360aec39a84310d220af42068a6b250e034454983170c360f84aad804285771cd415d94012602299215dc7350d220af42068a79044a4bc4535939701b60344066877b20122a4c83788910da209341f082f129050a1e15d94fb05760a1c54085851536095c6248a068b0b0a1c5408a8f057a0aec55b8d2714e6088c0664287951e0aec55b82871536095c6718a06850f089415e8287154a0cdc3ed888f0db64bca143c225057a03345398737082e0a1c2fe8a06857716e4552858505ce2ab455b85c30b8e2a6c12b8a0722020aec44145c7a20242545d445c38b722a945568ab71bf62a022dcc585002e2a042c28aad156e1a448808bdd11060c5c2dac3d72a6d161655b8aad081a2a3a2c0c0f7182115561b587de812b0c641de833701290aee44882ba893b487c397446d864630f221ac11d02b90f1e826905b093a39121aac3970fbd0c9e06b80db13e90aee6d08327251a0aec552432795724a0c54642bba5062a12155c18703122b720ffc591055507d694681b3086902ae0558171002607d425781fe85130c7c34241ff8b2e43f487d831907822d6400b8b8883eb07d40b88013095e2cbc52c8b89079a165c2f490fd1b4e20e418b953716b107d60b8801303fe07d42c88be905fe211437687e91b5e2d8c00b95c1167507d6009817103e907fe0fa8c1917d22c4c42287e91b5d07d600389e716ea04c41e18daf051243eca6487df0fce19dc2cd8891103e1f7439785eb0db21b5432984b71ce902ae05581f5082605c400982bb0b222fa460c883910762244839928d064e0dbc4e38b7d079a107c39393c70da218cc369868b259a05e42c8852f17d220ec40d8549107a021c41c882305fe1b8c37490010c1206a43fd891908da07fa193c01316462c7417f87270dc61b446bd83c71f02327a15dc00719c62e520fac171002607d45f4883911224a3460c82bb16fa349c58e42bb97d220ec83985650ca107d60038b9516ea0ccc20881f50e6e4b4c5ac873f17120aec59740ab815605c4009879d15f60d542c88be905fe211437687e915ce005cae08ad2847743f42f493c710761df44d440ab864e2fa441d90730efa20e444888450b2208ec0b880ab06960dbc4e38aef251a088c83282370e521c9c0bd863305a61a2c20ac2ff0fb61b9437484b2835f034c52440ab864e2fa441d90730efa) (q (ReplayFast.packedGroup 6 0x489c07b879301960b740a3803504b9009e2638a9304b62d9c288802f011214943bc85cd02961a6407b8e7a803b0074304801d015202e400e802707c6088c05c8145057a06640608775000e17848458a45251a225483987b50e4e0cd4368810b009205bc1f8837d0322081c0f941998eea001c2f0819914a24404441908b11224a3452241998eea001c2c48775000e0af42f083e30446422c52286ed251a225444b87b50e9e14bc621855f03520e241c9846904a640ac75c9218828b05140608085016a06620a2d35b0ed605120ccd35b01a64da418d877b0ece19c444880f70e0e1cc20a2c2bd06364b7c5ef4027804e02a620d931d07b616fc0cc863501520f92037c6d107a1009e0378a1107c6566415e802715c61dd4578928d0dda225444b90730e9e1c9c36881450c6a05ba0a2c77515e20f8c1fc83f1188606a498f837d032207ca013c33f26ea009c61a80f70dc609f4397907b05f101be77983e3032e3bec2d8908b07a24c5c2f38408803b02e4037801d1892051453580ad15520b1c20a4145815607440568af10b2214bc0fa814515c507462ef80ab099204741b98f150d6211ec60a815d03a2099a00ec0b900de0dbc25a8a6b13fe0a849b281dd003a17840f9801913dd12d61b780ab0a324d9425a80070b2202ac3bc869926ca0064a5245198156284428c825b2b322bb428880890a4a1de42f6859b8d320a1228cc5e115e216440ff8be905fe1de457188390dc61a641e688231e4648640d48469123112d6a3d838102af177c0ab43e987d212d2271d58b26dd0fa62e9926b07d2090a264c11d0bc2475c352947b027e19d21fdc5c9099101be03780b907f6004c0558c4915521056555955b064e2a721fdc06f01720dbc2f183730d321de4449810f84b61442037c0b9021e02ac0378219a802280a037d36b0b0e0a849ad877b11221cbc1ee806e821f043c003858903f70af411185e90ef20bfc9e388391076211434d86ed0d1e1f443be885d082a059c832410f8172096c0ec81fb021e4dac3ce89fc83f7178412d82bd0446043c3bc82ff0bd24f1c34c88391076475c3d687d10efa03dc1ca89a905f1043e1b78510820714949b440b9821e02e40fd8103043204bc5654219821e02e410c94011675086608182fd03f702e40878103150602ac0fd808b159507ee08180b9021e2a0c05581fb04031a641b9412f823a17846268c1507e206f40e18269040204bc0fe40b98206182405c41cf989a0fec60a8c6925a21a3205cc10f020602e400980ab152e2a64aad8327152102e605c810f0206073c045811d0bc2475c5338adf0d3224ca0e7c5df0116047462d91d714ce2b6c34c859b0ef102e608781030172004c0558a97153204742f082230a3102e60878103017204742f091d70d3207ec3bc8589153102e62ef81030262091c08e91d70d3202e20e2c77d20e60712087c2190206073c304810f01562a2c546910111062244aad928d1509043e0878012839f040c17e8103015a08640e78a65015a138c2578ad489c702b40ec8acd0782138a0e7c219020616bc0e744b18b2e17120e7c11d294a1a6438b4145823a529435085e70bc23c5420f833f079a19ac30f81cf03aa099c0a287190e2a12c4060414582a64fbc0a247178ef207ec2e2c589151916be10c8103023a529462d869900fa1de226fc319296910de34c907e873f22d45ee84df21fd0bf6aaf811d0bc230540de81c3073d043e2d1810e8433040c30482fc821f043c0cc810f038e028c10c439f9e2a099c8eb839f24990bf608182fd0b5e1a64163955b086d0bf608182fd0b8a02ac2068a6e8b8b0474a5286990b5f1714ae0410987c20cc413a894081730c6415e95c1281a1f7c3f087ad0b5e1df48bc8237017200e408447078d32529217ec131023a0bf228cc13b11221cc439786990a3213042a9c7d90aa60b520fdc77929921cc40fd90368b8b4aec3ef42fd8bc2088c1238319057a30fcae0940d0fbe1f843d6877d046e00e406785af02121a64a528519002602ac55a84c121fa4ccc2a987d882130bec17e825f021116be11181670fa110261f1923522a646748ac90c920e90f466b7941f0811040e1e881030b5e28ac9c28b3b2222110456545af8e0e0f8c2d780070b8a1cbc94686e3004e28b22e2c895112241cc090910114163bcc51945af838e168c1d98a0b2802048451988910e621cbc34c86e323121b342e285ae8e0f0f8c33ec31f0c9b40745ee842d21fe1b4431987df0a4a2244398872f0cee1b8c32986bf0d3e4f3c431897b0c090f4608183d10e5a57042068a3f0882478450645c184b6001a1e8c5c107a242143f3881f0fbe224418e8103088252844948b630e6243f487f928d0d32161c292800716de071c3b943d1a10a1f843be87df11220c74081935b203a43fc39786d10a4a1b8c1e88ada8b83040c2e08007210a1f9c40f91928b830c740e385a3076642143ef87e111221df4398872f0d321b8c8c486cd0b8a43fc32685af26b63aea2d7d47b0b46071c1f1822b0cf6529409f820d0cfa5404913428581ee52920abc15709ce475c78a86950509040e38385af0bc6040c54189f903b200ec2e0919282071c5c4fd81030bc6076438e47178bc60c7484287df0fce224440f8717125243fc54b8525152a096c38ed19300751c5e80e86d10e2d16be38385e30b5e) (ReplayFast.packedGroup 6 0x8a420985d30bba096c263802f0b9a08b412783e30b46065c13882450ae60e4a127c5dd0ba614449b08d8f04aa03dc9904235807600741278007164a0c642168bdd203a1f843f386870efa207c03f8235158d093e00e803b06e2096c12782d52b8216548f08ac286fb16543aa424f84b600bc26385dd0452104c2e9824f045a55c421687e7103e17a42c386fd06fa0f8c0cb8271048a15dc1c9c4432af63c521bec7550a4a43fa1b8d47b0bba096c0178b210b2a17a43bc883b0d321df4839921908f204fc1b88ac10f3a08dc832872714f2032c0bc86d107c64b9427e4371898e17742e9824f2a290cd6127807f0e3e1c1434a819c85bb45dc83142cb8ee21f42150c0cb09bd09e61c89040813b027410e427183ca104c2e99365032e091407084430c86192a12ec0af040d093e209861a840f220c446906f0ea2418c29b906483bb168c0ee41b581562aaa0d2c5dd2641051e2ac85e88077060401d81a5166e06d40c08147167a25c400e81991601051e0c081a5166e00ec0a381b5a50228aa0a3c18112e203ec2b88147167506960c0801d160200ec0f482070076168c00e8181160206d4565812120de418c0d4813714564784216842b062e0eec97380af0bf21a4c10e84d3034a1c6437c87c2836b060400e8b01007607a40da8207836e2cf20dac1810076168c0da8b3b270a0244515851f167207760588668836b06042e981b5145655e466983f7049d06d60c0831f028e43fa024c77d0091060601d9329030106462ca8c268303064401d81b5030207741034209832e4c5c2de89c4840f00ec1f181e9036e07d42c3859516aa02c41828ad50f3e1cbc37181f381821c6a0dbc2250b12464c87e90fb26be20e441d81b9036e41cc1e287270e521f3436982cd089907762d183fd02de168c2a881e903ea16540f9812103ba113a0f9c1f315a1060601d8191036a07a410380070b12464c87d93c705fe1de438186e90cee1a7c0c083c4840f06d42d1855107c607a40fa85950cfa28c41038a0b0f3e0eaa103c1e90aa207d42ca83e30cfa28c42d18197040e28b40e69504840f07a42a881f50b2a0f8c6fd94130e4e1ca436886871ade0cd41038317282a1b1a103c64d1462096c51941f58bd24d849af93c705fe1de441d870300ca1a3c839800b0da61c9a0dac977044a06d45a78589232614bc9e382ff26c220e43ec86910d1e1a2c37286e9017a11d20dac1b50b460ff40b78acf168207442ca8b4b03e702c4a6081dda19217e20e8d3c70bd220e441d83970efa0b4c11b41b592ee28bc07d8b4d0ae214945a5825b000e066607d82250b1214bc9e382ff26c23a0c347868b0dca1ba407c84748323007401d83e3160a066400e8949007607a40c88b0b0b124f1c17f90fb0d1e1a2c37286e90dda181414341918b460ff40b78abb1606088c3cf91e102421cbc215842d071606420cccb05143655f432641918fa20b34165887c830321843e5416f87c6168c37c81cd015e51d4973414b8b460ff204dd06f1936418c126828f17ae06d404d40b9829a1f7a024c237019e419401c818080770124541801d160200ec60c8b3c8077012405c8a830156052c97d803a8297012454180ab12e228ac2b881478a4a096c59c40b980922cdc1048a828093012400e80b914ea1cdc2078147151a517494d8a84828f1cdc1ee840f0026051c97d833314ca2f0c1fc8d0f0011051e00988e313f215c412d8525151102e605c8048821719bc41c40b98b2e09bc41d90730e4e1b4439b83dd06e1026e01c8004809300740248a870216026c54380b9021729d447185e926c243f441c883b112241cc39487270c661cbc3bc86bf0ca619dc302852a8137004c2584049803a026c1048048813702ac04d80b98962096c03e409b817202ac2f4883b20e6104c085935f03524d8407b8c190ba64d940a3833f079a1ca439390fd0d0e1b4418b864906f6052c07391bd09fe056c32284650996026a0a5c3cd0ba6001c6c791e5052209520a3c5e9107641cc8448c1912ea051617f87790e521c9c329868b04f1042e60c8597169e009e01387788173165c16a8b0481531a1c03f4027a9764d8200ec0270c1202e400e802701524ca459b40a9815228bc0858b4d028a0d6c5674145945e042c5a685230766001c2c49340821702a47798a2f159e4da49b585251696162412d8b4e804f009c6248027003a02e459b8a87015602b4024c79d159d009e00e802706de2a0c055801900771e745654027803a02e459b8a87015628bc54385e3004e00ec2c881ff17d22d0441d881b20e60f3419f841f04564dac39393c7159e1b4434384130ba6192496683fb02f214bc2a484510a02138c2214027945e096c288936b278e2b3c34393650702139a00ec0271892012400e80b9004e042c5b4955f16d6313420f832716bd042e17e80268093009c6248027003a02e454980ab1526022c3ce8ad8804f0124013801d01724ca451d4049804e4ca400e80b906360af4024917f16d1012600e80b9004e110456c935b26d21df4292883b16ce096c8c98b6a803317842088271003252b2013c0b9003a009c1f380b9003a4c8c0134035856200cca65402794762a4c013856d15b1009e54980ab0bc20c6c15e89910456174c0138b6b0b222fa43bc82ff278e20ec41f86990d361a7437286870d1e1e9c3b494a5096e))))) (q (q (q (ReplayFast.packedGroup 6 0x283c6fd825b1429087626c806114222bc40ee8aec840b045c10241df851a4b9c139802c82a7077c0a94205a8020d2c03083e3044a161c0f485890b2a1e7c3eb91e1045e08740909063085a10ac126806504ba081210ec4d9043a2e443368b8e843b0cac26c83e30162530413c8b9520c61bfc06481a90106161410e427981625304894832b07c6079423b834101924e0c016422fa3c21f5ca0084d9069601841f1822503d201d4117812120c610b4215824d035201941028925043508be528825b149d081639387290da60b341654117822e08142f488450fd220ec839883920de04c49b5943309b244044958aef049a066435484c701ee39640034205840a045c26c8131032603ec1178235a8661f7c2ee859f0a4a1d640a68af4845f2bbc2ca825b15d9081608b935b0efa20ec09891930012001a08bc4d9022e432c1028ac1270a16242ca8ac5158e096c561420582624d6c3be85890b2a1f84003943301f6079e590825b1645051637c81e6822f432c9b584d91b962b02087d063000a0932063c22f09c9028619284ee80c30d2c1bf84d90142004c1e880ab0bc60184449810f0792004c08782790b1237ec551406186960dfc26c80a100260f4405585e9107220ec448907307b64d7c39781a90dc601841d98703089d0286102834b06fe05140508117046a031c2c48530846b081405081938b12001a08bc34b06fe136410285e30142224c1e88145021e0f2408b41538e32054c9194117821e162453881551545043e2c48a7e81430d2c1bf84d9040a161c08780a10a223bc40c981d726ca08d40a2859505ce23ec54f81ff14020324073802d022e02642f741ffa86642a437540a1882a11dc05084bc818f0cac063410f846a0d2c1bf82050b0e07fc0a284d9021e096c2ca8a9f02aa29b211ac20507a202e2102c34b06fe0f4426c8235028a134410285e9107641cc41c906f06960dfc17f90630dc606a403083b30e521c9c381863315460a0e11285e9107241bc41d877905fe0934831885d0cee194c372855b0c163a0c05e84c4846b05141a5837f09b20f44013820585aa29e2063c0c91de2039c1058117018d05162cb814483ff0f340ef9236828b07fc11285e92112306441d907310ba05120ffc4b1046a17a441d90730e4e1b4416a83d11de2104c11485e91072208c1a5837f03fe2c6420e833f079a075c1418b250582082c14a92e100d606a46e641ff87a23bc40bc85e9107a021c1a5837f070a07fc17f8205010a116c06480e7065612cc0ad445b810a288420a8089164216843d14235896217a441d877d07a208d42f488450fd220ec839877d07a20d2c1bf90fd05fe1ca4a2386e31352116c55f44b3822e082a258c34b09b20dfa102d2c1040912ae32990730e4e1afc234d0730e521c9c42e87d10c6619dc25944578d52007a13cc0ab002609e406c43b387662aaa226c44d14d907fe0ff8b24889f440455043dba20229f219dc3db1569037e19d823681930b0408884cb01be0322226c11f18b510562e98d8f04a910262ee84c70f2d0a0e19f84d500060dea0efc2830dbe1b740ef82c3027e054480143fd891a41621fdc6b91dfe12f21fbc13f0d710f9689881de87bb0294a1b41f79dde07dc71243dba80229c21e8c34b21960dfe97e837e878b16246d3437f80760dfc024858908ad0dfe01d837f003a29e402485510bc6224c2a885e926be4d8481c8839037203dc4ff8a9d079a1de402e86990a2e220419880b30183030435d43b3a8ba2a721bfc049003a12bc60c8be9107641cc39486870e4e1b4440d859101561e742978ac10826174c0ff83cd259a05e484b92ee84f3517455041ff83fe2c6211acd0b1581081e839800881c7057c0ae809704cd03760f28197262e037407182690c86025c10b41bba8f61aec0ce86950d7905c626385dd2432300423c816f827e489a051c0a30b71012697e80488173096c1be40498076007402480b902de103400e803b009202e40b78007165e05c42558afa82e303641f1820903762e220b7cb25172a05bc1f1817128022bc20b8c00704122dfc15e9101072e220a0b7c171155503660558ab48173012401d801d01b2103405c40d9817210bc009820702962b0415e85ff0dad02e613c801306fe02e406c816f1b4e08d41cd800920ca41cca27423595ce06ee15e81ba81b3036405cc013029608d460e95870b2a10b405c8a5686ff09e41bf84ab15890dfe0098279029655f421690fd0b2a1f7c3318b2884f3004c2d183e31646093c0a5816f15de2df4004877d20e6419439381790da20dfc8d3879f0fae150c2a2872f04f2418a127ca51262618c43c786650ce1036600981e9183a285446380d8846b40e4ac390fc840f4cac5104049807608d41278049000e0dc46d383b307c6161c1e280af0182081ca4e8726878b0ecc1f185951a421c9c57b86d1016203047fe43b39a420e6c39388170727165c538437180fe1a1c0f9c31917b901261b88af1139e001c3ce879f15560f8c3eb824d20c6041439786e30092161c2ca8b91016207ca024c79d0bd20744024883a86e3001c2f18ef311263f3403f42718ba601fc07387b6849f00ec11a824f0bba1d643ef95c0849f00ec11a824f0bba096c138802706e205bc2ca8aed16f6002415e83970f9d0dc62ca8aed149e4ecc00442718a2217a43ac8838849f) (ReplayFast.packedGroup 6 0x454507409b830201240468a0928661f84839836c811b001404d80f7049a1e3c44d906f0fbe1e24839808c822b1cc434c830c813700140c08049157a03dc08f8abb06320af40fc907f0b12165434c8ac7003e2b0a04ac33103f64d1a002d1f7000a025404d80f1022a034c9b48e4f0ce202d4ad24115a802294204dc181000a02548fb809b022a4d6c9b5877b0efa41bc4488193801204140034115a3ee001404a80492a2628ea04dca2126d64da42928b2118b6064a04ac00523ee284404a80fb15dd02560c080051582012456c91f7142202545679599057a4c4c0808bd907de1e2475786b30d620cdc3d391d715c64b2c1ea80cb07da3a6a04ac6a911fa001ca2e935715c5001608a911123ee09840ca8115009209ac0028317012a026c11b9397035e1154ac3426ba80228fa130c195022a47dc024826129c2026e3bd877d20de224441d800920c61cbc04d85e884c308d418c803b0d5223f49ab807528ba28e211ad0fd085a1f7c83788910eb2418c39785dd0137156403a4005844643f4a06842d013600120cac11523ee06040248a1d046a0654ab84235831a503208ad1f7030209ac08a80f103160c7c612823483172b14ad085231cd1045613591f7142a012450681811412062c28f8a130b520dd403a8165141e0f6408a840d04c246c211ac31f21fa50cc3ef906f20c6224439782350ab2001a135c26b23ee50cc3ef87e71122207c39886991e3a464c003426b830247dc5048049141a09ac13ccd2125ad09ae50586a911fa01d40b29357141d09862e58a0a831717ac87f818b10721c0c18b8a0b0b6a283a0cac049143a088ca8c81950d324d5c50f425d8d22220c09e93c6828f22543c4883b0e5e051c83141378b1e04da122c40d1575062e3c390ff05e243120bfc1a9188d043e131810e800b1f7c3f0818b02fe41bc3be9063049a08dc42e800484772d9c0a68b6a827b41bc44881059042418a04dc095044a570418c839b0fbe503411b906f1122098c0c5817f019e418c126872f0ab2041409e91ce812b089404a8ba901361f7a117c0b1225234d49734195866e065210ed10115a50816a898b0e83f70c1c97341f983f217a43ae90fa83f3060487e90fb06320ef455d8611157d0796a13801c832b0ef4373418183ca432c0bb800703024dcc0e385a3001a009600a819505ca00920bbc199003901666818059037a155c0fc4059884215e487c818f00b216ec0bb41e5825e06020efc315251906060c090cb2a2600720c0c181219600740ef8d2d0e9a16541778aec83bf432c00e860903a3064c3a6419998fe464a0c0c5e12116432c00e84250c120604acc8614830306640038a0f175206043ef85870b2a22441d58a12833316240c0c42521fa43ecacc83bd141d05a61ea933c82cb4a348338ba882c70c640a9c3bd2101054634c860081a348d4068414b8a4a147c5124065a1960072024c15102960d2c0328049003a06042c4834b00c217a441d884520e61fa4ae0910103f62c8c7798ac082a34ca4030414b8696019402485890bd220ec8399101026f4f1c3478282822f09ac2224111ab82459c26f409d86460f7c19f828b0d06522caa4802d02220b042364065a19601840328197022e0f8c060809d19a6052c09b85e90b0e02bc1824137907220ec448907322022c749468b2e813b432c08b806100ca054404e80072326030442287e910722244a19928d143d027603090cb00ca045c1f181510b46065c0a98413013a058c2f481370df9058e2cf85250a4604dc59441539076211483987e92866440404e8a2482a3432c08b806100ca4ca4510806107c6065c209828d064a50e407d8b230ba6091407084430f8e079436881531649049e848802c822f018403281172692424a08bc06500c24ca406083e3022e001c0cb8413064a0a34a1c815128ba049c2e9824501c21f1c36881538b1230ea093c5890bd243f4603812682a351744d581991489045e08b8064826f1aa42ee825b08e21124aca411780c20f8c192943903ca058ca3d8061032e554c0a8819e819319c44e3857081430c94aa9853b05860544050830f07f20a7c1bc40c1832e104c114833f083a0f94620409d83ca065c20993650ba6091407084430c86027204dc137013609841cb4065822e432c03080c100ca032450492f505aa2b02064c0c901824f1c343856e8193019406081172196136411d8a2080cb03041a5806103d208942f48839107641bc83980c90e4e1ca4880863300ca4bd40a990fd21f6418c16687d10d8205a41c4833d050d054e2f4883920de2bbc3bc824d05061a6407b8f1d15e1019606085e9107641cc08b80c90e521c9c41c906f044a0d2c03081e909b21b4c0328a10819303042f4883b20e61df441c906f044a0d2c11b90650e520b4c0e882ff0ef2418c0b284aa80cb43f49b090fb20c606dc16680650595030608b90cb00c2054c0608a090b12165456381dd158503060a981172196500403085890b2a08140608b2b1652079406481de8183018419580b10f3e1cc434c80c0840b1624a00858700c21bf4512807507c61364a3d8a210f3e4784398842d0d320c5c05a83fb056d054e0308205022e16242ca821d045e0cac0a98af7028a18bc5724153865601841f18587016212fc13c834106560f8c0a9862f15d108be2c48595043a01840038a13028a)) (q (ReplayFast.packedGroup 6 0x66454641b5878a00ea039c433000a02ac039806114ee004c0cc8a7e80e701cc19881f480e701cc00280ab14c6500453e413b873e18b40da85ea80e70cc40028061015601cc09d8a6728022a5a09dc11b0842001400980ab067607e434286a90bc2094413e92e9035213049c481fb02764d5c550413b8446543c09d85530e5d07ee00b8a6880e70014055807303ad07e6554940114d506d629e81b522e101ce00280130156047460a955b06d2057403980cb016e07e44728699002602ac39888950efa08dc5388a6b02ca29a20fcca8d150e05945424169800a004c08f86850d52145c0b4888083eb0014009811d182a31341b4955b07e21fcc120863b00f1075e07a801d14ed072e837889100ba093439888810b01070686a85f8836b088c0da82eb0ef6220ca7341b5869e0d449fd41a5863218620cac0130369036600980d8832710441f441698646195209cc5870929045608c81a4820b00ec59f40fd83d2018207ac34b06fd02ae0f480aa8193075c07a40b1a68e0a748fb409186522ed2046c14d11050016994800480171d444199346800b002c0c08005011a440444188910162168c048851f0a460eac52740b1a202223440f8883112241bc00380fb0bd20414510408d811a0014005818100924404446881f0c8e07741038b20811b002c002804922020244446851f103e464c1178b90800b002c04681811646001452880b116fa03f40e686f9049e101c06440fd8016023402480fd16d102c6528804928ba001c12780c9029a220c32840058092002c0468b6903022c8c00280b101fb06645ca40b18b4602c40fa8b7c816308945b483370b46194444187d1057a2d340a58139071a072c18140958d320e62005c0b1001610bc04a40b18162002c04a818101fa18fcae08ba9022a073437c8169270a286a08ad385143d03f60c0804901f902c60058095000a04542d191010d2246c40588883271a0c5c83783bb20c609340d480f7043e057404b8302822b02542d18115029702bcaa14115830202540058005022a168c0e081cd039609a4880840d111e1fa45d4813916050456206803b023e4d3a005c04903d2023404a81810296064c005819300920604046809502964b5c36d8883080640743fc8891062e0a2408a8a48801715440058a3e8327023404a80490302052c0ca819283eb073431541958aa207740ca859525ae1b6c4418d21282640745a98b83038b0c5c3b7419583d207d20c9c0490aa207a40fa859503ba2dba0a5c14b144a0c7c30a8b1282972c4c2d183eb015e170c1108639163904de238866681634404058888d0b0e10fa07ed3851439025604a8181011a04c400381fb063e50cc3ef87e71122207c946872f125230a43718b1d16520f645fc93ce812b025400380fd032602341e2945d1466292409b8e8714ad03f604681810092289450e8165143e10340488a1b02963a1c51140b1a2021a44441938d20de0eec16e4095811a012405880fd032a1a444f08699012906565ba86db25ae1fe46908b890c222d6207ec0fd0327097488040fd844a464c297858910721f646d393610ef20bfc05e865303fd02c60c0808d009203f48c98b2f0c42191c206901d16562c2c18b80b1238903f641d907322021c9c36d8b12811b07e40248181011a03f40c981c5032a17ac292825b040f2d9c102c20725ad07e6046800701fa01240c0808d038a464a0cac4d1161e17ac2928199032907160c984d1107220ec837889103f20894989824d20c61cbc39880f701f21a6432981ff0faa156c0e241ff8cf21a7c3e9886a83f320ec83992d7161d064e51086f311062234839906f1122207c0c985e8838b3c7400341af8dc61a641dd8317068903f60d781f903d20714005c31f17ba1a3c11294330fbe098c80e906f049a03f48318891183a1cbc39881ff0d7e002a0fdd4330fbe41bc831831f074e43f20fcc4c7035e089404680050ba601240e280070b46177411a825b0eb2002401787df1072220c116842b0bd61ca4393868705ae0b3491392ef0f6a110c69a835108f61ff451e41c5835e07a40dbc199036d02d61f580b50ce644a20d7c1c5035e079e18f8614838b06bc046818100920c7c87f90fd0a4a16242e08b10835f02340c08049143a1b6c96b87f9111a223c50f881f0fd2464cae080070cb2286a0cac1e7000d062e05a83eb095216a4a60821f031e020422141599a064994470818f005902360468004813f1b6c96b911d0a9d0236abc83f519a6063c68180e725a2056404f8270800b0604002808d0316012410280f7049a4d8442887888317023400281811582012456c80f7049a026e63d8788811b026c046818b0009026e04d8181032a55f40468049035e10b20cac09b011a06040248195035f1f843be935b0fdd06560c0809b011a00140248195024a2ea4888842d143e0c5c14584ed2a410656a198a1c831703dc126878920de1f7c0e2842c8137001407b808d035e544c111803b06320af4ae0940d20fe1f7c3f0869d11221eb43e8872f05f20e54362816708d1023600280f703020124046809b032a03c40c58a088137023400280f7013609343c4906f20e61f7c08f95c10439026e0c0808d158a026c00241af823e001204dc11f0489023600280f70092023404d8195849a41bc3c787df113650ccae0842d085628345058317077a) (q (ReplayFast.packedGroup 6 0x4c5068a6702862b62015c029004a28ec0f78065143900a6a89874d0b2e1d3401d8073000a004c00c8029005500eea89803b000a1d342c4800704b6165c009859514d900ee0028019015600ec045835b22224f2455486870d521cdc0d3408b800a00ec0558218807702ac00989f501f629ba015c589072500a62ca844c804f41bc08740138052022c013801302860064009802b01fa00ec3918b0e8077006400980ab183200ea013c013005603f40f48a1d043a009a030c4c722b500ee003801d84520072015c30b002700640158131000a0184009803b152602342cf8525152a509c26386a928d229dc0db8006811b0014030801300762a4c0159385152d00ee009800500c200ac098801900762a5c0498a91011a149454a9427098e1aa4a348a7728ba001a046c0050026018400c88e905ce15c201dc0fb0055004e0158131045200640098199000e0076354801c802700ec0098005005604c400c82e7040e001c0b288ef1542148c49490c5114e20ec37486e520e61c9c0998728807700ac0988199000e006400294fb0215004e002802b02620064009803b0a46023400380d90cba509c0308250811b00ac00280130076148c00c80b9019a509c002808c819b00ac009801905ce08940a3885d063e0e8a05cc01905ce240c18f9433203a2f7499987df0db21b5434586e91122181443687308077006487f88a7218a0c5c37186990199004e00c8513000a00ac098803b000e004c00c80b90a4a115c55340b998fe17aa01dc0190a26001401d40938a260062046c06103f1022e865801880fb0c841e794f8805700ac014c0730032174c073811f21a206d419586a9032a00a40ad403b80c207d2015c005005601f403a803b13ee00943a692d7011a231203ec005003201f4002802b08220064a2e89fd06524b4a03ed0cb13ed00ae013800513fe00940b289fd0032162487d82ff21fa06bc3bc402780321aa4114800500ea004c00ec5dd1e3a04ac05c4019812600640158027003a060407c4019804e04ec0558019000a022c015801d046a0f0c87d859100fa0bbc003413b804e022c00e813b0076074209dc02b004e022c00289f9003a079c54340f58bc208ac90d847b017348642e984c70e0a08b423c85cd088614cc0b7402b8056024e013830b003900ae09d80f5004e0074015873726d6024c9fb858718421cba015c0050276009c05c801d033229c41778a6d0a4a00aa09dc0f50172009c00e8c49027503d6013801d01ea04f405c8005004e0074a898a6a81eb02e4013801d000a03d40bb83730d320c543984177804e007405c813b800a544c4fa40f580e6280c4fa813b13fd02e607a8131004e02e401d8177000d02e607a8131004e007400280b9000e042c09ec31d0c29042e96b874d1106161c1ab851081eb03d401381fb000a006412740f5804e022c00289ff0172001c18c82ef118a43f205cc177004d00ee6968192804f02e401d8027000a03d409e830b03ad02e601d800501ea001453b81f925ae1d3453f88830b0e0d5c1be403b804e02e4085830b0075042e002811b151a081401d40b9804e02e43ce800501ea01cc08d951315321e7c3eb866c8173009c00280f501723064039813d0616042c56f413d80e601fc3438597278d02e608d80b9000a03d453381fb027a2a4a05cc005017201cc00281fb00fe1a1c39490731a42002455540b9840a29c2013c027017200ec002830b14e902e697e800501ea009c0c8825d045e091400380b926d50916888824484bb27dc50e95111441064600280f50322009c5608a6305d22af2122ca7910f22c3a117c0ab06b629f20c8c02704520644002822f0ba60914003802704b605c41be86c884a329dc12d837d0e9909160138191000a03d40fc8be9108a1fa484282450e6e146a122c199161d08be055932b14f907e60cc8a768323009c00280f513ee0c2c50e41338cee1b6409940f9aa262992013c02703f2064401d84d101f2001c96b866f1105042e085826e8323009c0fc800501ea06420b8c4c70bba1c14a98817083230014989906f10721e24839919304de064400392d70ded07e61038007045e081c1228006804f094400281f900ea009c12d88c483f30014024819903f10946002824f840e001c05580f5033227ea122c589207103e611285890a5e0bfc9b087791d061ba407c81fe846b00ec1858a86845f066401d421d983227ea0fcc1f913f5081e002801283f74bec03941f998322872012c06113f500369b9800d038e0092016c643264e00b20f2c36120c906d608f88fc812b03dc04a41958d521a1408f8e1a804314bc010411b823606540da80fd0b2201cc2f4883920de079497d84af18da2c3a0f2c11b032a06d407e8c1903af1e7455e41b580e607940cac46b023505a610094c8823710cc08d4093844622544488092823700140308199152601cc08d813d02d206dc53b413d80e60dc401d411b800a01840cc8a9314ce0654195811b14ee5174548813d0241046e002819900c22a4c53381950656046c09088910e5e4a34371955515210656002806103322a4c0da81d6815302a439441698656046c377408b811601ce2198072827b04f4a9b83bb21f501ce0b4800501560184039819503eb0664549407380e600140308013015607d40fc8279153107e603983c503eb001405580130076) (ReplayFast.packedGroup 6 0x2ae2087c005154904360028a72821700145594107800a2bca081c00515f103f60028afc81f7001457040f9800a2862070c0050a5103660028a06819b00145ad40c3800a2b5a060c00516b902f60028b50817700145ce40b9800a296a05ac00516e502c60028b5681571a1c60240a783ee3e7204ac73508e5024e38f8721007902369078d0a80db01dc23e400b800a01b496c8331011a002c5708b17005204841ec80b50395002e00292d900da0234198800b15fe2b242e392d707d602d457581cb1105002e96b800b1119023600282fd219655745d08b7716b6058c5c5406da5b213442ea833100da08ac2f08c15023a31340e781bd038626fc07983ff01861734ac7851480db4b642688331015e4b9c2fc91a722520654440806d0e920182036c00515c22c5c5b981050a121a8c29e868880c30014a898af8805300145bc8029162d00ee1c680b1029500c61118121280241bc4489063049a1cbc39886e90ab61f6405e81fe805b001400e8013000e168c114800d00c2174c681802d007600c40398a3702e2220c08382bd0d321eb4a764061800a007400980070b46003452185dd14be44044418889112220741d5872f14b61b8c01886db08a60f640e693c30afe05e411c4031800a290c36d8a4d077a023200ec013000e168c0188c73000a00740188d030ba6004c00385a304520034593802d00e62d4408082bd086e05c2018c005003a004c00385a3006201b40068b268063007400980070b4601b400285a316da2e5c06b86910bfa181c5a8888311161aa4837880d20c6093427581a901ee04dc5c9401d803a004c00385a300d9007600980070b46003400e402d8ba623f4095812508121014016401d8062174c2638013000e096c2ee85a3045200740b8802f00c208b4299819d191e110c23d91e907d654e2018c013000e168c0498031286501260028a4300761b6c441901d038a0122049c005270a2cc2018c5dd0fbe41bc44880310e5e1cc41268d310aea0252048c005172e4cac5a8408d800a290c52a8a29007629341128889111e54ec19b87bf0465022e053813901160f1c24c9050811712946a1407380e601ee00293d880e7001452a8319146d01be864807b21a901960028a4314aa29341de806480db175c1d64065800a290c9768a4c80b30014080898709ee2d6a024c00514861fe4526403b800a4b5c5214019800a29341938a5e8027004c8658019262e3bcc1098281004a0f8c00980c1032e104ca4a8037a33a0282012c3e3068650d200cd315000a006400990cb162e290c0128029a8ba2d92012c00501222db4a1993850fbe00945bb40198026266c01481e7000a00640148013149a0cdc1de832714be01648a68a288053001400c801300522e5c02c8b27000a2e0419b86a9229a0e841dd827d064a00d435c4029800a0c9c5c0402587b21074448872f0dc617ccaac844302b1006600983d9064a1a0c145803709d1004e98a8005002600640828a37003f001412b4019a652009400f801907c63bcc98b80cb005601bc014946d0e4d00ae0028a550592297a00cc005003e004c00c8a42803f00140128013003e095c0028a2928ba2932012c56529420014009801f0826065c62086d104ae0014514862314a9007e0028a43162e30745b64019a65611045bb4013802600642e882a68033001400c801f03be2d2200cc01f003200940098441063a054c014c00526562e2a012c005002652840ef8a4c80330014009845914aa0c6c15e86db294e006200fd4a1002500662208b9680274bc40028019002628a400286db0a5e2c3418e953b25ae2224445881d0f524cac59885d3003e3ad42a6858b08a22cb40c590d0803f05e41ac82a1047d006600981e7262a00140098225146e234c29792d71106222c44788910fb21ea43f487310e5e1a6c34e86e5057a0c6460487d1069a0fb402f82df01761a3c23a4013a5e24bf40028b2714aa2d44112810106360af400c8b8107b2004c29786db294e2e5c2e99265048605e41f983f1004a1b6c40d87250faa1b0c2a64013800a2c9c00f800501c2340c2e980cb16a22954080831b00322e041ec82bd0a5e1b6c0098179031e110c0e48029112a1ebc17c827d28420ed2014c81b0a96161c83e4013857a089412083f307e2004c012c7890f5e41a2009c6db10360d4c009854b1d1e161c086821a803f00145a882bd14aa0c6c5cb86db294d006611281b9066e1bb495993110f121e343c587b50f621f2417a93f880271e9c22340098df24052002c049001200142a38018800b004c3ce80090032009408d80050052007a012c019001201cc01480050026046c0da8b15153207bc5b5401f9b422a62009c029002600640048073023606d456f40098032007c0559427004a00ec081802b084a0014032806d003e02ac01480190012115c5884009804a00ec9ad877d005610940028065001201b2032c03b003e00942c8936a803f00ec012835b000a00a400c85e3152e4d6c081877d152a20ec354801f0895009601d800500521e74012403b803200a400982e7123e15c4014801300762b7c0028a670156283400c85250d52007c56d403b8052004c0028a670156006460c9427157900ae0028029007600ac0329111015600a400c936b26b6040ca1385910ef608ec587402b807600140154065a2222a4a01dc0050052)))) (q (q (ReplayFast.packedGroup 6 0x36c97e802b0391012602481b7280203e20fbd4e1215e181a024c1f701f2052c0fc81c9265206f4024803102aa001c0a281ca809306f402481c883f34bf40a581bd1a420e6c39482370d0e032c9658759024107de0a580f901b24bf40de951114b204e40e58117085a0f2403941d9820e50040a141c7803e06f40e580d90782071c0a59071084d071e00f81cb037a03641e0908101ad00360068006835b0d8c84d8ba88343054c0959561020d066e18f812a81af006c0034091863e063a032c0b306d100de01b81bd003e011a01bc0d7037a0074032801302e2104c0cb85d328f60f8c2d18221006e02420a6c197039a190206bc5d3028606f40cd801b02a6007c09592d71106222c0a6880d0d22035c275813c8337051c0b8846b003e04aa0abc24504a2093c12b8e3e826b02949224123a20204ea07ac5cf098e27ca046c0fb280204ea032c131262e0072029c6572419006e865801a807b0f041e18198806b04ac31b818e8037003401e8043006a048c00d8d2705de0234032810500a604ea032c135026201cc1e18189033500f601a85d3098e0bbc2ef822b005e03d411685cd0d421a94299813f007a01940ab419b826a109c3f18087035905a6046810a826b02f4029814281cb042c05a83c30279023605a82e9027900d69bb800d006a010c00d808d034e064c2d682ef032102360068135006a010c36d8337077e542c07e80e505de040a01ac035011a0cbc8af4035811a048ca13841b0bbe05a4864819b1e3a1abc1f38034833702342878be282d305a429992190d5e1ab421d843d07e61bc42bd870f0d9d05a634a8777027d04d600d8123026a05a409d9427063604120b4c12301f6006c006813702620bbc2d681f6826b048c04680fb001a04dc0d081870e6e0cbc780408d8036048c00690cb26ee04d407d8137033204ac09483c1011904d60069377026a04340e38146826b048c09a9511008d04d617481068253041418e812a803704a419881350252312400d811d18f2048c0068169033604340e3c10f077a0cdc975419baa2218dc0d3416981f606642618136826b047460a813502b904a69bb81cb001a03641178123824600340948169038606d402141698252048c08e8c79189204c400d816907760f040d7833108421aa49bd83dd04b105a60948123189204c400d82c702d2509c3b280c282d3048c08e833102ba048c1988129189204c400d82c7023a032c0a48421268a1aa49bd840107ea0f84a6f4149851e030a094c2e702460b1c62481310036047463c834b001a052415e812902d20b9c62495c10fbe1f8444887d10efa41cc32d819b040e4aec10080fc8337097c83282370e521c9c0b381830c661b040cd876d0d1614fa0cdd2bb0d36033c13f412982460b1c6248131003600340948169808604341b9941b024104a60918c490262006c16382e7025205a410380fc82d3570428587e082533124098801b2b821f7c3d683730d3204a20a4cc490446090c0d38207078205a407e412986320bea091c36f2196007c00680d9025203e40c38122825304a40e484131df608f42e980cb005504a60bc81bd0392048c07c819b001a03640ec81cb07820e04a3d8157071e06da091c00d01b207640e581bd07822f5a032c45d0f21011e0959513020d00362d1918326e60fac0e385a3043e086c023812303fa14d4157850f041a04a4006955f0cf64dc414c9377284634b4032810701f2030c07d81a7063a0ef47948cc51ec63e5c3ef82f5251501960e385a326e60fac10f808501ee4ddcaaf94231a5a01940e5818f035e0c74a4d4065a6e60fac0e385a3043608340bc9377284634b403280bd03ae2f5a032d37307d6071c2d1821b041a557c0bc93771a5a01941f581c70b46086c0bc814126e60fac0e385a304360834696812b066e088c15e80d30fa21dec942414199564212072c6db03120522029c0d70d221eac2fb401b837a047463c818f2abe051c00d82c704b5006e0de8331023a177c07284cf0a2a008c86580bd0036014c017822b04a605742ba82670baa1732072c5df023a432c05e81f904a610d407281408037006c08a81f9828607e415e91010d22222c07987a905c1096e31b812a8487090c086425784a2122c7254251848a093c25084891c81093e25284a307f909163558cbd094e124482b417d82fa063a121c0ad0085045e1e6833f0fbe045c3f0423b8e72248211cc5cf25dd08d663881eb194108ce693814b0396089409c84110466036496b833711061f4415e90ab039108ce0e5822f8c6e04e210ec3bf066e1b6c94a42198296007ca89815884270cc415b42078186103408342058c7a1af2030c061016907fe0d885b6800b001437a41fb800a184a021c005008507e6002851c83ef001416741f5800a4f4a0f7c0052a81075e002953283a300145c641cf800a2a020e5c005149907260028a36838b001458641c3800a2a3a0dec00514a906de0028a5e835f00145a441a7800a2baa0ccc00516c9064e0028b8a832300145c3418f800a2e020c5c005173d06060028afe82ef00145d04171800a2e620b7c005165905960028ac882c70014598415b800a2c7a0acc005162d054e0028b26829700145144147800a2ab20a1c005172d04f60028b92827700145bb4139800a290a09bc005153504ce0028b78825700145b6411b800a) (q (ReplayFast.packedGroup 6 0x6202bc64500ae408c2ec9151095a17d2055c0b1178e0a6c81182490536408c04191a70156143425685f5003102c614d89ea8157173c27982490031020e322858305364d9c09880ab2752015c05580b109e6020c05f82551a6902c6098915881570a6c32285831195022e04584bf00c1025e04b9140814318f488d407d803e01f408280a101a64d6c18d82bd0ef6037c44886870e6e136a03ec01f00fa05641189427011901f6050801f03d202ac082935b0ef641bc831824d220606a407b807d033102ae00f823126261e243be80a782064192050c01f012b444409540758d2a04fc049953080d749c40f180ea80c707641e081a72802064a02fc147051e0432024c10f077a04da022c4bd02ae0182016c4b90e920182015c41f01d20c02012c45300c100660168019004a0cfc2098229008a1b44393888f0fd200ac0e4841d07c900ae01595c1037901160158045005a00941e6833f0032104ca0f837b04da01240e48073057a018c02f80cb183e06da031c02b022206f2024c02d004a0f3400c8413067e0dec00180d9018e032420e87c700ea31140ea82950b1a14bc0d4814b0d6e01aa022c025005a00640a68062805700b42378025a5fa00640168413008a018c0cb83e3004a168c77993170442032c8ce802b01420722022c019005a06f40e580d9038e296418b807302960f84022864f292e01d2022c2a904e6011415c402d8272012400c81bd005a0ba406c404980321594024408f882615aa031c019002601d2030c06125fa04f4055858725fa018405a8b9101622c8404780a7012a293c09e80b9154e018c5c78c2b1a160c4c0788e6881734bf403085a7027902c697e8061016102ae2fd92fd0155025697e8061012a2c84058c0b501622e4204ad2fd00c204f42ed8095016b018497e852d027902c604780a700c24bf409e92d903fe2a9a055c0610e6a04f2047d2f100c24bf409e4061811e029c9788060811f44440558061011e288c0a08a5712621f7cae0847f1461023e0558061011e029ca008a57025a0ebc1328a30811f023c030400d801a1f7a055c17f00c302ac21280b9003e018400e816880c302ac05c801f00c102ae05d80b507c6039406e80ab0412029c058818b02de03bc01840b1817602d41f180dd0156082405380e502de051405880ef822e570206ec0e502de02ec05a83e301de062c06e8155014d03be072945d02dd039630480ba816b02ec05a955f025e002a05ac16f016a02ec21285f907d64b9c13e826d01ca02ac0fe839d035a07ec371942e81cb05bc05a80bb0c2209e405840bb8176006c05d818b01de127437680e481df02ec08583c101cb556c05540bb821605bc52c80ab0176062c6cd8c6d016a41bc1e487df2b8202c205dc16f01ca10aca6487df0d3241bc12680f71e3a0ee405d40e5821605bc52c80ab084a0eec072833f28f654940588d2107360cc468587270e52029c368868708260dec07786b882831a444f084fb17b9040e081810d031a04da081c189030e03ea02cc059003e0ba43548a5903320c941864059848e040c02c831d14b203e40d7405982060f0c098857d18a61f7c003906f11221774126875700b1040e00f8c1d0209029e0c88aed0206029c561820d0206029c561820115ee050453692a103be02aa0a0c20108d62bda053c20115ee029ca2e80aa814f091c1008af703222bb4081873907a605045368c6d03621e3c44d872f0dc629b40c88aed082e08041718439087a3c641f98913230e0ec415180a6842f408c767420d84762b6a0c8c191040314b408141918322284c081938515ea1cd4100870d14d90806081819114262bdc9c28af5063e10b43ef906f18da018c5614191820605fe39a8331174a279433a4141a5b2040a055c0ab16f60504100817e828305040c8852d0e6a01e476e40ab832214b45c281910e72050419992d9254a2a7c5b080ab0d7905060a08b7b032208349518ae4841b05045bd8a47032208345a1935b01a60c6c15e877b01be41bc3488b8309ea4c4c58d420d82822dec0c884d906522d848cc8a9f252e1dec8379287170613d458d824d20c603dc47e901e8283291c0a09385170505060c885d90e6a31d42d38a9f02fe09dc0968ae51686061c0a04201a5b206420bfcb1b153e06440bf8201203e418ca18906f0d32085a100c19104021cbc39886e30d3208340d4906320de085e3ef84f9085908060c885d70b3a225444d877d0f1e418c0f69065040108360c885d70b3a1b3425d417f96362a7c0c8817f131a10ac24e94c9170a1f7c371859d20de093407b869909b905fe0bf8b1a84030eb457241fd832204f49c480b483f3117c39340f985d2070c1ec81c5084a0d2ca8992d70db6030c4418889005a41bc40e80af0c5203042979063035218ac10b858725ed01261198018801b2244006401981f2006406c92fd037a01240e583c12a220a3c9c6813905b2071a024d2fd037a012407c841f03f20f34a008121036e224439787310dc61a6487a827d002e07241428cea83f3006497e81bd01b203e4a888138803301240fc93e7009207e421081fd00324dc400341fd83f2509c02441f981f2012411181f9036e4bf40e482bd037a01cca5081cb001a225444b8899113a1ed43e487b10fd210a41c58389070e07f42cd93f8801b4a3400641fd86aa1cca0fcc0f909a2) (ReplayFast.packedGroup 6 0x89401e818f01ba0872019c05902561b6c00c801d028e06240a98013000e026c05e80cd0066063c88183370f7900ce02c809b017a006400e8013000e1be420e83d7006503361dd803d0df21074019c325051600cc0d1409b80320164095815301364c4a02cc019003a0162009c0cd0026033c00c805981be056402c8136819f04ac0a9814718da1e2440d8540819b002c0f780cd025614bc0c694e10ef61dfc3ec8037103a1b6c0fb854d0d0e114426b92ef0285033600591110031030e18c81048173063c176817081530cc405982b8814738540858e1c813b3b8c77380c91bfd025e04e80970222042c719409da07e38c40309044812f38bc0649042812304447d2408f9e7e04447994083a80e10b2034c0911c31017602e81e90e6a040a02ec2bf055607a402e80ed0106045c724405d86620aea02dc0d500b63e940698fb280b7042c0728f9e804b00940a1403b8662104c19f83cd28f6023c034837b263e192401d829f00b611ec02e87c680d351ec36f85e726aa067c0898097041601a204bd47b0dbe179c0cf8113079a0cfc04b847b024d025e37c809703b604640b94097879a0cfc093408f8df2177423884070b42076c0e988cf0af609a408985b3011d017613482750d4e0b14968405b88260cfc10b837b263e192401d829f005900ee37c91e52482076c389826925a1007e0448331003e0304690840d015205da00fc41d023e1a14354937b052a48d412a400f8076003c0448331003e0d2c1c2800b00720c640608031038900e6005822302425004216901d17ba1f843be9065046e0b4c3e881670d82089c40880e11ef9003e044801f00760d2c00584190bba0cc4a008121001e1f84ae081c50eb20332007c22304c650041c2877d20e6419411b87270e5205e401c80cf05b60b4c36889a900d23d243e8834702ce1b0411387471022003c2a280e100b640d48748645022605aa01dd55b0111008eaad80188017002c07d8089001603ec01d81a700ba027400580fb0076069c02e8331018602e407e80970146008c08980e28147161407881bf052e028c0b040f18796271205cd2fd020e017416480cb268d017697e810700ba432c06182072b8203f43ef889129560dca02ed2fd001603ec01d81a7020e059402e83190792030a02ed2fd02ca0434198800b01f600ec0d38107085a1f7c3f0906f112241cc1e68c6d0e62440402e81810d3203f4149947b07ed002e97e810700160ba4086400b81e20cc41a5803b034e4bf4083800b039a04941dd86f90b4602bc34980b8824b4bf40838caf085503c697e810701bf079c00c403b81be0594092801925fa041c0788a59021a168c01d40f78bf24b9c02bc04500ae022a078c0df02ca06040dc812500320cc497e810714b21bb4946810d112e226c3a7878f256614bc07b8563137e03c206fc12500320cc497e810701be0f04301810c81bf4bf408390cb01860c6406f4125a5fa041c18f801f2a7a03ea06fd0810036060206ec18f066e0b443dd403d807a02c40a3407d80fa03ea06acfaf1f4203747de40158046005406a40bba1a2323c88d8160816300f40c783bf025501ee30e884d26a500a63128131011202c4094807b005200740c6810680f700a40988089003a02c4094831d031a030a014c0b102620224094801d005201ec18b80bb063a030c06f81af03ae0cdc17981e50da209b41f5850281bf01ec0588131011202ec18e80b4817704c4044801d02a6041c05e949920c902c618f813101120074083807b02a602c41ec83172a6e0d7a058c02900f602c40988089003a02ec06f80fb0332189c1f5941303f1037e098808901be050431387f90dc621fa06fc40b034d02c60988089008f007402340298b5218942d3802881233ef40308fa080e70adc15c803f910202c2014c07b0262022400e8029062e01cc0cd83eb2a42168c440828b000e037c048814d1c2500a609885a70b4601ec0038013007e022410a820f0b0e051409284ed005105160988089025205140108106828b0c740a24125826201ec003801301120c5c09294f9005305440a6802882a305040d3414d877a068201fc215007e0edc7c68f9301ca3e3a01fc131000e083c10a8f0d0002157401f836702973e4c7c5810b1f1d00fe2d3813101120854107821100f607a47708f111f1a168c003803f1f3e052c7dc403fa34a408c7da8f4f06ba00fc0ac81b90f29052e108870b1dc215147da407ba5b20c5c95690cb00f50516a8980c28283544c0cc413f88ca036206fc0850572408c09f8fa501be3eca09fc0ef00c23e7a029c67700a6195c17b91ea827b0a94022413982c60e3c0e2412f8cc238b2096c895104a1cc40a8856081d706cc07c820281b303ac7d98fc901b23e92075c12f01d604b47cf412f9f6203747d14061893e0182096c49b00c1045e290806082231264030410b892e018207cc59300c103c62c5806081df124c03040eb891e0182074c48d00c10396245806081bf121c03040dd890a018206cc48300c1034e2408060819312940304009883a0022063c497074902fe198824a80cf02cc109405380ce014a00ec131003902ee10c8164809305640e7951102c900f601e80488173433c15c4035806a051a05ac0f9020902c6811802c815716640304089803e0062041c08900c1015e05580830c8a160c14d805702be))) (q (ReplayFast.packedGroup 6 0x10c2aa81228037002400c867500261cdc19886b90d32006c00686a9003a002400c83310d721a64398889d0fd20014ae081c4803b1cc444d889d11221e3c3f4801d0242002a00ec009003201fc0218c6d1b5e007c099401b800a054c0a38171036250c2009c0af0026168c07b4013815e00742fc400d803608a4004800d0032004c00283310042010c01183e10826009c21180290d721a940848941033a469c03d9267017e51ec002800903ea078405585ab1e7a3d0c72d80c71e6100a6004801906620f7435693b12a4e024c037869700ce0adc26686810132304c08987a4804f002400c8331023e1aa402680d08047004c0108043000a00f4019802314b20ee40c9402180360024006801900fe174c073869521a202b469a80210052009c07385d321a20cc4388911b057100a60da8194804f34d400480190662009c05292c6804f0acc864804480430cc405980a927362f3c38890c90279006e009800b0036009c014803306960f8401040298026002c013801b2a2200841dd8764804f00140a381cf02aa043a010c005001600840c785e502a50086002800b0012006419880210782056c090803906321d6401885dd03a10086004801906623ddc9c682d9051d006e005800503de002400c83310086018c0ec951117ae0a3c215808d02f6060c01487df07c2009c1b58f76801b002400c801b00260cc4006818f028e19d435d83110d0e1a6402080210ba600d40be8170806b131c2ee8074804300140a9814700120064198800b0356149c09581bb02e1003601080090032006c2688013000a00340fa81e10cea1a547a08f4501c2205442d8763019203940858e0d1e76160c79a400d806a004c0028009003200340e781c302aa0c64a9e800b066a04da006c0090032004c0028a59001a002c31b833502b100d6009800502b600840d783192b82020c3ef866f03e9008600483390031006e00280090032008401a815b0036348419c81ae806b0084009804307820014004801914b20ce409c402182861a44009818f0012006419883390cea1aec1888bf5033a042401e812b066e0082019c0130069008e0ad863702b1006e88081928027004c00480190662006ca90801da5ce015c2d4803e8037002405780188027002400c85a30752004c0da81150381004e00480190b460ea42ee8013003601bc8648eb923d21fc200dc0090bf20062009c1dd0b460cc435480af1772022a002c00900320014009833106d2083c60a40138026001400d85aa8027002400c8331003a4a9400280130b4216a401980370016008c08e89d8806f432c19880ad07c20f7405986fb204a119c01640338012006400990cb06620eec059834900ce1bec0af8eb90cbe00b2011c0130462017c14780b8800b00141f0801c800b007400480190026432c19883dd000a4324022809901664354306813e800b002400c801d0066004c12390cb0662019c15b80af013200dc00d8047023a178400283c103a206bc07c840d1d8e008c9268f14800b004c86581c3000a1f12023c013031e05c4a4b8146806f006c0048019003a00cc009833105620adc057826d219600dc08d817103a20304a238319034a1f7c08e90271d92014c95d40378012006400e803300260cc415b80af010a019c8658037031e06bc08780f9206100de376928d093a225c0a3808701d500ce198906a803b006c004801906620194019800900324bf40098331006e0074027803d008e10d2027c01d0012006419880af00e5011e7c98f8f0192042c0728e131f163e34052814f0cc217848eb8462803b0fac1dd80370012006400992fd21960cc408e8c4d182a1a940628079016e05741f891ed11ca032c120801c806f00cc0048019002600dc1f5811d182a178471681e300b63c5423140378012006419890cb00262504019813504f500ce00480190026432c198860d00662504322811d182a18ec01b403380120064198806507d618340048019066200cc3888205182a00de716805a8067002400c80130c1a08ac198802f006604746268c150bc201e4062908f02ba0fc48f6927102ea474412080f280670364036808a80134bf40988008805707a405883c300260562014c0db02c5008e0b180130325008636d86070e56222413687bf25ce0d940c48042803b052405e4017825606144844013804604c4a7a8008801b056c26181ce80130024044800d002604dc00b8199292e035a00bc0190112004c006813700fa04ac00b85d3270a04ea00bc089002604ac0048019001a0f5c00b812917ba10b480e86870fbe1f84368889120e6178400d93330dc61cc438c86990b56048c97784ad2431004e00480d701be00340a381890db64d3440e8889180a1a1c0098009004200dc34881431b1e0072010c00b26ee001c4498020803b4bcc0a185e10056489a009c009001a004c00e82e9021d00765d487df11224a3406b4013801a00240c78147121a035a006c013003200a40448009006604ac0cc800d0859004e009808900320074005803302561e0c08240338112006400e800b005253843be87e1085a0224023801880274f9c004c0890032002400580952a26002a004c0590256006400e81470312054c0098007006e1b6c01982411dd608fc1f983f1009e3b5c04d86f907ae0ec40048291017a45740808e8a813704ac36d81470312) (q (ReplayFast.packedGroup 5 0x42c7e34035812e07c40518e1880430084005402f801a015c017803480af003402884e1276200340128051025e007435a4035801a01448c8856909c2183400c8025025e35340409011004200d435a405580aa00340108f4102163d1202ac0091e1d0146004804f801a016a025c0511c0d01260248f3901923cda004c0210012008400c800d00ae012c02a8029009d015e010800d00521182029c3310561014670580e51c11013e0218e9100ba027201bc037011e01840648f2e809b01a40648090809303a40778f3e808f38740728e16808b157471e4041866201ca01fd24d0d7500f600284c70036159c01dc00f00660144232860f0c1a0e0c29c403987ae078a01bce091c0a042c7054035a7621a5c33f8c12803f008400f40058472001200ac015000900ce07a8004806310c4002402ba14e0012014d25f0009009e86c8004804b167400240238bb20012010c7350009007e2fd8004803b17c4002401b8b9e001200cc5a70009005e00b80770031005e0028c73002e436400c814f249a358a00cc0050b9e43440a790a6802f00142e7833106ce429c0a780ba8027004c00b8e470216393200bc06102224172009d0531c760324827400f9ab20012006c5a50009002e76e800480134c04002c0090032003420c801700120064009800f0d0e00140f981c2800b001400b9203001d001600b800f0d0e2f7400d801700120064007868703da242400583c3001a030c00281b10076007a00dc017001e1a1c5ee800520c647fc3c44005800a0c640e2400d802e10940064017a5fa0034007868700120064009801b0016007497e8017028d007619f83d7001e1a1c002801d07e2103c0a985070e51007600d800b00120064198800f0d0e004c9698147030e242200dc00900320cb400d800502a6004c0a3800f0d0e00ec0b888930e5206c4297888320e604b4837816c8037002400c8013065a051c00786870256006c60281708037002400c832d0256004c0a3800f0d0e00140a986f900120064198804103124b5c4f088830d3241bc07f80ab013e114401284c71a5d003e0048019066219d435c87370d32003c398889520e6006c96b812a8037002400c80130cea1cdc006801b001e0cc435c86990e6222543be803b028e342c005400f801200640098005003a073c00d86750e6e003419886b90d52003c01d807f005604e2007c737001a00140078048803b002400c867500261cdc006801b0df20f5c19886b90d321cc444a877d286206a499e801d0016003c053401d8012006419886b9002619d439b8699001a006c37c83d70e6250c40d4889520e622743f4842d267a001401d807f016a) (ReplayFast.packedGroup 4 0x1f004a003400080030e22001400e82ad00ee00fa002c04f0003000c388800d000a0004003804701d203247d94007801a009400480108003002c00680030e22001400080290e85001615680a10d790006006809d00061c44384800d004a006400286bd0662001c000801b002e0f5c018846100d6003a000c021000200440098015007900865ea81eb1945005e0018025003200e2000c001002e07ac0224005801a13c4002401d80d20134051401b8006009400c9238802f01240254015a2ca353411a401380222f545e9803a8017006402180098036001600187110015000e00e8009001a009400c8017005a22040018037006a0012001cd4d232215a415a800300650016010800d004a002400b802d1102007400d82b5000600140118027098e005471583090a090016114800d004a002400b802d11020adc18b82b5000600dc00c8097003a4c8c013800500662f94343802b00260ed41c88bdd153900ae01287010c921b2a010c00d004a010400bc01700ee0074038802a802f006400e8009001a0094010801728c9008600e801b0012434200ec009001a009400c804300a2220401780550042007401a922d00ee01b438a86170c1a1b84029814b03da015c76f4053a3ce0ddc02940579fb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39339 : (runProg 6 (evenMask 217) (s39339,get4 s39339 0) p39339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h16 h22 h31 h42 h46 h47 h56 h62 h63 h64 h80 h84 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s39339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,Z7510,(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z4741,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),Z6066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z954,Z4932,Z954,Z954⟩,⟨Z1819,Z6224,Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z6953 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z4084,Z308,Z308⟩,⟨Z1181,Z5222,Z1181,Z1181⟩,⟨Z1975,Z6352,Z1975,Z1975⟩,⟨(R u124 Z3081 124),(R Z7237 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u42 Z466 42),Z4397,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1358,Z5658,Z1358,Z1358⟩,⟨Z2239,Z6522,Z2239,Z2239⟩,⟨Z3455,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7554 u116 116),(R u65 Z27 65)⟩,⟨(R Z617 u80 80),Z4773,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z6108,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3973,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1020 84),Z4993,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1835,(R Z6262 u104 104),Z1835,Z1835⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z340,Z4138,Z340,Z340⟩,⟨(R u84 Z1232 84),Z5258,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2043,Z6402,Z2043,Z2043⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7310,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z508 u106 106),Z4446,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1386 u31 31),Z5802,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u124 Z2276 124),(R Z6548 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3505,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7690,(R u1 Z44 1)⟩,⟨(R Z720 u80 80),Z4832,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6144,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6850 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4010,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z5062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R (R Z6302 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u49 Z2902 49),(R Z7094 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z366,Z4169,Z366,Z366⟩,⟨(R u93 Z1286 93),Z5521,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2151 42),Z6436,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3319,(R (R Z7376 u64 64) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z542,Z4514,Z542,Z542⟩,⟨Z1419,Z5978,Z1419,Z1419⟩,⟨(R u109 Z2321 109),Z6584,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3569,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4889,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u106 106),Z6184,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2613 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z4056,Z282,Z282⟩,⟨(R (R u22 Z1119 22) u30 30),Z5122,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z1943,(R (R (R Z6325 u16 16) u80 80) u116 116),Z1943,Z1943⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7193 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4218,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1328 u30 30),Z5588,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2211 u47 47),Z6476,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3384,(R (R Z7411 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z561,Z4568,Z561,Z561⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6020,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6636,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3615,(R (R Z7484 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,Z7515,(R u1 Z11 1)⟩,⟨Z594,Z4751,Z594,Z594⟩,⟨(R u93 Z1497 93),Z6074,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),(R Z6771 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z159,Z3876,Z159,Z159⟩,⟨(R Z960 u20 20),Z4969,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1823,(R (R Z6236 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u62 Z2742 62),Z6957,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z322 u39 39),Z4088,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1193,Z5226,Z1193,Z1193⟩,⟨(R u103 Z2019 103),Z6360,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3088 124),(R (R Z7271 u64 64) u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u42 Z475 42),Z4402,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1363,Z5674,Z1363,Z1363⟩,⟨(R u42 Z2243 42),(R Z6530 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3462,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,Z7571,(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4779,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1628 u30 30) u31 31) u64 64),Z6116,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R (R Z1628 u30 30) u31 31) u64 64)⟩,⟨Z2522,Z6819,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z181 84),Z3978,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1027 84),Z5003,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1839,(R Z6270 u116 116),Z1839,Z1839⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7078 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4144,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u120 Z1236 120),Z5268,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2054 u39 39) u56 56),Z6410,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z7316,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨Z1403,Z5946,Z1403,Z1403⟩,⟨(R u124 Z2288 124),Z6558,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3531,(R (R Z7450 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R Z7733 u104 104),(R u65 Z64 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4840,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6154,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R (R Z6862 u64 64) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z244,Z4015,Z244,Z244⟩,⟨(R u22 Z1096 22),Z5068,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1905 109),(R (R Z6308 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2927 113),Z7107,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4197,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1304,Z5527,Z1304,Z1304⟩,⟨(R (R u42 Z2158 42) u46 46),Z6444,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3325,(R (R Z7399 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z546,Z4518,Z546,Z546⟩,⟨(R u84 Z1441 84),Z5988,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2325 109),Z6596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3575,(R (R (R Z7468 u16 16) u80 80) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4909,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z6194,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z4069,Z291,Z291⟩,⟨Z1149,Z5132,Z1149,Z1149⟩,⟨(R Z1949 u46 46),(R (R Z6332 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u63 Z3016 63),(R (R Z7197 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4231,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1342,Z5599,Z1342,Z1342⟩,⟨Z2219,Z6484,Z2219,Z2219⟩,⟨Z3395,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z565,Z4599,Z565,Z565⟩,⟨(R u124 Z1458 124),Z6036,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6656 u116 116),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3619,Z7490,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7522,(R u65 Z19 65)⟩,⟨Z606,Z4757,Z606,Z606⟩,⟨(R u93 Z1529 93),Z6084,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3880,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z970 84),Z4979,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1827,Z6244,Z1827,Z1827⟩,⟨(R u62 (R u22 Z2754 22) 62),Z7054,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z329,Z4103,Z329,Z329⟩,⟨Z1198,Z5237,Z1198,Z1198⟩,⟨(R u103 Z2023 103),Z6368,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3097 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z488,Z4425,Z488,Z488⟩,⟨Z1370,Z5711,Z1370,Z1370⟩,⟨Z2249,Z6536,Z2249,Z2249⟩,⟨Z3467,(R (R Z7437 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z7636,(R u1 Z36 1)⟩,⟨Z671,Z4816,Z671,Z671⟩,⟨Z1637,Z6124,Z1637,Z1637⟩,⟨(R u49 Z2526 49),(R Z6831 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,Z3983,Z185,Z185⟩,⟨(R (R u84 Z1037 84) u116 116),Z5015,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1853,Z6282,Z1853,Z1853⟩,⟨(R u120 Z2875 120),Z7082,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5280,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u45 (R u42 Z2090 42) 45),(R Z6418 u104 104),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),Z7355,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4474,Z519,Z519⟩,⟨Z1408,Z5962,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R Z6569 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3540,(R (R Z7454 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R Z7748 u116 116),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z4850,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u22 Z259 22),Z4027,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u22 Z1102 22),Z5105,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1924,(R (R Z6313 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2946,(R (R Z7173 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z382,Z4207,Z382,Z382⟩,⟨Z1311,Z5537,Z1311,Z1311⟩,⟨Z2189,Z6458,Z2189,Z2189⟩,⟨Z3337,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z551,Z4530,Z551,Z551⟩,⟨Z1445,Z5996,Z1445,Z1445⟩,⟨(R u109 Z2359 109),(R (R Z6606 u104 104) u116 116),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3589,(R (R Z7472 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3850,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),Z4915,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1796 103),(R Z6202 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6944 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z297 u86 86),Z4074,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1158,Z5142,Z1158,Z1158⟩,⟨Z1967,(R (R Z6338 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u124 Z3028 124),Z7202,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4369,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5611,Z1350,Z1350⟩,⟨Z2225,Z6496,Z2225,Z2225⟩,⟨Z3424,(R (R Z7420 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z573,Z4675,Z573,Z573⟩,⟨(R u93 Z1484 93),Z6046,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2473,Z6676,Z2473,Z2473⟩,⟨Z3635,(R Z7495 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7533 u116 116),(R u65 Z23 65)⟩,⟨(R Z613 u80 80),Z4763,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),Z6092,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3884,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z988,Z4985,Z988,Z988⟩,⟨Z1831,Z6252,Z1831,Z1831⟩,⟨Z2787,(R (R Z7070 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z333 103),Z4124,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u22 Z1203 22),Z5247,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6384,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z499,Z4431,Z499,Z499⟩,⟨Z1380,Z5738,Z1380,Z1380⟩,⟨(R u42 Z2257 42),Z6541,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3498,(R (R Z7441 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7654 u116 116),(R u1 Z40 1)⟩,⟨Z714,Z4826,Z714,Z714⟩,⟨(R Z1655 u80 80),Z6134,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6842 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3999,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1041 84) u116 116),Z5042,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6294 u16 16) u80 80),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 (R (R Z2889 u104 104) u116 116) 120),Z7088,(R u120 (R (R Z2889 u104 104) u116 116) 120),(R u120 (R (R Z2889 u104 104) u116 116) 120)⟩⟩,⟨⟨Z359,Z4154,Z359,Z359⟩,⟨(R u29 Z1266 29),Z5511,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2133 u106 106),(R Z6426 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3309 124),(R Z7364 u116 116),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z531,Z4491,Z531,Z531⟩,⟨Z1412,(R (R Z5970 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z6574,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3561,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z87,Z3797,(R Z7776 u116 116),Z87⟩,⟨Z776,Z4862,Z776,Z776⟩,⟨Z1751,(R (R Z6174 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z6918,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u22 Z264 22),Z4050,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u22 Z1111 22),Z5116,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1934,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1934,Z1934⟩,⟨(R u62 Z2964 62),(R (R Z7189 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4214,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1321,Z5553,Z1321,Z1321⟩,⟨Z2199,Z6466,Z2199,Z2199⟩,⟨Z3353,(R (R Z7407 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z557,Z4536,Z557,Z557⟩,⟨(R u124 Z1449 124),(R Z6008 u116 116),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3595,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z929,Z4926,Z929,Z929⟩,⟨(R u103 Z1808 103),(R Z6210 u116 116),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2693 49),Z6948,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z302,Z4079,Z302,Z302⟩,⟨(R Z1169 u31 31),Z5152,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R Z1971 u104 104),(R (R Z6344 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3035 124),Z7208,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨Z1354,Z5638,Z1354,Z1354⟩,⟨Z2235,Z6508,Z2235,Z2235⟩,⟨Z3434,(R (R Z7424 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z580,Z4737,Z580,Z580⟩,⟨(R u93 Z1489 93),Z6054,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6704,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3645,Z7502,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z7511 u64 64),(R u1 Z5 1)⟩,⟨(R Z590 u16 16),Z4742,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),Z6068,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),Z6766,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z957 u20 20),Z4966,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1820,Z6228,Z1820,Z1820⟩,⟨(R u113 Z2720 113),Z6954,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,Z4085,Z314,Z314⟩,⟨Z1186,Z5223,Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z6354,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 Z3082 124),Z7246,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z470,Z4398,Z470,Z470⟩,⟨Z1359,Z5663,Z1359,Z1359⟩,⟨Z2240,Z6524,Z2240,Z2240⟩,⟨Z3456,(R (R Z7430 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7555 u116 116),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4774,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1604 u127 127),(R (R Z6109 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2518 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,Z3974,Z178,Z178⟩,⟨(R u84 Z1021 84),Z4996,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1836,(R Z6264 u104 104),Z1836,Z1836⟩,⟨(R u120 Z2817 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4139,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1233 84),Z5259,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2045,Z6404,Z2045,Z2045⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7311,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4447,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1394,Z5906,Z1394,Z1394⟩,⟨(R u124 Z2278 124),Z6552,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3506,(R (R Z7446 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7691 u116 116),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),Z4833,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6146 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6856 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4011,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5063,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),(R (R Z6304 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2907 49),Z7096,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z369,Z4170,Z369,Z369⟩,⟨(R u93 Z1287 93),Z5522,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2152 42),Z6438,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3320,(R Z7377 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z543,Z4515,Z543,Z543⟩,⟨Z1425,Z5980,Z1425,Z1425⟩,⟨(R u109 Z2322 109),Z6588,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3570,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4904,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z6188,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z284,Z4065,Z284,Z284⟩,⟨(R (R u22 Z1120 22) u30 30),Z5127,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R Z1945 u46 46),(R (R (R Z6326 u16 16) u80 80) u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2999,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z406,Z4219,Z406,Z406⟩,⟨(R Z1329 u30 30),Z5589,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2212 u47 47),Z6478,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3385,(R (R Z7412 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z562,Z4571,Z562,Z562⟩,⟨(R u124 Z1455 124),Z6024,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2435,Z6640,Z2435,Z2435⟩,⟨Z3616,(R (R Z7486 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,(R Z7516 u116 116),(R u1 Z15 1)⟩,⟨Z595,Z4754,Z595,Z595⟩,⟨(R u93 Z1498 93),Z6076,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(R Z6773 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3877,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z967 84),Z4970,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1824,Z6238,Z1824,Z1824⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R Z7038 u16 16) u80 80),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R Z323 u39 39),Z4097,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1195,Z5229,Z1195,Z1195⟩,⟨(R u103 Z2020 103),Z6362,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z3090 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z476,Z4403,Z476,Z476⟩,⟨Z1364,Z5675,Z1364,Z1364⟩,⟨(R u42 Z2244 42),(R Z6532 u64 64),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3463,(R (R Z7434 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7587 u64 64),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4813,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z6118,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2523 49),Z6820,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z182,Z3979,Z182,Z182⟩,⟨(R u84 Z1029 84),Z5006,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1840,(R Z6272 u116 116),Z1840,Z1840⟩,⟨(R u103 Z2832 103),(R (R Z7079 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4145,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u120 Z1237 120),Z5271,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6412,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z7318,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z513,Z4469,Z513,Z513⟩,⟨Z1404,Z5954,Z1404,Z1404⟩,⟨(R Z2290 u106 106),Z6560,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3533,(R (R Z7451 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R Z7741 u104 104),(R u65 Z65 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4843,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6863 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z4016,Z247,Z247⟩,⟨(R u22 Z1098 22),Z5102,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 Z1906 109),(R (R Z6309 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2933 113),Z7111,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4198,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1307,Z5532,Z1307,Z1307⟩,⟨(R (R u42 Z2159 42) u46 46),Z6452,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z3327,(R (R Z7400 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z547,Z4519,Z547,Z547⟩,⟨Z1442,Z5990,Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R Z6600 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3581,(R (R Z7469 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4910,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),Z6196,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2626 u116 116),(R (R Z6939 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z294 u86 86),Z4070,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1152,Z5133,Z1152,Z1152⟩,⟨(R Z1950 u46 46),(R (R Z6334 u16 16) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u63 Z3017 63),(R (R Z7199 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4234,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1347,Z5602,Z1347,Z1347⟩,⟨Z2220,Z6486,Z2220,Z2220⟩,⟨Z3399,(R (R Z7416 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z567,Z4602,Z567,Z567⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6038,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6660 u116 116),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3620,Z7491,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7524,(R u65 Z20 65)⟩,⟨Z607,Z4758,Z607,Z607⟩,⟨(R u93 Z1532 93),Z6086,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3881,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z971 84),Z4980,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,Z6246,Z1828,Z1828⟩,⟨(R u120 Z2763 120),Z7057,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4104,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1199,Z5238,Z1199,Z1199⟩,⟨(R (R u103 Z2024 103) u104 104),Z6374,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨Z1374,Z5712,Z1374,Z1374⟩,⟨Z2251,(R Z6537 u104 104),Z2251,Z2251⟩,⟨Z3488,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7643,(R u1 Z37 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4817,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1643,Z6128,Z1643,Z1643⟩,⟨(R u49 Z2527 49),(R Z6833 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3993,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1038 84) u116 116),Z5016,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1859,Z6284,Z1859,Z1859⟩,⟨(R u120 Z2881 120),Z7084,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z354,Z4150,Z354,Z354⟩,⟨(R u120 Z1247 120),Z5298,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 Z2121 109),(R Z6420 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z7356 u116 116),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z522,Z4475,Z522,Z522⟩,⟨Z1409,Z5964,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R Z6570 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3553,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R Z7757 u116 116),(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z4853,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u42 Z1723 42),Z6164,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2586 49),Z6903,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u22 Z261 22),Z4029,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1105 22),Z5106,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1925,(R (R Z6314 u16 16) u80 80),Z1925,Z1925⟩,⟨(R u62 (R u42 Z2952 42) 62),Z7174,(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨Z385,Z4208,Z385,Z385⟩,⟨Z1315,Z5542,Z1315,Z1315⟩,⟨Z2192,Z6460,Z2192,Z2192⟩,⟨Z3339,(R (R Z7404 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z554,Z4531,Z554,Z554⟩,⟨(R u124 Z1446 124),(R Z5998 u104 104),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2364 109),(R (R Z6608 u104 104) u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3591,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3852,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z923 84),Z4916,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1797 103),(R Z6204 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z298 u86 86),Z4075,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1160,Z5143,Z1160,Z1160⟩,⟨Z1968,(R (R Z6340 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u124 Z3029 124),Z7203,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,Z5612,Z1351,Z1351⟩,⟨Z2229,Z6498,Z2229,Z2229⟩,⟨Z3427,(R (R Z7421 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z574,Z4676,Z574,Z574⟩,⟨(R u93 Z1485 93),Z6048,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u104 104),Z6680,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3641,Z7498,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R Z7546 u116 116),(R u65 Z24 65)⟩,⟨(R Z614 u80 80),Z4770,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1582 93),Z6094,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z174,Z3885,Z174,Z174⟩,⟨(R u84 Z1016 84),Z4986,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1832,Z6254,Z1832,Z1832⟩,⟨(R u63 Z2802 63),(R (R Z7071 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨(R u22 Z1204 22),Z5248,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6388,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7307,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z502,Z4432,Z502,Z502⟩,⟨(R Z1381 u31 31),Z5755,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2260,Z6542,Z2260,Z2260⟩,⟨Z3500,(R (R Z7442 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R (R Z7666 u64 64) u104 104),(R u1 Z41 1)⟩,⟨Z715,Z4827,Z715,Z715⟩,⟨(R Z1656 u80 80),Z6136,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2553 113),Z6846,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4003,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,Z5059,Z1042,Z1042⟩,⟨(R Z1868 u116 116),(R (R Z6296 u16 16) u80 80),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R (R Z2891 u104 104) u116 116) 120),(R Z7089 u116 116),(R u120 (R (R Z2891 u104 104) u116 116) 120),(R u120 (R (R Z2891 u104 104) u116 116) 120)⟩⟩,⟨⟨Z360,Z4155,Z360,Z360⟩,⟨(R u29 Z1267 29),Z5512,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u42 Z2139 42),(R Z6428 u116 116),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u120 Z3310 120),(R Z7369 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z536,Z4494,Z536,Z536⟩,⟨Z1413,(R (R Z5972 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2318 109),Z6576,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3563,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R (R Z7797 u104 104) u116 116),Z88⟩,⟨Z830,Z4863,Z830,Z830⟩,⟨Z1754,(R (R Z6176 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2590 49),Z6925,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u22 Z267 22),Z4051,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1114 22),Z5117,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1936,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1936,Z1936⟩,⟨(R u62 (R u42 Z2965 42) 62),(R (R Z7190 u16 16) u80 80),(R u62 (R u42 Z2965 42) 62),(R u62 (R u42 Z2965 42) 62)⟩⟩,⟨⟨(R Z402 u104 104),Z4215,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1322,Z5554,Z1322,Z1322⟩,⟨Z2205,Z6468,Z2205,Z2205⟩,⟨Z3357,(R (R Z7408 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z558,Z4555,Z558,Z558⟩,⟨Z1451,Z6012,Z1451,Z1451⟩,⟨(R u109 Z2412 109),(R Z6620 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,(R (R Z7480 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z934 u86 86),Z4927,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u103 Z1809 103),(R Z6212 u116 116),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2705 u61 61),Z6949,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z303,Z4081,Z303,Z303⟩,⟨(R Z1170 u31 31),Z5159,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R Z1972 u104 104),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3041,(R Z7209 u116 116),Z3041,Z3041⟩⟩,⟨⟨Z460,Z4381,Z460,Z460⟩,⟨Z1355,Z5653,Z1355,Z1355⟩,⟨Z2236,(R Z6512 u116 116),Z2236,Z2236⟩,⟨Z3451,(R (R Z7425 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z581,Z4738,Z581,Z581⟩,⟨(R u93 Z1490 93),Z6056,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6716 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3649,Z7503,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z7512,(R u1 Z7 1)⟩,⟨(R Z591 u16 16),Z4745,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),(R Z6070 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z6769,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R Z958 u20 20),Z4967,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1821,(R (R Z6233 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2731,Z6955,Z2731,Z2731⟩⟩,⟨⟨Z317,Z4086,Z317,Z317⟩,⟨Z1190,Z5224,Z1190,Z1190⟩,⟨(R u103 Z2015 103),Z6356,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3084 124),(R Z7256 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z471,Z4399,Z471,Z471⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨Z2241,Z6526,Z2241,Z2241⟩,⟨Z3458,(R (R Z7431 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R (R Z7556 u64 64) u116 116),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4775,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,(R (R Z6110 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3975,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1023 84),Z4997,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1837,Z6266,Z1837,Z1837⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4142,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5262,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2048,Z6406,Z2048,Z2048⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7313,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4450,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1396,Z5926,Z1396,Z1396⟩,⟨(R u124 Z2285 124),Z6554,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3527,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R (R Z7706 u104 104) u116 116),(R u65 Z62 65)⟩,⟨Z722,Z4838,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6148 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z6857 u104 104) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4012,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z5064,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1894 u39 39),(R (R Z6305 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2908 49),(R Z7099 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z372,Z4171,Z372,Z372⟩,⟨(R u93 Z1292 93),Z5523,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2156 42),Z6440,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3321,(R (R Z7387 u64 64) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z544,Z4516,Z544,Z544⟩,⟨(R (R Z1437 u20 20) u60 60),Z5984,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z6590,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3572,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3821,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4907,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u106 106),Z6190,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2615 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z4066,Z286,Z286⟩,⟨(R (R u22 Z1121 22) u30 30),Z5128,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R Z1946 u46 46),(R (R (R Z6328 u16 16) u80 80) u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u63 Z3011 63),(R (R Z7195 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4229,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1330 u30 30),Z5593,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2215 u47 47),Z6480,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3392,(R (R Z7413 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z563,Z4572,Z563,Z563⟩,⟨(R u84 Z1456 84),Z6030,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6644,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3617,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,Z7518,(R u1 Z16 1)⟩,⟨Z599,Z4755,Z599,Z599⟩,⟨(R u93 Z1499 93),(R Z6078 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R Z6778 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z163,Z3878,Z163,Z163⟩,⟨(R u84 Z968 84),Z4973,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1825,Z6240,Z1825,Z1825⟩,⟨(R u62 Z2751 62),Z7039,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z325 u39 39),Z4098,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1196,Z5230,Z1196,Z1196⟩,⟨(R u103 Z2021 103),Z6364,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3091 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u42 Z478 42),Z4404,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1368,Z5693,Z1368,Z1368⟩,⟨(R u42 Z2246 42),Z6533,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3464,(R (R Z7435 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7614,(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4814,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z6120,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6823 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3980,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1032 84),Z5007,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1846,Z6276,Z1846,Z1846⟩,⟨(R u120 Z2868 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4146,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1244 84),Z5272,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7323,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,Z4470,Z515,Z515⟩,⟨Z1406,Z5956,Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z6562,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3536,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R (R Z7742 u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4844,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6158,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6872 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u22 Z250 22),Z4025,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u22 Z1099 22),Z5103,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2939 113),Z7124,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4202,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1309,Z5533,Z1309,Z1309⟩,⟨(R (R u42 Z2161 42) u46 46),Z6454,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z3331,(R (R Z7401 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z548,Z4520,Z548,Z548⟩,⟨(R u124 Z1443 124),Z5992,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2328 109),(R Z6602 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3582,(R (R Z7470 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z883,Z4911,Z883,Z883⟩,⟨(R Z1788 u39 39),Z6198,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z6940 u16 16) u80 80) u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z295,Z4071,Z295,Z295⟩,⟨Z1154,Z5138,Z1154,Z1154⟩,⟨Z1956,(R (R Z6336 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u63 Z3018 63),(R (R Z7200 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z429,Z4235,Z429,Z429⟩,⟨Z1348,Z5603,Z1348,Z1348⟩,⟨Z2223,Z6488,Z2223,Z2223⟩,⟨Z3403,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3403,Z3403⟩⟩,⟨⟨Z568,Z4603,Z568,Z568⟩,⟨(R u29 Z1477 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6664 u116 116),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3632,Z7492,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R Z7525 u116 116),(R u65 Z21 65)⟩,⟨Z611,Z4759,Z611,Z611⟩,⟨(R (R Z1552 u86 86) u126 126),Z6088,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2511 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3882,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z979,Z4981,Z979,Z979⟩,⟨Z1829,Z6248,Z1829,Z1829⟩,⟨(R u120 Z2772 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z331,Z4122,Z331,Z331⟩,⟨Z1200,Z5241,Z1200,Z1200⟩,⟨(R (R u103 Z2025 103) u104 104),Z6376,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7300 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z496,Z4427,Z496,Z496⟩,⟨Z1375,Z5719,Z1375,Z1375⟩,⟨(R u42 Z2253 42),(R Z6538 u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3489,(R (R Z7439 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R Z7644 u104 104),(R u1 Z38 1)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4820,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R Z1653 u80 80),Z6130,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2529 49),(R Z6840 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3994,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1039 84) u116 116),Z5023,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6288,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 (R (R Z2887 u104 104) u116 116) 120),Z7085,(R u120 (R (R Z2887 u104 104) u116 116) 120),(R u120 (R (R Z2887 u104 104) u116 116) 120)⟩⟩,⟨⟨Z356,Z4151,Z356,Z356⟩,⟨Z1254,Z5509,Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6422,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7361 u64 64),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z524,Z4476,Z524,Z524⟩,⟨Z1410,Z5968,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R Z6572 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3555,(R (R Z7458 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R Z7769 u104 104),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),Z4854,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,Z6170,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z6909 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z262,Z4031,Z262,Z262⟩,⟨(R u22 Z1107 22),Z5109,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1927,(R (R Z6316 u16 16) u80 80),Z1927,Z1927⟩,⟨(R u62 Z2953 62),Z7177,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z391,Z4210,Z391,Z391⟩,⟨Z1316,Z5545,Z1316,Z1316⟩,⟨Z2197,(R Z6462 u104 104),Z2197,Z2197⟩,⟨Z3351,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z555,Z4534,Z555,Z555⟩,⟨(R u84 Z1447 84),(R Z6000 u104 104),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6612 u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3593,(R (R (R Z7476 u16 16) u80 80) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3853,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z924 84),Z4923,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1798 103),Z6206,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6946,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z299 u86 86),Z4077,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1161,Z5148,Z1161,Z1161⟩,⟨Z1969,(R (R Z6341 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u124 Z3033 124),Z7204,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4373,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z5619,Z1352,Z1352⟩,⟨Z2230,Z6500,Z2230,Z2230⟩,⟨Z3430,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z575,Z4733,Z575,Z575⟩,⟨(R u93 Z1486 93),Z6050,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6692,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3642,Z7499,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7548,(R u65 Z25 65)⟩,⟨Z615,Z4771,Z615,Z615⟩,⟨(R u93 Z1590 93),Z6096,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3886,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1017 84),Z4991,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,Z6256,Z1833,Z1833⟩,⟨(R u63 Z2805 63),(R (R Z7072 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z335 103),Z4135,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1209,Z5249,Z1209,Z1209⟩,⟨(R u103 Z2029 103),Z6392,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7308,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z506,Z4434,Z506,Z506⟩,⟨(R Z1382 u31 31),Z5756,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u124 Z2274 124),Z6544,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3501,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7669,(R u1 Z42 1)⟩,⟨(R Z718 u80 80),Z4828,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1657 u80 80),(R Z6138 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2554 113),(R Z6848 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 (R u22 Z1044 22) 29),Z5060,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6298 u16 16) u80 80),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 (R (R Z2892 u104 104) u116 116) 120),Z7092,(R u120 (R (R Z2892 u104 104) u116 116) 120),(R u120 (R (R Z2892 u104 104) u116 116) 120)⟩⟩,⟨⟨Z363,Z4166,Z363,Z363⟩,⟨Z1278,Z5515,Z1278,Z1278⟩,⟨(R u42 Z2146 42),Z6432,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3317,(R Z7370 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z539,Z4495,Z539,Z539⟩,⟨Z1414,Z5974,Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R Z6578 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3564,(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R (R Z7806 u104 104) u116 116),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4870,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1757,Z6180,Z1757,Z1757⟩,⟨(R u49 Z2591 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4054,Z275,Z275⟩,⟨(R (R u22 Z1116 22) u30 30),Z5118,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1937,(R (R Z6321 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u124 Z2976 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4216,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1323,Z5572,Z1323,Z1323⟩,⟨Z2209,(R Z6470 u116 116),Z2209,Z2209⟩,⟨Z3359,(R (R Z7409 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z559,Z4556,Z559,Z559⟩,⟨(R u124 Z1452 124),Z6016,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6630 u116 116),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3613,(R (R Z7481 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z4928,Z936,Z936⟩,⟨Z1815,Z6216,Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z6950,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,Z4082,Z305,Z305⟩,⟨(R Z1172 u31 31),Z5160,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R Z1973 u104 104),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3051 u127 127),Z7216,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4382,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1356,Z5654,Z1356,Z1356⟩,⟨Z2237,Z6516,Z2237,Z2237⟩,⟨Z3452,(R (R (R Z7426 u16 16) u80 80) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z585,Z4739,Z585,Z585⟩,⟨(R u93 Z1491 93),Z6060,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6733 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3651,Z7505,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3671,Z7513,(R u1 Z10 1)⟩,⟨Z593,Z4746,Z593,Z593⟩,⟨(R u93 Z1496 93),(R Z6072 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2500 49),Z6770,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z148,Z3875,Z148,Z148⟩,⟨(R Z959 u20 20),Z4968,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1822,(R (R Z6234 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2734,Z6956,Z2734,Z2734⟩⟩,⟨⟨Z321,Z4087,Z321,Z321⟩,⟨Z1191,Z5225,Z1191,Z1191⟩,⟨(R u103 Z2016 103),Z6358,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3085 124),(R Z7265 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u42 Z472 42),Z4401,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1362,Z5667,Z1362,Z1362⟩,⟨Z2242,Z6528,Z2242,Z2242⟩,⟨Z3460,(R (R Z7432 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7567,(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4778,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R Z6112 u16 16) u80 80),(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R (R Z1627 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2521 113),Z6809,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z3976,Z180,Z180⟩,⟨(R u84 Z1026 84),Z5002,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1838,Z6268,Z1838,Z1838⟩,⟨(R u120 Z2820 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨(R (R Z2053 u39 39) u56 56),Z6408,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z7314 u116 116),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),Z4451,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1401,Z5938,Z1401,Z1401⟩,⟨(R u124 Z2287 124),Z6556,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3528,(R (R Z7448 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R Z7731 u64 64),(R u65 Z63 65)⟩,⟨Z724,Z4839,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2574 u116 116),(R Z6861 u104 104),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z4013,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u86 86),Z5067,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2921 113),Z7100,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4172,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1293 93),Z5526,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6442,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z3323,(R (R Z7398 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z545,Z4517,Z545,Z545⟩,⟨Z1440,Z5986,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6592,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3574,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3822,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4908,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u106 106),Z6192,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z288,Z4067,Z288,Z288⟩,⟨Z1148,Z5129,Z1148,Z1148⟩,⟨(R Z1948 u46 46),(R (R Z6330 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u63 Z3012 63),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4230,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5598,Z1341,Z1341⟩,⟨Z2217,Z6482,Z2217,Z2217⟩,⟨Z3393,(R (R Z7414 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z564,Z4597,Z564,Z564⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6034,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6648,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3618,Z7489,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7520,(R u1 Z18 1)⟩,⟨Z600,Z4756,Z600,Z600⟩,⟨(R u93 Z1527 93),(R Z6080 u116 116),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3879,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z969 84),Z4974,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1826,Z6242,Z1826,Z1826⟩,⟨(R u62 (R u22 Z2752 22) 62),Z7042,(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨Z328,Z4099,Z328,Z328⟩,⟨Z1197,Z5236,Z1197,Z1197⟩,⟨(R u103 Z2022 103),Z6366,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3094 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨Z1369,Z5708,Z1369,Z1369⟩,⟨Z2247,Z6534,Z2247,Z2247⟩,⟨Z3465,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z7633,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4815,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z6122,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2525 49),Z6829,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3982,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1036 84),Z5012,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1848,Z6280,Z1848,Z1848⟩,⟨(R u120 Z2870 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z347,Z4147,Z347,Z347⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5279,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6416,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7354 u104 104),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,Z4471,Z518,Z518⟩,⟨Z1407,Z5960,Z1407,Z1407⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6564,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3538,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R Z7746 u104 104),(R u65 Z67 65)⟩,⟨Z767,Z4849,Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u22 Z255 22),Z4026,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1101 22),Z5104,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6312 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2942,Z7154,Z2942,Z2942⟩⟩,⟨⟨Z380,Z4203,Z380,Z380⟩,⟨Z1310,Z5536,Z1310,Z1310⟩,⟨(R (R u42 Z2162 42) u46 46),Z6456,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨Z3333,(R (R Z7402 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z550,Z4529,Z550,Z550⟩,⟨(R u84 Z1444 84),Z5994,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2357 109),(R Z6604 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3585,(R (R Z7471 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z900 22),Z4912,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z1789,Z6200,Z1789,Z1789⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6943 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z296 u86 86),Z4073,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1155,Z5139,Z1155,Z1155⟩,⟨Z1957,(R (R Z6337 u16 16) u80 80),Z1957,Z1957⟩,⟨(R Z3023 u60 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5608,Z1349,Z1349⟩,⟨Z2224,Z6494,Z2224,Z2224⟩,⟨Z3422,(R (R Z7419 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z569,Z4604,Z569,Z569⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R Z6044 u16 16) u80 80),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩,⟨Z2467,(R Z6668 u116 116),Z2467,Z2467⟩,⟨Z3633,Z7494,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7532,(R u65 Z22 65)⟩,⟨(R Z612 u80 80),Z4762,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),Z6090,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z3883,Z172,Z172⟩,⟨Z980,Z4982,Z980,Z980⟩,⟨Z1830,Z6250,Z1830,Z1830⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z7069 u16 16) u80 80),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z332,Z4123,Z332,Z332⟩,⟨Z1201,Z5242,Z1201,Z1201⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6380 u116 116),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u124 Z3101 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z497,Z4430,Z497,Z497⟩,⟨Z1376,Z5720,Z1376,Z1376⟩,⟨(R u42 Z2255 42),(R Z6540 u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3495,(R (R Z7440 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7646 u116 116),(R u1 Z39 1)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4821,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1654,Z6132,Z1654,Z1654⟩,⟨(R u49 Z2531 49),Z6841,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z3998,Z189,Z189⟩,⟨(R (R u84 Z1040 84) u116 116),Z5024,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1866 u104 104),(R (R Z6293 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R Z2888 u116 116) 120),Z7086,(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨Z357,Z4152,Z357,Z357⟩,⟨(R u29 Z1255 29),Z5510,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6424,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7362 u104 104),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z525,Z4478,Z525,Z525⟩,⟨Z1411,(R (R Z5969 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u109 Z2316 109),Z6573,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3559,(R (R Z7459 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R (R Z7770 u104 104) u116 116),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),Z4859,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1750,(R (R Z6173 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u49 Z2588 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u22 Z263 22),Z4032,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1108 22),Z5110,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1930,(R (R (R Z6317 u16 16) u80 80) u104 104),Z1930,Z1930⟩,⟨(R u62 (R u42 Z2963 42) 62),(R (R Z7188 u16 16) u80 80),(R u62 (R u42 Z2963 42) 62),(R u62 (R u42 Z2963 42) 62)⟩⟩,⟨⟨(R Z400 u80 80),Z4211,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1317,Z5546,Z1317,Z1317⟩,⟨Z2198,(R Z6464 u104 104),Z2198,Z2198⟩,⟨Z3352,(R (R Z7406 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z556,Z4535,Z556,Z556⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6004,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2409 109),(R Z6614 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3594,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z925 84),Z4924,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1800,Z6208,Z1800,Z1800⟩,⟨(R u49 Z2682 49),Z6947,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,⟨Z1167,Z5151,Z1167,Z1167⟩,⟨Z1970,(R (R Z6342 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u124 Z3034 124),Z7206,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z455,Z4377,Z455,Z455⟩,⟨Z1353,Z5620,Z1353,Z1353⟩,⟨Z2232,(R Z6504 u104 104),Z2232,Z2232⟩,⟨Z3433,(R (R Z7423 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z579,Z4734,Z579,Z579⟩,⟨(R u93 Z1488 93),Z6052,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2484 u80 80),Z6696,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3644,(R Z7500 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,Z7550,(R u65 Z26 65)⟩,⟨(R Z616 u80 80),Z4772,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1591 93),Z6106,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z3939,Z176,Z176⟩,⟨(R u84 Z1018 84),Z4992,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,Z6260,Z1834,Z1834⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7073 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z336 103),Z4137,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u22 Z1215 22),Z5253,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2041,Z6396,Z2041,Z2041⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7309,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z507 u106 106),Z4435,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1383 u31 31),Z5774,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2275,(R Z6546 u116 116),Z2275,Z2275⟩,⟨Z3503,(R (R Z7444 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R Z7689 u104 104),(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z4829,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1658 u80 80),(R Z6140 u104 104),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2555 113),Z6849,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4007,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z5061,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z6300 u16 16) u80 80),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2895 49),Z7093,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z365,Z4167,Z365,Z365⟩,⟨(R u93 Z1281 93),Z5516,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u42 Z2150 42),Z6434,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3318,(R (R Z7371 u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z541,Z4496,Z541,Z541⟩,⟨Z1416,Z5976,Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R Z6580 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3566,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3808,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4871,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u106 106),Z6182,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2612 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z4055,Z277,Z277⟩,⟨(R (R u22 Z1117 22) u30 30),Z5121,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z1940,(R (R Z6324 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u124 Z2987 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4217,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1327,Z5587,Z1327,Z1327⟩,⟨(R Z2210 u47 47),(R Z6472 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3382,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z560,Z4567,Z560,Z560⟩,⟨(R u84 Z1453 84),Z6018,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2421 109),(R Z6632 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3614,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z953,Z4931,Z953,Z953⟩,⟨Z1818,Z6220,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z6952,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z306,Z4083,Z306,Z306⟩,⟨Z1180,Z5178,Z1180,Z1180⟩,⟨(R Z1974 u104 104),Z6350,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 Z3079 124),Z7227,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z465,Z4385,Z465,Z465⟩,⟨Z1357,Z5657,Z1357,Z1357⟩,⟨Z2238,Z6520,Z2238,Z2238⟩,⟨Z3454,(R (R Z7427 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z587 u16 16),Z4740,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1492 93),Z6062,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3652,(R Z7506 u116 116),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39339 ok39339)
