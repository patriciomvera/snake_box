import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s21831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841538447507508) (lf 57349) (lf 57349)) (node (lf 1482931) (lf 9150548940839411433544) (lf 1482931) (lf 1482931)) (node (lf 135804653068487) (lf 127553281785876) (lf 135804653068487) (lf 135804653068487)) (lf 66528306044981)) (node (node (lf 1155085) (lf 14362001443) (lf 1155085) (lf 1155085)) (node (lf 1466539) (lf 137999715532836) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 12348489776) (lf 778327) (lf 778327)) (lf 136905574121656)) (node (node (lf 117657878806662) (lf 9150503880653881835548) (lf 117657878806662) (lf 117657878806662)) (node (lf 12027736550504451858498) (lf 16846274670) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257831) (lf 134156257230956) (lf 15638257831) (lf 15638257831)) (lf 3391803)) (node (node (lf 12416508041) (lf 8855337970971087274030) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082885) (lf 107761535320076) (lf 114912724082885) (lf 114912724082885)) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 1597587) (lf 900825489529700416) (lf 1597587) (lf 1597587)) (node (lf 134702322458773) (lf 138552827412566) (lf 134702322458773) (lf 134702322458773)) (node (lf 991317) (lf 108861718052886) (lf 991317) (lf 991317)) (lf 139104664330421)) (node (node (lf 1171471) (lf 17046986878) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 138001057775664) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 15838576688) (lf 1990885) (lf 1990885)) (lf 2089087)) (node (node (lf 1279072875734867980) (lf 7084360466799689891884) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 5436416071) (lf 8707538817509052563464) (lf 5436416071) (lf 5436416071)) (lf 13282196226605860044872) (lf 3293511)) (node (node (lf 11611234443) (lf 9371810779537410097204) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 8781325797102559870990) (lf 1712209) (lf 1712209)) (lf 132507192090799) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 1135012667535679552) (lf 11074183301) (lf 11074183301)) (node (lf 855785096216887446) (lf 10402988040) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2056415) (lf 1044925280483147812) (lf 2056415) (lf 2056415)) (lf 16712130803)) (node (node (lf 5436219405) (lf 1135024764781297750) (lf 5436219405) (lf 5436219405)) (node (lf 1441187619047702584) (lf 1130537659237564472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 8560181070686570725444) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 417827) (lf 8265042159511796252716) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 107761266884616) (lf 114912455614661) (lf 114912455614661)) (lf 7449976939) (lf 3318163)) (node (node (lf 95119165653132) (lf 9371909858729212428340) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 101164599672846) (lf 1728595) (lf 1728595)) (lf 62129856913489) (lf 11543273516))) (node (node (node (lf 13355835527) (lf 13690830915) (lf 13355835527) (lf 13355835527)) (node (lf 2039993) (lf 137998239137806) (lf 2039993) (lf 2039993)) (node (lf 8389369885) (lf 127554355527716) (lf 8389369885) (lf 8389369885)) (lf 8121147509)) (node (node (lf 46732801187861) (lf 1144050653250650179) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412128261) (lf 13288824902) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 130855172161606) (lf 15369543845) (lf 15369543845)) (lf 3227941)) (node (node (lf 125906229502117) (lf 9150666019036560490540) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328511995280900106) (lf 78074720927756) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 68726792429645) (lf 3244399)) (node (node (lf 855780147877691534) (lf 9150666030031676768320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330671253) (lf 82473304375316) (lf 121510330671253) (lf 121510330671253)) (lf 132507124957392) (lf 954858789453594670)))) (node (node (node (node (lf 1138821) (lf 954862087988478004) (lf 1138821) (lf 1138821)) (node (lf 1990835) (lf 117661435084876) (lf 1990835) (lf 1990835)) (node (lf 1108007568553951430) (lf 7231862349700968775702) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 112434528969722038816768052)) (node (node (lf 5167751181) (lf 15033172035) (lf 5167751181) (lf 5167751181)) (node (lf 2056347) (lf 16845668388) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 1044943972181000240) (lf 17114587351) (lf 17114587351)) (lf 2089211)) (node (node (lf 3825393673) (lf 136349911810076) (lf 3825393673) (lf 3825393673)) (node (lf 127008023060679) (lf 7231754255613330292744) (lf 127008023060679) (lf 127008023060679)) (lf 16577781959) (lf 3440961)) (node (node (lf 15637880997) (lf 117659421818926) (lf 15637880997) (lf 15637880997)) (node (lf 121510062301381) (lf 8707800028486463782924) (lf 121510062301381) (lf 121510062301381)) (lf 9298240007368016167084) (lf 3359103))) (node (node (node (lf 2483134469) (lf 12886237248) (lf 2483134469) (lf 2483134469)) (node (lf 1098979476296204436) (lf 139654083887216) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 991305) (lf 127553416003606) (lf 991305) (lf 991305)) (lf 9298276040563618382004)) (node (node (lf 95667109314694) (lf 1008922877850550356) (lf 95667109314694) (lf 95667109314694)) (node (lf 516143) (lf 138004279394352) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 7305793459875714990136) (lf 1990887) (lf 1990887)) (lf 1148555360443678942)) (node (node (lf 157236471185422) (lf 9150395803058917769260) (lf 157236471185422) (lf 157236471185422)) (node (lf 4899528713) (lf 8707601867903835865096) (lf 4899528713) (lf 4899528713)) (lf 16712016103) (lf 3391821)) (node (node (lf 8633859947400709554314) (lf 8265042163909842763828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223437) (lf 7231862345302922264590) (lf 6510223437) (lf 6510223437)) (lf 140203773485231) (lf 1080953531236483100))) (node (node (node (lf 2617319431) (lf 13423108168) (lf 2617319431) (lf 2617319431)) (node (lf 1107989974287171734) (lf 1130484879725854732) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2056395) (lf 101166076067876) (lf 2056395) (lf 2056395)) (lf 16712130791)) (node (node (lf 1225023082331226124) (lf 1135030262339436640) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12953575609) (lf 1130533261996294212) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 114362363281476) (lf 7852564549) (lf 7852564549)) (lf 3391773)) (node (node (lf 1466531) (lf 9371846803936382615596) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 9002902895471056437256) (lf 114912455614601) (lf 114912455614601)) (lf 15906726059) (lf 3490145)) (node (node (lf 129753983254668) (lf 8265042170506912530496) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 107761669537806) (lf 14295916691) (lf 14295916691)) (lf 62129722695729) (lf 1116987276527599660))) (node (node (node (lf 73733) (lf 954875284275494988) (lf 73733) (lf 73733)) (node (lf 16711688377) (lf 1130493676355878932) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 828753594659766310) (lf 15101304989) (lf 15101304989)) (lf 8121131113)) (node (node (lf 117110136348821) (lf 94568469331996) (lf 117110136348821) (lf 117110136348821)) (node (lf 97926681115943859833552900) (lf 1130537660848177232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 8781695128555888640080) (lf 7986815079) (lf 7986815079)) (lf 3162407)) (node (node (lf 1324083581831888902) (lf 98967723868206) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1679437) (lf 675616913140924428) (lf 1679437) (lf 1679437)) (lf 132507057873101) (lf 3408241)) (node (node (lf 8781505959233624260750) (lf 112163608428616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 91269397528596) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577896691) (lf 1008901984982138926)))) (node (node (node (node (lf 1138823) (lf 1008913530995081268) (lf 1138823) (lf 1138823)) (node (lf 64325255864357) (lf 139651667968076) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 10066722838) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664576213)) (node (node (lf 95118293049477) (lf 16107724912) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575901) (lf 1130512369261789222) (lf 4362575901) (lf 4362575901)) (node (lf 15101321425) (lf 1044949469739221040) (lf 15101321425) (lf 15101321425)) (lf 14020088513050675347516)) (node (node (lf 466965) (lf 7084333445201925619756) (lf 466965) (lf 466965)) (node (lf 1035937878814244998) (lf 7231763262812585050120) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 66528037642343) (lf 3547567)) (node (node (lf 127555698213028) (lf 139649654702126) (lf 127555698213028) (lf 127555698213028)) (node (lf 130306960629957) (lf 129751768203276) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007367613317292) (lf 3539327))) (node (node (node (lf 4630814725) (lf 963875884313002048) (lf 4630814725) (lf 4630814725)) (node (lf 12819308695) (lf 9150666041026793046100) (lf 12819308695) (lf 12819308695)) (node (lf 778315) (lf 135249997512726) (lf 778315) (lf 778315)) (lf 2023543)) (node (node (lf 11678113926) (lf 1117009263874179139) (lf 11678113926) (lf 11678113926)) (node (lf 12953575599) (lf 138005219033136) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 108863999754296) (lf 1925315) (lf 1925315)) (lf 9408965512754617893054)) (node (node (lf 15101075613) (lf 7896071249239915102252) (lf 15101075613) (lf 15101075613)) (node (lf 44535120437257) (lf 891787497708060680) (lf 44535120437257) (lf 44535120437257)) (lf 136904835899593) (lf 3178833)) (node (node (lf 59926672416781) (lf 112162266251316) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716473473078755400) (lf 91268994875406) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1080995317913796782) (lf 1116978477548462108))) (node (node (node (lf 4764917767) (lf 963880277192015939) (lf 4764917767) (lf 4764917767)) (node (lf 66524816023605) (lf 1130533258238197772) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321741) (lf 9076680879959936892964) (lf 6510321741) (lf 6510321741)) (lf 16577880279)) (node (node (lf 12013707411) (lf 1135039058432458864) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 13154607172) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 130855037943876) (lf 16443580645) (lf 16443580645)) (lf 3522845)) (node (node (lf 10773348927598900822020) (lf 117659287601196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595131529) (lf 114358336749576) (lf 128106595131529) (lf 128106595131529)) (lf 9224444023324234301610) (lf 3260771)) (node (node (lf 61026184060967) (lf 9371864829330008408128) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 108861181181966) (lf 1744981) (lf 1744981)) (lf 13577312604388730732592) (lf 1144008871808360492))) (node (node (node (lf 109960357789828) (lf 1117004868713644108) (lf 109960357789828) (lf 109960357789828)) (node (lf 516147) (lf 1130512368053829652) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 107763280150566) (lf 16980353229) (lf 16980353229)) (lf 136905775554793)) (node (node (lf 954862087049461892) (lf 9150368772665060474908) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377215173) (lf 1130533264412213352) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 130855843250256) (lf 7449927751) (lf 7449927751)) (lf 3326247)) (node (node (lf 1433767) (lf 7896071250339426730030) (lf 1433767) (lf 1433767)) (node (lf 59928820162573) (lf 91268860657676) (lf 59928820162573) (lf 59928820162573)) (lf 130307900154029) (lf 3252619)) (node (node (lf 4362477615) (lf 117661166649416) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 8560117993903508357140) (lf 1761367) (lf 1761367)) (lf 16577880243) (lf 1116988373153112110)))) (node (node (node (node (lf 1204363) (lf 1135006073083625524) (lf 1204363) (lf 1204363)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (node (lf 712777) (lf 8560117995003019984918) (lf 712777) (lf 712777)) (lf 136905641205973)) (node (node (lf 918820095354028164) (lf 16644595832) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8389107765) (lf 1130534359494672422) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 1062977062656868400) (lf 942183) (lf 942183)) (lf 139105000128748)) (node (node (lf 1269907) (lf 8855220876281263800364) (lf 1269907) (lf 1269907)) (node (lf 44535120453701) (lf 78074452492296) (lf 44535120453701) (lf 44535120453701)) (lf 108807751488355205487820872) (lf 3293509)) (node (node (lf 1400875) (lf 9298239972726016966702) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 666610813397794830) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826572574767) (lf 900805692213452828))) (node (node (node (lf 13221568645) (lf 1080971125838446656) (lf 13221568645) (lf 13221568645)) (node (lf 16577405079) (lf 137997836484616) (lf 16577405079) (lf 16577405079)) (node (lf 1810635) (lf 91270471270436) (lf 1810635) (lf 1810635)) (lf 69826975260759)) (node (node (lf 3288457225) (lf 1080981569252753494) (lf 3288457225) (lf 3288457225)) (node (lf 17114325167) (lf 1130512370469748792) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 129754720993336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 1835200) (lf 9371810775139363586092) (lf 1835200) (lf 1835200)) (node (lf 7047094345) (lf 7305793433487435923464) (lf 7047094345) (lf 7047094345)) (lf 16712081641) (lf 3391835)) (node (node (lf 90673421238059478307651596) (lf 131953475846196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353737) (lf 1098956382188994574) (lf 132506252353737) (lf 132506252353737)) (lf 1974385) (lf 783720904101576748))) (node (node (node (lf 11208302727) (lf 1135017065582231619) (lf 11208302727) (lf 11208302727)) (node (lf 1515701) (lf 10403020812) (lf 1515701) (lf 1515701)) (node (lf 8389369941) (lf 9002902910864219226148) (lf 8389369941) (lf 8389369941)) (lf 16577781975)) (node (node (lf 1220629) (lf 1144046259834699888) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 1130531063107223622) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 114362497499206) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 15369347237) (lf 139649520484396) (lf 15369347237) (lf 15369347237)) (node (lf 8560226109437932765320) (lf 129751499767816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129722662989) (lf 3211625)) (node (node (lf 91277957943850287122169870) (lf 136352327729216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 127552879132686) (lf 64327135043605) (lf 64327135043605)) (lf 132507057856721) (lf 11677319203))) (node (node (node (lf 11476787339) (lf 1144026463994478659) (lf 11476787339) (lf 11476787339)) (node (lf 1564851) (lf 137998776008726) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 130853024677926) (lf 6510338135) (lf 6510338135)) (lf 136905708437736)) (node (node (lf 188423) (lf 7527172387765978988572) (lf 188423) (lf 188423)) (node (lf 8412634141899923931268) (lf 1130537662727225452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 9003074085033454960744) (lf 6912794663) (lf 6912794663)) (lf 3457325)) (node (node (lf 11745419399) (lf 7527172397661583638574) (lf 11745419399) (lf 11745419399)) (node (lf 100344827885064449117683724) (lf 101164465455116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104396091597) (lf 3187075)) (node (node (lf 62126769446957) (lf 138551887888456) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 108861583835156) (lf 65426780905495) (lf 65426780905495)) (lf 66528306159669) (lf 864790088998453300))))) (node (node (node (node (node (lf 548871) (lf 12080021539) (lf 548871) (lf 548871)) (node (lf 12148170899) (lf 9298167929425630068808) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 134150351650836) (lf 122609976533143) (lf 122609976533143)) (lf 66528305913909)) (node (node (lf 5167489029) (lf 14362632278) (lf 5167489029) (lf 5167489029)) (node (lf 2056371) (lf 1130504672546062372) (lf 2056371) (lf 2056371)) (node (lf 1040479) (lf 891820483057057840) (lf 1040479) (lf 1040479)) (lf 1024123)) (node (node (lf 1543675913) (lf 116558702215196) (lf 1543675913) (lf 1543675913)) (node (lf 12027736542807803314182) (lf 1130538762775740532) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 135255768875116) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 15637880999) (lf 9298059828740921819182) (lf 15637880999) (lf 15637880999)) (node (lf 130306155323595) (lf 8560181039900245147660) (lf 130306155323595) (lf 130306155323595)) (lf 130307497500845) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 900825483422752832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828761849185206420) (lf 139652339056726) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120967241) (lf 9076734915458884042774) (lf 8120967241) (lf 8120967241)) (lf 134705544077493)) (node (node (lf 122891) (lf 17046683715) (lf 122891) (lf 122891)) (node (lf 4362592303) (lf 138001863180336) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 15972810800) (lf 1876163) (lf 1876163)) (lf 14093884496544902398014)) (node (node (lf 10537312397) (lf 7379508371979579588652) (lf 10537312397) (lf 10537312397)) (node (lf 57729796874311) (lf 82472499068936) (lf 57729796874311) (lf 57729796874311)) (lf 13282196226605860028488) (lf 3342663)) (node (node (lf 15772000427) (lf 7527172400960118521908) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418185) (lf 82472901722126) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735783) (lf 954852741669879836))) (node (node (node (lf 13221666949) (lf 1144019869408149568) (lf 13221666949) (lf 13221666949)) (node (lf 1107989974287270054) (lf 16845438984) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826971) (lf 1107975676205858852) (lf 1826971) (lf 1826971)) (lf 140204444672215)) (node (node (lf 5436219401) (lf 1135024762163740739) (lf 5436219401) (lf 5436219401)) (node (lf 1441187619047702576) (lf 1130538758749208632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 8707755023276515573828) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 1351843) (lf 8855337969871575646252) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 7674737322161552801800) (lf 128106595147973) (lf 128106595147973)) (lf 7449960523) (lf 3375457)) (node (node (lf 129753983303844) (lf 9372062981116543303732) (lf 129753983303844) (lf 129753983303844)) (node (lf 5839167571) (lf 7305793436785970806798) (lf 5839167571) (lf 5839167571)) (lf 62129856913457) (lf 954857689941966892))) (node (node (node (lf 13355901063) (lf 13691805772) (lf 13355901063) (lf 13355901063)) (node (lf 12953526453) (lf 1130511268139532302) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 129753378816036) (lf 15101305045) (lf 15101305045)) (lf 8121147497)) (node (node (lf 99516339626131) (lf 1144052854756982908) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926681115943860034904130) (lf 16845946950) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 134153707094086) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260709)) (node (node (lf 125906229436549) (lf 9298239971626505338924) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772262603) (lf 666609713886167052) (lf 15772262603) (lf 15772262603)) (lf 68726792233005) (lf 3285391)) (node (node (lf 1071961176664260774) (lf 9298239982621621616704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 7305649324896429572116) (lf 134704470204565) (lf 134704470204565)) (lf 132506990739664) (lf 954858784151855150)))) (node (node (node (node (lf 1204357) (lf 954862082686738484) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 7305649325995941199894) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104933028083)) (node (node (lf 42334217805837) (lf 15033983072) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004372394033306) (lf 137999849750566) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 139653010940118) (lf 1062958370958917680) (lf 139653010940118) (lf 139653010940118)) (lf 2056435)) (node (node (lf 188425) (lf 138548935098396) (lf 188425) (lf 188425)) (node (lf 118210990497927) (lf 7305541231908302716936) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 3473729)) (node (node (lf 15637717129) (lf 131953073193006) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323589) (lf 9002947933666353479692) (lf 130306155323589) (lf 130306155323589)) (lf 8855504637150434525356) (lf 3383707))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (node (lf 12416606375) (lf 138555109113976) (lf 12416606375) (lf 12416606375)) (node (lf 12691900407449786155080) (lf 129752439291926) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 9150688575524852891828)) (node (node (lf 9597698182) (lf 1080980466318344259) (lf 9597698182) (lf 9597698182)) (node (lf 8523341871) (lf 138004547862576) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 8707746009480191049784) (lf 1892547) (lf 1892547)) (lf 1148555360443678910)) (node (node (lf 157236471513110) (lf 7379562415175108132908) (lf 157236471513110) (lf 157236471513110)) (node (lf 57729259986953) (lf 90169080578056) (lf 57729259986953) (lf 57729259986953)) (lf 15638257865) (lf 3457357)) (node (node (lf 1417261) (lf 8855337974269622157364) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 9076536752677232869390) (lf 7583965261) (lf 7583965261)) (lf 140203773452463) (lf 1080949679992627228))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 2617368583) (lf 2617368583)) (node (lf 1107989973884518550) (lf 1130493675819008012) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1663131) (lf 7305793448880598712356) (lf 1663131) (lf 1663131)) (lf 16712130775)) (node (node (lf 1225023082331226120) (lf 1117024659922944112) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12953567416) (lf 1130534361507938372) (lf 12953567416) (lf 12953567416)) (node (lf 7852564517) (lf 127556503011396) (lf 7852564517) (lf 7852564517)) (lf 3440925)) (node (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 108860778528776) (lf 128106595147913) (lf 128106595147913)) (lf 16040943819) (lf 3514795)) (node (node (lf 1433647) (lf 8855337980866691924032) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 7674737325460087685134) (lf 16309215443) (lf 16309215443)) (lf 62129722499121) (lf 1116987273641484332))) (node (node (node (lf 598025) (lf 963882476215304259) (lf 598025) (lf 598025)) (node (lf 516157) (lf 1130494775867523092) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 11140464678) (lf 14832804045) (lf 14832804045)) (lf 66528306077753)) (node (node (lf 810733704834072708) (lf 9150359765465805717532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 117111747322053) (lf 1130538760359821392) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 127557308317776) (lf 7047274567) (lf 7047274567)) (lf 3211559)) (node (node (lf 1324114368627269666) (lf 9150395804158429397038) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 59928820162635) (lf 82472767504396) (lf 59928820162635) (lf 59928820162635)) (lf 132507057873069) (lf 3457393)) (node (node (lf 35737416622125) (lf 7822338331533634011208) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098995421161226388) (lf 1098959680723877908) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443662547) (lf 1080959579020197934)))) (node (node (node (node (lf 1204359) (lf 1080962874132160564) (lf 1204359) (lf 1204359)) (node (lf 64325255864341) (lf 9298113888429124780108) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 7231952421693516349462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104933028069)) (node (node (lf 112710479093893) (lf 16643981347) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389140541) (lf 1130517866820010022) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 1062963868517138480) (lf 15101305041) (lf 15101305041)) (lf 14020088513050675216444)) (node (node (lf 466953) (lf 7379481350381815316524) (lf 466953) (lf 466953)) (node (lf 8486466154191170060422) (lf 7305550239107557474312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129454243913) (lf 3178821)) (node (node (lf 127554490237064) (lf 8855392014166615818286) (lf 127554490237064) (lf 127554490237064)) (node (lf 130305886822541) (lf 130851279847436) (lf 130305886822541) (lf 130305886822541)) (lf 1957999) (lf 783715955829489692))) (node (node (node (lf 9463472261) (lf 963875879145463872) (lf 9463472261) (lf 9463472261)) (node (lf 16577454265) (lf 9298276022413756923988) (lf 16577454265) (lf 16577454265)) (node (lf 12765696389844770111562) (lf 747687701318516772) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 69827109511283)) (node (node (lf 1006739465) (lf 1135023665269669972) (lf 1006739465) (lf 1006739465)) (node (lf 17114341567) (lf 1269808) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 8707800052675719594040) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 1573020) (lf 8855301941074556616748) (lf 1573020) (lf 1573020)) (node (lf 7047028805) (lf 9127198728) (lf 7047028805) (lf 7047028805)) (lf 16712016101) (lf 3408215)) (node (node (lf 59926403915789) (lf 7822338320538517733428) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556937) (lf 828740400520232974) (lf 123709085556937) (lf 123709085556937)) (lf 1144046262788374702) (lf 1134996726765027356))) (node (node (node (lf 4765048839) (lf 1080973869248479299) (lf 4765048839) (lf 4765048839)) (node (lf 8120639541) (lf 1130534357749841932) (lf 8120639541) (lf 8120639541)) (node (lf 8389402717) (lf 107763145932836) (lf 8389402717) (lf 8389402717)) (lf 140204310323415)) (node (node (lf 12013723795) (lf 1135039060579942512) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 13154345028) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 134153572876356) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 88255274414894044026257412) (lf 131952938975276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035209) (lf 8707908112678497615880) (lf 128107132035209) (lf 128107132035209)) (lf 1941613) (lf 3309923)) (node (node (lf 34637904994319) (lf 116561118134336) (lf 34637904994319) (lf 34637904994319)) (node (lf 7852433477) (lf 8781587005880947834894) (lf 7852433477) (lf 7852433477)) (lf 132507192107241) (lf 810743601377476654))) (node (node (node (lf 9597722763) (lf 1117004865827602499) (lf 9597722763) (lf 9597722763)) (node (lf 516139) (lf 1130537656821645332) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 108862791794726) (lf 14832738461) (lf 14832738461)) (lf 136905775554745)) (node (node (lf 954862087519248516) (lf 7527082315773431414812) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125908377247941) (lf 1130534363923857512) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 134154378182736) (lf 7449927719) (lf 7449927719)) (lf 3375405)) (node (node (lf 11745419399) (lf 8855301942174068244526) (lf 11745419399) (lf 11745419399)) (node (lf 59928551661581) (lf 891789696731316236) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091621) (lf 3277175)) (node (node (lf 62126769446959) (lf 123158724870216) (lf 62126769446959) (lf 62126769446959)) (node (lf 7986667591) (lf 101165002326036) (lf 7986667591) (lf 7986667591)) (lf 16309182643) (lf 1135002774548742190)))) (node (node (node (node (lf 1335435) (lf 1135006070465912884) (lf 1335435) (lf 1335435)) (node (lf 101716973625493) (lf 138552693194836) (lf 101716973625493) (lf 101716973625493)) (node (lf 991319) (lf 101165136543766) (lf 991319) (lf 991319)) (lf 136905641205941)) (node (node (lf 918828891447050372) (lf 16912769148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094009373) (lf 1130537658029604902) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1071984262045827120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139105000128732)) (node (node (lf 1269899) (lf 9150368781461153497132) (lf 1269899) (lf 1269899)) (node (lf 4899528773) (lf 8707529810309797806088) (lf 4899528773) (lf 4899528773)) (lf 13282196226605860044900) (lf 3342661)) (node (node (lf 3154485291) (lf 7379562419573154644020) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 6789068429939049660430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13503521126143666995246) (lf 918820090991370268))) (node (node (node (lf 10000375941) (lf 1116998271643877440) (lf 10000375941) (lf 10000375941)) (node (lf 16577355927) (lf 936833943771676680) (lf 16577355927) (lf 16577355927)) (node (lf 2056413) (lf 828752495148138532) (lf 2056413) (lf 2056413)) (lf 13798705064518622167126)) (node (node (lf 5435940873) (lf 1080981565829988419) (lf 5435940873) (lf 5435940873)) (node (lf 1581121) (lf 1130517868027969592) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 130854232637496) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 303139) (lf 7527172396562072010796) (lf 303139) (lf 303139)) (node (lf 5436416009) (lf 7674728314962298044424) (lf 5436416009) (lf 5436416009)) (lf 16175145161) (lf 3473755)) (node (node (lf 90673421238059478307602444) (lf 136351522422836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123159329734856) (lf 1107963581577953294) (lf 123159329734856) (lf 123159329734856)) (lf 62129856946281) (lf 810742501865848876))) (node (node (node (lf 13355786375) (lf 1144024267454660680) (lf 13355786375) (lf 13355786375)) (node (lf 16711622837) (lf 16845471756) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 9076689887159191650340) (lf 6241820701) (lf 6241820701)) (lf 9372063017957968363734)) (node (node (lf 3557007381) (lf 1135043456478969976) (lf 3557007381) (lf 3557007381)) (node (lf 1728707) (lf 1130533262130511942) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 127556637229126) (lf 15906676901) (lf 15906676901)) (lf 3522847)) (node (node (lf 12148056197) (lf 8855392013067104190508) (lf 12148056197) (lf 12148056197)) (node (lf 1044945627757707400) (lf 134149546344456) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68727060930637) (lf 3260777)) (node (node (lf 96218744414351) (lf 138551351017536) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 130851414065166) (lf 134704470319301) (lf 134704470319301)) (lf 1085498367919587536) (lf 11678277678))) (node (node (node (lf 13624270987) (lf 14228414548) (lf 13624270987) (lf 13624270987)) (node (lf 1564843) (lf 1130531059885998102) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 882806686598234160) (lf 8523620447) (lf 8523620447)) (lf 136905708437688)) (node (node (lf 712727) (lf 109961632350236) (lf 712727) (lf 712727)) (node (lf 8412670170696942895236) (lf 15838961772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 129757942218856) (lf 16040927463) (lf 16040927463)) (lf 3359023)) (node (node (lf 15503581351) (lf 109962840309806) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947084) (lf 7305793435686459179020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091565) (lf 3219847)) (node (node (lf 7583703085) (lf 139651399532616) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038389123694614) (lf 8707800032884510294036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 64329148440629) (lf 900818886352986164))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12080930868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 9298239987019668127816) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068439) (lf 6125057705276382412822) (lf 135804653068439) (lf 135804653068439)) (lf 68727329169461)) (node (node (lf 3020136461) (lf 14362001475) (lf 3020136461) (lf 3020136461)) (node (lf 1400987) (lf 1130533259848810532) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1044942872669356080) (lf 15101321431) (lf 15101321431)) (lf 1040507)) (node (node (lf 3825393685) (lf 117658213859356) (lf 3825393685) (lf 3825393685)) (node (lf 98531217821732469624815622) (lf 16846323828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 135256305746036) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 15637733513) (lf 112161863598126) (lf 15637733513) (lf 15637733513)) (node (lf 130305886871749) (lf 8707754992490189996044) (lf 130305886871749) (lf 130305886871749)) (lf 139104127393965) (lf 3506557))) (node (node (node (lf 2483101701) (lf 918839888039215168) (lf 2483101701) (lf 2483101701)) (node (lf 1098979476296319140) (lf 136355548954736) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 794697) (lf 114359276273686) (lf 794697) (lf 794697)) (lf 9298276040563618513108)) (node (node (lf 122887) (lf 17047249022) (lf 122887) (lf 122887)) (node (lf 532543) (lf 138001997414448) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 16375513136) (lf 1876131) (lf 1876131)) (lf 14093884496544365527102)) (node (node (lf 990878240020267148) (lf 98967589650476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453641) (lf 7231862342004387381256) (lf 44535120453641) (lf 44535120453641)) (lf 136905372803303) (lf 3293515)) (node (node (lf 11745452171) (lf 109963242962996) (lf 11745452171) (lf 11745452171)) (node (lf 5436448841) (lf 6125057700878335901710) (lf 5436448841) (lf 5436448841)) (lf 132507192058031) (lf 954848888547205148))) (node (node (node (lf 13221798021) (lf 918844280247222339) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974287270038) (lf 698136016963354636) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1728715) (lf 11006246948) (lf 1728715) (lf 1728715)) (lf 17114800375)) (node (node (lf 1225005487863463944) (lf 1117015863829921888) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1441187619047669808) (lf 16845832248) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 108864805060676) (lf 7852630117) (lf 7852630117)) (lf 3424537)) (node (node (lf 1368227) (lf 9150485875051465343020) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 8560181037701221892104) (lf 110514274869385) (lf 110514274869385)) (lf 16040960235) (lf 3408225)) (node (node (lf 129753983303820) (lf 9372080995515052818484) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430150867) (lf 8560172033800502018062) (lf 14430150867) (lf 14430150867)) (lf 62129856716849) (lf 1080958479508570156))) (node (node (node (lf 13356032135) (lf 954875282128011340) (lf 13356032135) (lf 13356032135)) (node (lf 136902151184565) (lf 1130537656418992142) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 130852890460196) (lf 15101305037) (lf 15101305037)) (lf 66528440295481)) (node (node (lf 117108525670547) (lf 1144052852273938499) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681079912863791333380) (lf 1044949473161969744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 135253218738246) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 9372026947921477763116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 7674512144379207122956) (lf 13758980235) (lf 13758980235)) (lf 110016382146554406048989228) (lf 3309935)) (node (node (lf 1071952929991475342) (lf 9372026958916594040896) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364932) (lf 9002749779680795328532) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7986913395) (lf 963865988708352046)))) (node (node (node (node (lf 1335429) (lf 963869287243235380) (lf 1335429) (lf 1335429)) (node (lf 29140480991253) (lf 136353133035596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 90170020102166) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905641320661)) (node (node (lf 95118293049483) (lf 16107462768) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362575925) (lf 1130504672680280102) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1098987168514752560) (lf 1843297) (lf 1843297)) (lf 2056427)) (node (node (lf 466967) (lf 139648446742556) (lf 466967) (lf 466967)) (node (lf 1035945575462789314) (lf 76974940848136) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15503777959) (lf 3506497)) (node (node (lf 15637880969) (lf 136351119769646) (lf 15637880969) (lf 15637880969)) (node (lf 114912724033677) (lf 114358605185036) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007368015970476) (lf 3408255))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (node (lf 12416606359) (lf 139654620758136) (lf 12416606359) (lf 12416606359)) (node (lf 778333) (lf 130851950936086) (lf 778333) (lf 778333)) (lf 9298262528114529304756)) (node (node (lf 95667109314694) (lf 1080980471888609364) (lf 95667109314694) (lf 95667109314694)) (node (lf 1040447) (lf 138004682096688) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 107764488110136) (lf 1892515) (lf 1892515)) (lf 1148555360443547838)) (node (node (lf 157236471513102) (lf 7527136367765052981292) (lf 157236471513102) (lf 157236471513102)) (node (lf 5436416069) (lf 8707610875103090622472) (lf 5436416069) (lf 5436416069)) (lf 132506789388489) (lf 3490125)) (node (node (lf 26941055082509) (lf 9298059832039456702516) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965257) (lf 90169483231246) (lf 7583965257) (lf 7583965257)) (lf 1144046262788374758) (lf 1080971123422527516))) (node (node (node (lf 4764852231) (lf 13423370312) (lf 4764852231) (lf 4764852231)) (node (lf 1515577) (lf 1130494775330652172) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 8560172045895129923620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204310421719)) (node (node (lf 1225023082331209736) (lf 1117024657037197379) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 565315) (lf 1130537660042870852) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 9003074065242245660740) (lf 6778560549) (lf 6778560549)) (lf 3473693)) (node (node (lf 10773348927599370608674) (lf 9150503889449974857772) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107132035269) (lf 8560226073697495678984) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787) (lf 3195235)) (node (node (lf 34637904994343) (lf 9298059838636526469184) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 8560181040999756775438) (lf 14430134419) (lf 14430134419)) (lf 62129454063665) (lf 1135001675037114412))) (node (node (node (lf 13490004103) (lf 1080976068271767619) (lf 13490004103) (lf 13490004103)) (node (lf 499755) (lf 137998641790996) (lf 499755) (lf 499755)) (node (lf 16980353237) (lf 7231952430489609371686) (lf 16980353237) (lf 16980353237)) (lf 8121131065)) (node (node (lf 954848892909928580) (lf 95667980976156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840344261) (lf 13959913552) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 8781713142954398154832) (lf 7047274535) (lf 7047274535)) (lf 3260711)) (node (node (lf 10847144907794593103878) (lf 7379562416274619760686) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162629) (lf 7305649320498383061004) (lf 59928820162629) (lf 59928820162629)) (lf 139104127639757) (lf 3482023)) (node (node (lf 3288719405) (lf 9298077857433082495048) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 9932505108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662515) (lf 1080971124630487086)))) (node (node (node (node (lf 1335431) (lf 1116991674574110772) (lf 1335431) (lf 1335431)) (node (lf 64324987297813) (lf 117661971955796) (lf 64324987297813) (lf 64324987297813)) (node (lf 712789) (lf 7305739397988488773654) (lf 712789) (lf 712789)) (lf 139104933028053)) (node (node (lf 112711552966797) (lf 16644333688) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 1071971067906097200) (lf 123709958095056) (lf 123709958095056)) (lf 14020088513050138345532)) (node (node (lf 1261038683465875464) (lf 95669054717996) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1035945575395639430) (lf 8707502788712033533960) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66528037642341) (lf 3195205)) (node (node (lf 127555698213000) (lf 9150539919346505515054) (lf 127555698213000) (lf 127555698213000)) (node (lf 8707854109071898132676) (lf 134149814779916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826572574827) (lf 810737553593761820))) (node (node (node (lf 10000343173) (lf 1080969474624847936) (lf 10000343173) (lf 10000343173)) (node (lf 12416508055) (lf 9372062998708729348180) (lf 12416508055) (lf 12416508055)) (node (lf 1827037) (lf 7305658340891777351716) (lf 1827037) (lf 1827037)) (lf 69827109511271)) (node (node (lf 3288457229) (lf 1144030864524427348) (lf 3288457229) (lf 3288457229)) (node (lf 1564847) (lf 2056240) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 114361557975096) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 1835164) (lf 9150449846254446313516) (lf 1835164) (lf 1835164)) (node (lf 4899512329) (lf 7674674271766769500168) (lf 4899512329) (lf 4899512329)) (lf 15638241481) (lf 3277145)) (node (node (lf 90671650296583557193433100) (lf 116560312827956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132505178579145) (lf 882783596853985294) (lf 132505178579145) (lf 132505178579145)) (lf 1144046262788341934) (lf 1134992876326379548))) (node (node (node (lf 9597689991) (lf 1117002669690388552) (lf 9597689991) (lf 9597689991)) (node (lf 8120705081) (lf 1130537656284774412) (lf 8120705081) (lf 8120705081)) (node (lf 6510321693) (lf 8560181053094384680996) (lf 6510321693) (lf 6510321693)) (lf 17114783975)) (node (node (lf 14161207443) (lf 1144046257687216240) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 16845930564) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 8560226107782356140102) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 12148121765) (lf 136350985551916) (lf 12148121765) (lf 12148121765)) (node (lf 1044949476249747652) (lf 127552476479496) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 68727060930667) (lf 3342691)) (node (node (lf 61026184060943) (lf 117660629778496) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704818709) (lf 9076734911060837531662) (lf 5704818709) (lf 5704818709)) (lf 132507192107217) (lf 864786796906020910))) (node (node (node (lf 11476770955) (lf 1135019264605519939) (lf 11476770955) (lf 11476770955)) (node (lf 417835) (lf 9933119508) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 114360350015526) (lf 16980353181) (lf 16980353181)) (lf 136905775456441)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167502018) (lf 16846225512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 135253889826896) (lf 7986798663) (lf 7986798663)) (lf 3391789)) (node (node (lf 15503581351) (lf 9150449847353957941294) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947140) (lf 9395634188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057823949) (lf 3342711)) (node (node (lf 7583703087) (lf 131954818023496) (lf 7583703087) (lf 7583703087)) (node (lf 5839052823) (lf 9002893894868871446548) (lf 5839052823) (lf 5839052823)) (lf 9224480056519836713138) (lf 1144009973803499566)))) (node (node (node (node (lf 1597579) (lf 1144013272338382900) (lf 1597579) (lf 1597579)) (node (lf 134702591025317) (lf 131955757547606) (lf 134702591025317) (lf 134702591025317)) (node (lf 794709) (lf 107762206408726) (lf 794709) (lf 794709)) (lf 136905641074869)) (node (node (lf 918828892453707914) (lf 16912449603) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107757) (lf 1130538757541249062) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 15570108464) (lf 1892581) (lf 1892581)) (lf 139105000063196)) (node (node (lf 1286173) (lf 9297942734051098345516) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 81372987424776) (lf 57729259987013) (lf 57729259987013)) (lf 13282160193960349040712) (lf 3162439)) (node (node (lf 7181017131) (lf 105565196386356) (lf 7181017131) (lf 7181017131)) (node (lf 8707854107422429315212) (lf 6051207674188580175886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503584176538450182190) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 1116998268757762112) (lf 11074117765) (lf 11074117765)) (node (lf 16577454231) (lf 1044920334828765192) (lf 16577454231) (lf 16577454231)) (node (lf 1827027) (lf 882795691481890852) (lf 1827027) (lf 1827027)) (lf 13798732086116386390102)) (node (node (lf 5436219407) (lf 1080981571400237142) (lf 5436219407) (lf 5436219407)) (node (lf 11806208975238779568176) (lf 1130533261190987832) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 134152767569976) (lf 7315726437) (lf 7315726437)) (lf 3375377)) (node (node (lf 319523) (lf 109962706092076) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 8560172030501967134728) (lf 57729796874249) (lf 57729796874249)) (lf 16712016073) (lf 3490139)) (node (node (lf 130303739125901) (lf 138550545711156) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955422757064) (lf 9529851918) (lf 131955422757064) (lf 131955422757064)) (lf 62129856946257) (lf 864785697394393132))) (node (node (node (lf 10134610055) (lf 1144024264971190339) (lf 10134610055) (lf 10134610055)) (node (lf 1581241) (lf 1130494775464869902) (lf 1581241) (lf 1581241)) (node (lf 8389369933) (lf 108862657576996) (lf 8389369933) (lf 8389369933)) (lf 2039929)) (node (node (lf 5704491029) (lf 1135043453861691459) (lf 5704491029) (lf 5704491029)) (node (lf 1613893) (lf 1130534361642156102) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 9003074066341757288518) (lf 16443547845) (lf 16443547845)) (lf 3178789)) (node (node (lf 15369412773) (lf 9150548925446248644652) (lf 15369412773) (lf 15369412773)) (node (lf 1044949476249747592) (lf 135249057988616) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 68727060930605) (lf 3244397)) (node (node (lf 131403384971431) (lf 139650862661696) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 134149948997646) (lf 117112149942421) (lf 117112149942421)) (lf 132507124990184) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 14227767363) (lf 13624500363) (lf 13624500363)) (node (lf 1564827) (lf 10403102742) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 891813885987192880) (lf 794719) (lf 794719)) (lf 1121531563521933496)) (node (node (lf 14429642899) (lf 112160655638556) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172895966150788) (lf 16846258284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 134155988795496) (lf 16577798375) (lf 16577798375)) (lf 3391797)) (node (node (lf 12416508069) (lf 7896107279136445759534) (lf 12416508069) (lf 12416508069)) (node (lf 100344827939107644646129676) (lf 7674728317161321299980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507057627309) (lf 3375485)) (node (node (lf 7583834161) (lf 9298113886230101524552) (lf 7583834161) (lf 7583834161)) (node (lf 135804116164807) (lf 114359142055956) (lf 135804116164807) (lf 135804116164807)) (lf 68727597867093) (lf 918833290969448500))))) (node (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (node (lf 1466515) (lf 116561923440716) (lf 1466515) (lf 1466515)) (node (lf 135804116066455) (lf 738672805482364950) (lf 135804116066455) (lf 135804116066455)) (lf 112434676557187077582389332)) (node (node (lf 5167620109) (lf 14362894422) (lf 5167620109) (lf 5167620109)) (node (lf 2056363) (lf 1130537657895387172) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 13153894448) (lf 17114603743) (lf 17114603743)) (lf 2072827)) (node (node (lf 188437) (lf 131951865233436) (lf 188437) (lf 188437)) (node (lf 12027736550504384708614) (lf 16846340214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040911015) (lf 3408193)) (node (node (lf 12416491657) (lf 116559910174766) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 108861046964236) (lf 112713566560397) (lf 112713566560397)) (lf 9298240007368016167116) (lf 3539325))) (node (node (node (lf 4630585349) (lf 918839882200670272) (lf 4630585349) (lf 4630585349)) (node (lf 1098979476296319124) (lf 138554572243056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 991329) (lf 8707908120375079010326) (lf 991329) (lf 991329)) (lf 9298276040563618513076)) (node (node (lf 385039) (lf 963886874261880899) (lf 385039) (lf 385039)) (node (lf 8523358271) (lf 138002668585008) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 16509747248) (lf 1925351) (lf 1925351)) (lf 115457101795695841518534718)) (node (node (lf 157234323701774) (lf 7822230229749414133804) (lf 157234323701774) (lf 157234323701774)) (node (lf 7047028807) (lf 7305649318299359805448) (lf 7047028807) (lf 7047028807)) (lf 132506789404873) (lf 3375437)) (node (node (lf 15772016811) (lf 7822320306140008218676) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192781) (lf 738668407435853838) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735727) (lf 963856087936163868))) (node (node (node (lf 1105927) (lf 13422362659) (lf 1105927) (lf 1105927)) (node (lf 1107986675349635222) (lf 698139315498287116) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056403) (lf 7305739405685070168100) (lf 2056403) (lf 2056403)) (lf 136905775440087)) (node (node (lf 1225023080049508360) (lf 1117015865977405536) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1441187618913452080) (lf 1130512371275055172) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 8560226106682844512324) (lf 7315693605) (lf 7315693605)) (lf 3375389)) (node (node (lf 1400995) (lf 9298059827641410191404) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 8707754990291166740488) (lf 128107132035271) (lf 128107132035271)) (lf 15906726091) (lf 3473761)) (node (node (lf 1062944631225090188) (lf 109964048269376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 8781532962685419290638) (lf 16309199059) (lf 16309199059)) (lf 62129722695761) (lf 1080971124496269356))) (node (node (node (lf 1122313) (lf 954875276826345539) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 16845488142) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 134151425392676) (lf 16980386013) (lf 16980386013)) (lf 8121147449)) (node (node (lf 99516339626117) (lf 7379472334386467536924) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926681115941660810297348) (lf 1130534362313244752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 8707908152260916215888) (lf 7449944167) (lf 7449944167)) (lf 3326245)) (node (node (lf 1368103) (lf 7379508373079091216430) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 81373255860236) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104396091627) (lf 3375473)) (node (node (lf 1071961176664227982) (lf 9372081002112122585152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 90169885884436) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986896947) (lf 963865983540813870)))) (node (node (node (node (lf 1597573) (lf 1008905283517022260) (lf 1597573) (lf 1597573)) (node (lf 31339638464533) (lf 138552156323916) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 91269531746326) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905641320629)) (node (node (lf 112710479093899) (lf 16107044931) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362575917) (lf 1130511269750145062) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 13288128560) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2072701)) (node (node (lf 172041) (lf 9371909845535072895004) (lf 172041) (lf 172041)) (node (lf 963880284776317062) (lf 6051171642093026263048) (lf 963880284776317062) (lf 963880284776317062)) (lf 9076870068535266164902) (lf 3522881)) (node (node (lf 101166211170440) (lf 138550143057966) (lf 101166211170440) (lf 101166211170440)) (node (lf 130306155323533) (lf 127552744914956) (lf 130306155323533) (lf 130306155323533)) (lf 9298226494919463764140) (lf 3506559))) (node (node (node (lf 4630683653) (lf 954868679756505152) (lf 4630683653) (lf 4630683653)) (node (lf 16577405107) (lf 139654889193596) (lf 16577405107) (lf 16577405107)) (node (lf 761931) (lf 134150485868566) (lf 761931) (lf 761931)) (lf 9298276040562678857908)) (node (node (lf 11678113930) (lf 1117009266760155220) (lf 11678113930) (lf 11678113930)) (node (lf 1581247) (lf 138005084799024) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 8707755016679445807160) (lf 1990891) (lf 1990891)) (lf 1148555359906676926)) (node (node (lf 1288081174635397134) (lf 105564659515436) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 57729796874309) (lf 91268592222216) (lf 57729796874309) (lf 57729796874309)) (lf 16175145189) (lf 3539277)) (node (node (lf 59926672416805) (lf 9371846808334429126708) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096337) (lf 747675606690611214) (lf 7584096337) (lf 7584096337)) (lf 9372026984762366017710) (lf 1116982328255512604))) (node (node (node (lf 2617434119) (lf 954873077803057219) (lf 2617434119) (lf 2617434119)) (node (lf 4362543157) (lf 137998104920076) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8707745998485074772004) (lf 1810525) (lf 1810525)) (lf 17114783987)) (node (node (lf 10134659219) (lf 1117024662070427760) (lf 10134659219) (lf 10134659219)) (node (lf 581699) (lf 1130538759554515012) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 129755526299716) (lf 15906709733) (lf 15906709733)) (lf 3490077)) (node (node (lf 10773348923200854310916) (lf 116559775957036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 8707800026287440527368) (lf 114912455598217) (lf 114912455598217)) (lf 15772246187) (lf 3228003)) (node (node (lf 26941189316623) (lf 112163071557696) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929188018558074372242) (lf 8781541969884674048014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13577312605488510795824) (lf 1144008874291871788))) (node (node (node (lf 13490004101) (lf 1080976073842098252) (lf 13490004101) (lf 13490004101)) (node (lf 1007677) (lf 1130504671472320532) (lf 1007677) (lf 1007677)) (node (lf 14832803997) (lf 101166210285606) (lf 14832803997) (lf 14832803997)) (lf 8121032761)) (node (node (lf 954862087519248530) (lf 8855220867485170778140) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 112713432342661) (lf 16846028880) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 129756331606096) (lf 7986864231) (lf 7986864231)) (lf 3309863)) (node (node (lf 1324114368157466630) (lf 105564793733166) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388872717) (lf 90169349013516) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639725) (lf 3277173)) (node (node (lf 62125695688749) (lf 116561655005256) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269653250196) (lf 7231952420594004721684) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577880275) (lf 1116988376039227438)))) (node (node (node (node (lf 1597575) (lf 1116991671687995444) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 131955623329876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794711) (lf 7674674279463350894614) (lf 794711) (lf 794711)) (lf 139104933028021)) (node (node (lf 774704907278172292) (lf 16643981379) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094074909) (lf 1130533259983028262) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 13959299120) (lf 843877) (lf 843877)) (lf 114852565098911132447113276)) (node (node (lf 1286299) (lf 7895990184446622285868) (lf 1286299) (lf 1286299)) (node (lf 1646665) (lf 9002650693891923230728) (lf 1646665) (lf 1646665)) (lf 66528037642313) (lf 3260741)) (node (node (lf 127555698196616) (lf 9150666020136072118318) (lf 127555698196616) (lf 127555698196616)) (node (lf 8117504253868195217548) (lf 6051198666989325418510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826572574823) (lf 864780749122306076))) (node (node (node (lf 11074084997) (lf 1080969471201927232) (lf 11074084997) (lf 11074084997)) (node (lf 16577405095) (lf 9372026971011221946454) (lf 16577405095) (lf 16577405095)) (node (lf 1810643) (lf 9076545771971115532324) (lf 1810643) (lf 1810643)) (lf 69827109511255)) (node (node (lf 5435940877) (lf 1144030862041055299) (lf 5435940877) (lf 5435940877)) (node (lf 2089151) (lf 1130511270958104632) (lf 2089151) (lf 2089151)) (node (lf 1990819) (lf 127555697705016) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 15033958556) (lf 9298023798844391161900) (lf 15033958556) (lf 15033958556)) (node (lf 57729259970569) (lf 101164197019656) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803273) (lf 3359067)) (node (node (lf 90673421184014633310388236) (lf 117659824472116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132506252353741) (lf 1071934784022118414) (lf 132506252353741) (lf 132506252353741)) (lf 1144045712696983726) (lf 1144000075715338268))) (node (node (node (lf 10134560903) (lf 1117002666804314179) (lf 10134560903) (lf 10134560903)) (node (lf 12953526453) (lf 1130538755796418572) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 8707755005684329529380) (lf 6241820749) (lf 6241820749)) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 1144046255204073539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 1130517868967493702) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 9076734941847163109446) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 11611185285) (lf 138550008840236) (lf 11611185285) (lf 11611185285)) (node (lf 936859236700815496) (lf 9003074032256896827400) (lf 936859236700815496) (lf 936859236700815496)) (lf 68726792478797) (lf 3178857)) (node (node (lf 61026049777679) (lf 131954281152576) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433429) (lf 114358739402766) (lf 7852433429) (lf 7852433429)) (lf 132507192074449) (lf 918829992434565166))) (node (node (node (lf 13624254603) (lf 1135019269370642508) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751533025017898) (lf 16845537300) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 8707908129171172032550) (lf 1826911) (lf 1826911)) (lf 136905641238713)) (node (node (lf 188435) (lf 8855301932278463594524) (lf 188435) (lf 188435)) (node (lf 7822338331541218279556) (lf 1130534364192292972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 8781713156148537688168) (lf 7986798631) (lf 7986798631)) (lf 3440941)) (node (node (lf 1368199) (lf 9371810776238875213870) (lf 1368199) (lf 1368199)) (node (lf 100344237589254090412032012) (lf 7674674273965792755724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057823917) (lf 3449251)) (node (node (lf 4362477613) (lf 136352864600136) (lf 4362477613) (lf 4362477613)) (node (lf 7986667543) (lf 107762072190996) (lf 7986667543) (lf 7986667543)) (lf 2007157) (lf 864790095440904244)))) (node (node (node (node (lf 1335443) (lf 1144013269854871604) (lf 1335443) (lf 1335443)) (node (lf 134702591025301) (lf 136353804124246) (lf 134702591025301) (lf 134702591025301)) (node (lf 696393) (lf 7674737329858134196246) (lf 696393) (lf 696393)) (lf 139104664461525)) (node (node (lf 918828892453707908) (lf 16913031292) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389107741) (lf 16845684774) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 1071986461069115440) (lf 1925349) (lf 1925349)) (lf 1139548161054703836)) (node (node (lf 1279072875734867988) (lf 9371729710346070769708) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 40136939708425) (lf 7674521149379438624776) (lf 40136939708425) (lf 40136939708425)) (lf 13282196222757368004680) (lf 3211591)) (node (node (lf 11745468587) (lf 9150449850652492824628) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 675618012652552206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140203907735787) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 1135012670153392192) (lf 13221601413) (lf 13221601413)) (node (lf 16577257623) (lf 1130533257969762312) (lf 16577257623) (lf 16577257623)) (node (lf 1827019) (lf 891802890870849572) (lf 1827019) (lf 1827019)) (lf 136905775538391)) (node (node (lf 3288440841) (lf 1117010363385823299) (lf 3288440841) (lf 3288440841)) (node (lf 11806208975238779568176) (lf 1130534360702631992) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 7674737355146901635140) (lf 7852597349) (lf 7852597349)) (lf 3408145)) (node (node (lf 352291) (lf 7896107278036934131756) (lf 352291) (lf 352291)) (node (lf 7047028745) (lf 8707745983091911983112) (lf 7047028745) (lf 7047028745)) (lf 9150666052579048063176) (lf 3539291)) (node (node (lf 130303739076749) (lf 9150548929844295155764) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430984) (lf 7231952417295469838350) (lf 131956429430984) (lf 131956429430984)) (lf 62129856946225) (lf 918841537910636588))) (node (node (node (lf 11208351879) (lf 13691543628) (lf 11208351879) (lf 11208351879)) (node (lf 16711688377) (lf 78073580355598) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 114360215797796) (lf 6241755165) (lf 6241755165)) (lf 66528440393833)) (node (node (lf 5704687637) (lf 1144050655733727352) (lf 5704687637) (lf 5704687637)) (node (lf 55531042086981) (lf 1130537660177088582) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 129755660517446) (lf 16443547813) (lf 16443547813)) (lf 3195173)) (node (node (lf 99517413499013) (lf 9298122878036193493036) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249731208) (lf 7305550241306580729868) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129722466349) (lf 3211631)) (node (node (lf 131403384971407) (lf 9371900858127027437632) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 9002686729286012026900) (lf 134705007206597) (lf 134705007206597)) (lf 132507124990160) (lf 13087653934))) (node (node (node (lf 7453250302387237781643) (lf 14228676692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056383) (lf 16845553686) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 936849882931986480) (lf 8523604055) (lf 8523604055)) (lf 136905708339384)) (node (node (lf 14429642887) (lf 7822338307344378200092) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 1130538762373087342) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 135255500439656) (lf 15638257863) (lf 15638257863)) (lf 3424565)) (node (node (lf 11208532105) (lf 8265042160611307880494) (lf 11208532105) (lf 11208532105)) (node (lf 100344827939109294114897932) (lf 8560172032700990390284) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104127590605) (lf 3391869)) (node (node (lf 1466419) (lf 8855401035659521736776) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 8707908119275567382548) (lf 118211661586583) (lf 118211661586583)) (lf 68727597867061) (lf 918833285130903604))))))
set_option maxRecDepth 524288 in
private def p21831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x392e02d8d7e9bd300bc6f44e498246391e0758019012d391602d8e438a0a35fa720c5450b0d383626c8e0c9a4b0ad46924703841603c2378c7030de138fe01a8db4845708ac1454e3d80aa01c26ddc13d03a2170c6dd4e3b805e36b46ad8de89c7319947008e379582147a6ccc0571b31382e3398e0a9bd30b342608de89c5b0b3c7164e358bd6113406a83ce9bb30f846ec4e33827a075c0b642e7859a0b9a718c13d02dd38be25f86691bbd38b61fa83049bdf04f46f74e2b89da37f2714c0611ad91de626084e70b861472374c7790dd23792705c5e909ba382a713c0651ad538962e4851c87fb10041fe4e2385ae018c20383128e8711ec3a14771857604ca3b0c7710ec1388618b80709c3f00e40384dfd827a37f270ec09501d9386e2f4865a9c3313c41814e17806a01c2188c2d709fe0d2c18847758c761dd437843ef8c96091a1f5c3eb086e0fba708c0531c210bee16a82fa8b63127c2d84e15888a10fc2044e13806601c2706c2d5007e3832708c4f51bf63802707c123026537ee6fd87209c1b0e4c17c43fd87fa11323bdc123007602623bac7030ee91d363bd874d0935382e1f1821f0c553826166802705cd381e2e98d789c0b1b0c36a4e03834e0a2a700c13d09ee05ba6ffc13d09f205ba6fec1cf02d913d616784f507e60c1238fc7150e3d37ee3a086ee9bf310fc1ca4df7897a147a6facdf10a3d37ce28f83031be31c743ab4def83a205b2208c2cd09920f4c173440f881e10f42084d7780ca35da6f6c3c5081937ae2f484dd097137a61ea82e69a370b5468d42498076048c6e64247848e09e41244de5827a37926f3c00702013796276804f02dd0c3616b830c9bc70184188462f9a1204aa314c34d09a614fa2c8c62f094218a22c6c591093e16326f0c3b308ca0e7a37cc68308ba022434e856303721e0c3b686f89bbf13ac28f4ddd89c205926edc23f047206426ecc3dd0899375e119822f0515375615a82409ba7033c080414f827600a40d9814e9ba3033c0784c9581d2089a649c073015132466498c950b7632426e7c2d508c6119417e4dcd80e602626e5c11b022e02621e3c3c70be9372603980aa8343051c0d080229b8f072c2d84dc5802a12e26e1c4f906070b3c1814dc1859e014c1824dbf8dc61dbe3b1876e9b7b08041454dbb8a3a05b4560c5b50ead29ce38e8730841f2b041078a728bdf12e434585ef0899054e09d8d5d02a536e6149869085cb0b34172471d8ef21c726dbc13b029d1a4634186909b6b015c0384db38d060a643484db189f614fa2f5c68b0bd536be16684c1065e0b922f5c5eb089936b626083330a3d027e310869a813b0274004809e9b5711ac17583969b531a2424486570d59240615189008c3f187c30884b88d3b0a742b18694885f1a2415984870d5a140c233869d0a8a03ca1bfc4871b510de61bc842f06fd1da622e855b0ed136a634482b30d5d0f5e1eb811e9b4f11c434e40f38d0e1a6c34e85e909ae12e2077c0ef001603ca6d2c04305ed368e00c8013015536862a58366862b018c18a4743891e1a944a687428d8b1ddc362431585ae101c28483149b3f0ae43584d9d89a60bd26cdc5c309ce14821efc4c3029d0f6e1ed83df089901e603c81db0151366608080190155360609c84690265000e00180011b01365e104828a9b2b11ac1cd48eb91d602a2480c293058523ae00c8100824b045c09242c5858a240404488ea8d631a243584d93878a11326c8c3431b09363e26c839105f9363636f87589b170d046bf4d8989c2011417c47198e821c6236fc77b0dbd361e1a38d8589fe35fa6c1c0d105151b9e0678041044203c235ac6b50dcd01fe08d807e9b03130428f8d5b05cd1cd63b187349abf01ec05546d39abe1b4a187c2d7061d35fe16b83109afb141428681e29aef0b5c6bb4d7b82ae008a6bcc5450b5935de28683109aeb047409a4d73895e189a6b8c46b07cd35be2848d6d85ae0c526b5c2d70a1a0c526b4c46507660e5a3aec7710eb9359e2f486249acb11941cb4d6388ce3586343869c8e2b1dec38a46f58f021bd26afc78b0ef9357638c87410dc91aae34486aa9ab71c543bd87589ab3046c0554d578bfe0a643494d558a8a16223b3c7670b9d354e0cf81e29aa313f429f4d4f833e160c0ac81c29a9b12a425785ac9a97127424f85ac9a930b1c3c247898102154c6a047678f121e2c3b3476b8b9e1ade35b876a9a4f0a6c6934d39852e34e26a3c24b1a8b0a040f44d43828e05241454d41833e071269fc1fd03ee250a69ec6870b0a1a7a68ec6831a3934ee02e80aa9a731a0c23085ff0d2534de68f82c09a6b1adc36080c88d931c1c361c7810d911ae635c86c29a6705540e04d31842e1c1c37ec7810df934be16c82db089934b60fe82c29a5703642fb83e89a5315740dc4d2788c2157434a4d258402067c1454d2388c2047a690c68304a217fc15f86911a3f1dfc3834d1d88c21a4a68dc4dd05f51c3e36e85b58ef21ba22d9c6cf04d502c62d984a70b6902be057801101611aee35d870e8df71e2c37d4d19878a0fa23b4c5cf0d2a1da43bfc7810efd345e02a80aa9a2b07f41528d13858634460968d0f8e0a34363c586d29a1704b4684c78f0db31d2c36c494d8f161e22367c7890f161c12163c6b90d9d0b160428087129909ae163826b0589341e22a8291023d) (q (ReplayFast.packedGroup 6 0x1a8a747c5030cb53a36284830c9d17036c08f4e898502070a743c27b03853a1622c85fd0d253a0e218837a9d0317f468e4e7f86ee1cac3664e7d8a12392a396c72d0f0939ee6c481c91cf3010c6d84e7782e2078273ac063061d39ce36086d684570ad411581e89ca70d2c7294e7189f205b2737c05d0201370e1d58dc29cdb121c3564e6b80c2390a623c3d9188d39a6276866f1b59370e172871f1b85398e2708e628e0713343814e67807e0bda201c4031ad9399626180289b43138402282fc80ef01dc6d04d298986139c2e18d290051398e02282fa9cc3134c1a687509caf010c72b4751807e1d4272fc37b0e561cda6f7c4f31bdd36460328d909cb3084472c4e5d80c6361272dc4cd05c9389627f8e249cb3132c0a8455186c61542724c31718a938b602e8dc89c4b0d1c6ee4e1b85ca356c28e4029805206b46db4df3809e38c26c6c031063a05446c68dde848b080415a82449bb710d42064d6b893a35fa6abcdfd158236b2694c6df0eb21472630c05706a201c20f7c0310986318417387130e2a16d43ac816d03de1472630c33318a9316e02a8e1298b30fd4190830498ab13346db8d5d05cd0c4602d831098a3016c6c24c418dbe054261bc01901e1302e1a480708e0700c4173815107a21c0a1cfc4ed18150e661cc8439073d2eb627c805303a231520dec0511c5906a630584b880072eb40018185035101d60de854900e9302615782ca86cb1acc3a241a98352013462f800306ca0c5c05e8c41186e13ac181871d0eae302424b41a998be06a405e8c3e834f069c25c463b87ee18ea621c3e305f930f627584c11be506a600180591ad501d603a81a8986f19bc0c08c3a986b140c6944c3387ca03c2603c4650929301615b828a97c7119c34f448d891a04e25d5c0571ba52e962828d6c972f1c94363400386ca0c5c001834b18722eb46228b9718b9000e0018c60973b118c1f34b978096355a001cbad18be0d940c88003172e2e7472e8365062e198c33483551756311471586ef0e42370c62c8e0b020e2f8a5cec317068a30e42768c09173a38ac2da87571c352e762768c3d1c5e1ba43ab4b97862e2eb45cb8c3880072eb462f83650322000c5ce8317180e397418b866317492eae0258c5b1aae310a5d2cddb1c4a316a5cec317068a30145d28b9d0cc608e45d54c05980a198c11c8c36981738ac2e68e48974b13b40258663174a1304604851d0eae16d47184c098b9a31125d2cc0904723142001c191062e000c5d68b97186630d42e6804d09d6302a5cbce5b1889000e0378317068a39645ce8ba5175213b42608e37172e033c12c816f01e20f440014e599cb2397605e8c329cb3396c72c8c3c9cb738ac2e685b50a41396602584c102dd386e7178c528cd712fc335851e9bd700ac6f54c4789920b9a1b2ce4f181a0d9407d89f091d700e4291c4d305f10d9662f83651caa0634475436598be393c2918365021a311a291c523189b00e402d807098170c0c6f88496980f30140258c0b1aae301a625c4fd0ce2386a3c5c71f0609148e625805b0f163132290c757092f148c24b85209caf0f8c68d4e5580b60c3a729c05b0f15311e1908c4686cb0c84605407f86ca01fa6a3c2b51a8d3946140824a9c9f015c6da800b020139265608e2e989b0ce41968c4c9c7334340954e3589d60c0a715c04b1c5538be260851c9c4b370c6fdcdfb1bc537ae1b78dae9bd31a042f4867e98ab31546e14dbb897e19ac2914db189b20be26abcdc309f2073c62a4d299a9a196a693cd4b1b61315639186f102d9312e1968321189523ae19c832118a90c4e28683128f1713fc18943d788aa0f5a3c0cd2f1c691da634187688eef00ec724477389da36ea3b6c4bd1c491d8e2768e388df30a7437c475580ba23aa3a9c29d1a511d4616a8e4e8e9f0c9c717469d85aa37aa1efc13b07bd1a5e341869c813f1a1c04f442f885e0dfa174c6830d2d053609d814c82a304ec0a842e3859a0b8a0b4c2cd05d104f609e8168860b0b3c182416d827a05b20b5c13d02d51a9e34286a68d471a14351474b8d06349a3a4c6831aad1a4e3418692860f0b3c18346958d061a52352c6850d491c461998de88db71c4436d46d18e221b42380c74b0e011d063a587488e5b1d2c39643618e820d82002c74100091c863a087208e571db439546c18eda1b0237fc7770dfd1ace3c086b284ef1e0413b47298f021ca2392c78b0e491cfe3b1877289371d5424d473d8ea6126a39dc75109351ce63a7849a88671cfc21947378e7610ca392c73708651c0639e84328d671ce421943618e4a0d8213bc70104ed001635980049c3314141864dff809a38626f1c0531bfd377616b8de2898f050c6ee43c78d160f1a0a7c4c7029d370e0298dc29b430b646d04da78d0e369a6d2c2d51b49363e16a8d8e9b3b0b546ce407980be01e206bc11901ad17d634585f48353051c0d446a98d121aa2356c6890d591abe34486ae86cf0b641b341658286059217bc2d505ed0bf616a82fc8aa31a342a8469b8d0e1a6a34cc6870d310c4e16b8312879f0b6c1e7469f8d0e1a7a68ec29f1a390be616a82f885eb0b5417a4e238a12388a6d4c2b71b51362616a8d889a7b11c469e4e4f871a0be26fac28104f6090a180c4eb059e37d41804e4d878a102271dc5b90b5938de1998e3a82df13b409e8e3702dd) (ReplayFast.packedGroup 6 0x3b6a7ebc0f502553f56382826a9fa72dd40598bbc9fa3080469282b50d1a3db27e7c1550391367e2d58d9e9f9b05542be81c88d7f0eac22b86be9f97029c5de4fad9f5a3cea7e4cd2f01e5056e0ad82229f8f15e46d34fc585223cea6acc04f1ab13f0e7be87909f8318bc7ad4fbf886e11141ce4fb78d8607dc7db4fbd8d2a3eee6a48f3e83471a340d1828a9f73058430d82249f23120c7c846b98d72032a7cfc0951f3d3ede38382c29a2712046894d359a6a1b5a7dac53902aa06427d9c2a902593ec63bf86949f5f118414f8faf023d09b6073826c9ef3029c1548f789f5f352468e4eef85d63bba7d6c6c905853eae68782c29f530a9412a8f171e853e9e05381268b6312742d84e1d8b0e00ec70e4fa585da3e22142c281050a069a7d1c2810449081610285f49f433e247cd82fc8407080c0114f13853a11847898ee09f3f11cc0924f7f8caa3dfa7cec28b033206e27cdcf89000e00e46b6835c8d731ae43864f99822e080415c86890caa193c0d3cd43034e0a2a7cbc06106b53dc60fb8f709f2b14dc2f04f93840a0a2a7c8c0a702593e3e5ec866917b93e3668782bc9f1700fc17e4f8986be0d5402d8d6c9f0f02dc5ba4f858e1e05327c1c0e902493e062d584b8920307c44804f7f8c9e12e22a8c1a30aa13df635d82c09ef7347406c85f707d53de6240812c9eef0a940964f758d863cea7b9c09503893dc614986970df21e1c13986bb05853dbe22283948def156c37b4ee188c23b822eecf650bb91d2e3a584611a923b827b6c4b91ed205ec1214f6b8432071a2a4c54905153da632086490971065e0aa81969ecf067c0e14f658b42169425c4dc3875a370a6abc4ed1aad1d0e34287429e3713b478d4d8d899a36321cfc32f073d30f618e8c3c9e1318747844ee389ba3b8a757c2ab1d5d3d262378f489e6b12fc79a4129890204a2748c4831d213a2e14b8e8a98b3014462c4c55806231526fec04b1bf90d8616883608aeb0a6c2ba4f5b89063d6a79fc29f1e7d396e0188e5a9ce3014c7384eb388b23aca623c02f188d100e28284029a430a4c690439189b60e42621c4dd188523ae23a869a898f0d44475431380ca0c4a022c045098d3d8e34381170d3e15fc2b6844d079612e27b0c2ad1a1a25342418f5b025618c407a840c9ebf11441d3848e8aeb117c2ba4f5d82ee01540c94f09840203a47844f5b855a1a8a74bc29f08c21b0c3bf811f1d2e34727acc0f51c713d5e22c80dd053e047a7aac1711ba93d4e23f82a70c6e1b3c7a34f51890e0adc3564f4f88ca0edc24a4f4d851e07dc15e4ee385ea11cc7714f4b88b63b8279dc45f1e753d26074861d07d13d1e12a826a9e8b04b473980ca9e87120407d812a9cef0ad473b4e899d123a6a7a0c2931d093cfe23081209d070eac06446bf81921af435f8d0d0e523a0c0964f3d8b0a369a79dc08702410e4601e81bf02c90e161c2839108991cde15c80ae84df09bc39b47038e2a1b7c3814c438086310a628c35118a13ce62a28f378a0a16b279ac4e90cbe147a799c0071afd3cc6334851e9e5f16b43218e8c9e5b1304199877285cb133401882e49b8f13e402985b51b8e05b26dbc031099a36da6e2c57d0131357600b8dc485cb0b946ae8db684fb110c13e86ae9e57037c0a84f29839605b2793c4c105c93c161a08f049e4b0d04791c38b1b113c8601a80ec9e3f00cc04c4f1d890604b278dc4bd0a393c66230829f0d293c5e68782c09e2b045c0994f138da21e1c34a4f118c861022787c11704fa04cc786c25d05953c0626c8039069e3c02785c60b0d3535ce6b985889e13096c1134d598e1e05b2522ca4514812ace257858e948b356455980b9017e2912783c0530ee53c1626c8f009e0713a4331851e9e030e2c17c48e791ce021c49d4eff8bae0ef277ec2a505813bee1a28343032504a607d8128813f11b404f4575811604822b4c5690aea12e277cc4d909ae0f9277bc4750d3635843058eea9deb051c0a281e09de711547454ef188f61a1422a86b29ddf0f141f34eed85aa0b641ca4eeb8ae6159c25c4ee9895212743154ee786be0d5c27f8d6c9dcb149c18483549dc7137472b82fb04db024c09241bb888a10fc20641b7837609b40db4ee1853602140904edf88de3b7630a869a9db705c40f24ead8d063ab2097c2ad025d3b4e23a8d6083d70a3c0f58ed29db3135c2c484af0c593b5e26f81649dab0ae40f3c64309121ab20f2c1e704f60792769c19b03713b460b882469d9f169c7624ead9d5a1a52766c1711d9737d40f14ec98d7610ca763c4871d8b0ae435746cf8d9e1a8a761c5ff0c0627f206bc3cd01ad3b0621b840c9d7f166475ec2ad09061a9274bc0d91d2d1bde22e8694825f3424097469788ba1a5a15fc28f1d761c1c15f827304e206e410b86ff0ded3aee37a86fd037209d410b46178c2e1a6a2b5c5770ad612e275cc2a71d3b11fc74e4eb7854e1a8a75ac7871d013ace14c86050d253a7e2338487056e358435686af0ade3a7a758c15504453abe2cc86a49d5b1c043c24eab8c6203d41234ea99a3e1a52753c3e91d4b11141cd4ea388ce1a6a396c72d06e93a562338e949d43137417c4e9f8a0603ca74ec6370d453a6e0aa82249d330f142054e978bee089a3b4c3ab0ed1269e2fe85ff134d3a562bd8d609d27087c2c847678ece1a92748c2ad1a16))) (q (ReplayFast.packedGroup 6 0x19d47f08cad21aa31540d790df8316312286ac675195a13f418b90d4a1bb332418d8cd8a1b732b40868c1ca1b330bc60d8c0d0062396286bc05b1b0d1b3e153847f0d9e40127f0cfe119793f0e7e18eb6a1ab0c6c19a8b371c9632c2869c46307c94346639831b18e1433e222843907c943362428e98a197118c1f290c9887a12520a9c15302d1431e62f8cf3042232d2813c013204d34066808113066a32b2680cb41166e0c6c0868b4b1c462c8a165c27b0595318e65c8c63042234026fcc4651bf21252862cc5d0636314a861c469024943062318d189c0b3a2c7028f42a06f40dc13550bf83f2404285ec29303f215747549010a17713fc18650b9855a3a72821c28d2085402e1d4900a9f6b099c7da4ef3852e3bca201c06308053d8e23a8f6283df13b40f74ead85263ab275dc2951d753ff61488ffc82c313440b050b7853604827fecffd024142d63618f56a167137417e50b1854a3d0a7d9c0a71f6542be3bd8222a15b00440038096a157143425c4f7f87263dfa854c44508720fa2853c1ed1271247e0f881f7123d429613c8224a1470064005809aa13f050c84f50a188ea1a7a84fc1470385401614990049567134c17d44a189422aca7c5c1431f15427617c800d0971426e0fb81f10f713f5615282c29f1705140c74f7f89b23e2a49dc373127534461528d108d633dfc3584c058d1208046024f419a1a3f524b8c1ed12e1080e08b8d4304060a2a75ac2931d6a3f6a69bcf41052634da35cc6b904d51b262ba86c9202140ee236903aa13311b430f869aa12f0f147b0508f89be189a336cbc10cda2f727efd065211e12e26fac26102e237d473b416589b605920abc1571fbd42562e38c96a12704145fe4dcd80663732848c009000e02aa847cd5d003a02a2846c5810c261a62845c46d1ac1422626b862c9f23029c7a242ab85563e42843c0811f3941ce2ae9072a10b075c6354217851a085a841c55d1a4142061498694a0ff18fc323856aa0fb409470945ef8a1217ba83dc5f9027141e601b8db4a0ef066c14a8276a0eb11743a450738bfe1a42838c57d1ee541be07a8d469eab09847aa5007855a401c74e4c37801230da836c2af1e1914a6294867ea0d7061433f4fc1856a05c415684831eaa3f041214ef58036005477a506982b20722833c1c10a8a136c2c3506580360054054506380f60d9a056c019002602b2817c29f205d418601d80eaa0bf02d478e4d0982e20ad4684505d82e20ad46a95019854e406282dcbd7192e02e45a8500fa01e063a82ccb5117fa040c6125057895a12cc2d650558032002c04c505380320262741c1f51d0541461469044a09f07c47d6c2911f59413614c86f69a93116c6a48eb2a097093c7fe8e8aa093050c0a28190a08f192c33f4edd88da3b7281bd0370e094116153904384a20b0281fc705129a3a726d3cd0d129a3c7475e80a1207d11c62388da6a08314ec2f14ed783223b5c0ca503f8b2607a27ecc17b1a8d3c3613482ca9b4f15fc309869e8c030adc7ec41a988e2369c34d856d0afe06a22fcc2af1e19126e2fc8601093540f627f84b8a077185434f503982e2351a765c2b502e2097481c86d90f1e3d6c75e86310b263b2a81cc25d055a120c78e812b014203d4818d0311ced3ec64808d150e0e10b47d8503185023d52723c03b1c8d3b5e01b8ed69a7334e48184d7389ae35ca1e3c2090c1a0f1a81bcd0d1e3940d626a81c89a731b443c38d38a0671344316503188c23a2a22dc29708b6038408f4789853e1184361877f0f1140be7fa8d490ded1e2679f87890d2940b62ff8cbc9fdb118414f8fed1e7d40ae00d800d013140a616d82d507c93e062d48f80a04f001c07650258022001c04d502389060ab40954f1d855a3c72810c46b073a11141f645218b6a0c5c2904e5b862e396a80fc5930142079280ec3c520370bac6b8416389ae1622073c0e702c608a280ccfc30d49342e75e82ad0906342a77ac0ab1de9405e02a8dc8a02b136c2c4460f8402186c3078f6c9c071a3470141db83b63752809c3c508d60bac1f24f938d163e4a6c9c46b1b2509b6239826c98133024131813882b7039c0ad5011851e0b0a64ac6211929403e29e8070a01311bc804500d8446137c113500b874a27ca604cc09027140260748d188d7f029c35f50078f1e1b647a15005854e0b0a801c5370d013ad668f82c29d1311ac1ca46fb81ba3ad20ecc2a91a1a1bec09681d908ee3a22800c2b305953ffe29c85e29fdb1b447f64ffd8d920b027fcc45b1ff13fee10d81249ff3037408f4ff780aa01640f04e879d0e0b2a09aced302693f0631880f51f813fd614f8f3a9a470a7c6914205879618fc30782048c5f0ab4241862f1d791dae2a9876a9a130ab46844ff384c60b2a7f8c20104810dee1d5837a9f7b0a7c2308fbc9fdf041c58e4fed8f0e0ba27e9cfd3166537166e281c09d6b0a7c69186d11d693fae36c878f1eb53fa61548fe284330864145415f82be039c1114e898b261aba158c2b1059534260cf81e11aa602842c98d091e3905860b08e889fcf0c5c28f4fe5857604e27f1c5991f2234266848ebc9b8713340188dc29fc30f4c6564fdf812207027c1c46f1f053f7631880f504953f4622e83710d293ee61008fb91a4a1a2c7e84ea788d63a9a6dfcdbf0c113f6e14986929fb3195c3584edb8142) (q (ReplayFast.packedGroup 6 0xb9c1e88711082229c43738ade8edb05fc0c386710002199428f84050eb21c54143827f0eda078c281836d151e3c9c281836d151e2a440268a5d00ae1a3434586890286372405585ad149a00747b2837309b62a5a3b6ca91009a02bc52e4763850609fc1214671850609fc0bf8187048519ae28285b68a3f09fc1418a8b048616d4550851f0eb21c546f28a790d1a112414484410876050c6f18aa505ae142471185ef06da0d2426d84df15462a9c55582e3155d147e0a1851e8ccb061c0bf818b02861d5c3388aa915162a8428fc51f156213b43358aaf0d1a39a43378aa3092e37dc34e8aab0a063c0455685c1154d147e2768665092e147c6fb84c115562a8c1b68f01154e3844387c5c1154a141455646e39b320782338c18b02fe061c3ab840515e9131628185b686db1a34345814305aa138425c42e3898a0f4c1b682e28c2f072c2db4405806e1a34224868b0512110421d8143080a0b5c30b84e10bde12e427285050ce21db433784971b36173457b8f0515cd185e34686890c2e2a3455b84ed0ef238bc55f85b91e6d185e16b868d08921a2c14484410876050c30b85ef0972139428286e315962b3c3328d9a8dc713043bc851f0cca2bfa358caf70ef22b2230bc4db09be185c2768a97153617246dd46178eda19ac57c44058d1a1a2430b86b115721c3c0e58ac5080a2a3c3718e2f0a0638ea202cae31ce21bbc39086b507e22b540298689098238bc20287630b72197461a8b068e1f2ae43448a99156e1c3c7174ab989d613b45484a998d1a1a2454c85030b5e16e47178ad495332c1c3448665092e1c3e2dc80b08dc72a445478a9d0cca1012358c68d0d16050c16a84e10972139428186b1151a2a743b68665152e125c78085cd15251ac6338876d0cde125c2e686b11c222b6c7808ad68d63340c7808aea8ce32b0c7818663097a125c2e686708c2f185c55c8add0cde366a30bcb011b362eb430b4671957a3c0455d46178cde2a32303c71d0b6a38ac54c8dff152113f626084bf1599132673183b31b41131e27c8dfd0e1e36da24cc4dd2181122e39786d10ae91016260831d1bbd0f86276851e87bb0ad4358438988ce185a0a9c2b30d5905362668152805306f418b8029029a0e240c290d11c460434607438980520c5c33a8d00870f31246308b4a829b19d40de8029029a0c5c680810d0222307471f8bf6829b19c40de853900520c5c19a831b029a388c38d8b4b19c6062c26483d3218a00c472c86e50e3205a41c2c369077905360148675062e05341c2818b1a01053633880290cea053418d833519c633cc86b8b5a870b06f418d8385021a30821c2c65d037a00a433a814d07a6132419a83850062084472c810d0dba1b8c61285b50ede38943048ba3182212646fe4385862e13f47258b2a829b0c5c1d0871b1c460cb486d4029871200a40a68321070a31bc0c28c72870b314419d8d91165d053663a81851b2231ba014c389062e06f42458c6f007200a40868db5184900a61c4848b18de131c299831700720bec23583d103160f8429c81bd0ce219741908ce30c0e317410884cb00521b7437185b50ede182424c8df31842053420283851a3105361908ce3029a04445fc414d862e317410884cb005231bc01c82fb07a20e1a014c14d005206bc5c38e0d19bd0e1e36e86e30b6a1dbc30484991be62eac6104385862e31bc01c82fb07ba31745768dd9070a0e1c66f81c90b9606bc4a94aed95da0c84570448b837a0e2418b8e23021a309419d8c5116450f861c48aef06760c845218ae30c96394a1c4c2d50a720c5c29984fd1cc20f84712848b071209fc34582870d1a299c79784b9213a2c040a181450716071c5448a9f03d22bf40d981d70f710e261f083171c4606f41c4810d14f90e2618b83e107120f8418b84fd1e65122e73081bd062e0f84711810d16d50e2620085330ce213f417d82f907120e046ec8cba8803100474643e19cc206f43388c8107c2062c780848b172a2e1c5b78b7517222dc410884cb035e053436e85b51bc5122e1f08039062e06f465c810d091532e66da807100aa02d40868ba2891736d460843e18a6606f418b8b1d00860bec17c83dd07c20e040898a43148204342268b2309221014322848a99030614089810d047e2c8a637cc6f06520cec66c4c6f96a20c845a54b1d8226044458e471b8e3633641968cc498c30cd46624c55821a2c8a624c31b06522d0238dc2ff06424372303cc51191d06f60de83170c0e19d438d804300722fcc59b83291962388c0818c1a8e370c5c6248b37065232c4711871a98930c5c628818b030a32c46248c8118de0c8427c8cb51e02398465c8b79029e1b742da8dfd1c7a2f020dec6750c0e315459b8c5119620d4401c818518de014c27c8c61183606f439186f100e201540b68c81039e2f02630c6070cea315459b803918c132ee68c830c98ab181c33a8c81017e2de473080c31969181e33a8607166e320405f80b916f22f04039810b1a76306a38dc10b18351c5e59b810f17e5181e33a860719011ad627c8dc08c0f19d486a8671197a32b42648fe10a6613f432e90df1972062c624803108221c4c38b871b0b6a1dbc35a853d0a72061462a8c6f0356181c65d8bad1bde32c40278e2321b1181e2da85451aaa371c3478cb10c0e39ac24c8dfd1781437e33a90df0ce2) (ReplayFast.packedGroup 6 0x1a76249862589221132283c2d705aa141c1d0871a8a3f0cb418d8b4288f308047584141862e05021eac1fd04d509de2b28ff48283005c0078070827f04fc0a0827686e711843968f18858f0dcc1148479115235243874229858e0f54007811d003a213428f809908f208a44348625010e0ee45c64625a05e22b2303c2d705aa0ee429d83548b7703ac1f5447986e616ec44543738452118423c837310c60b1c16a87450d861dfc34e8d231e7e347478c80d9010217dc2a9902110fd0dce16386070e8a1b0c3bf8f3f06e63c62303c22908c211e6247874f08ee11e2163c6250452141c23082d50c0e0b1c35887450eaa222a2b2c0871cfd0b1e16387490c0e18941148507053e1184454886908f2159424742c78e92181c31282290a0e213423082db0ea234743c282c70e82348c06c901b11521d5623c848e8ea31d242fb887f08d640a23a4c6070c4a08a428384611a921c3c23c848f216a1d12303c22908c210d423b8607091e1d143618f5705b20b5423b822908c210d4303848f0e8a1dfc78c85530d863cfc040839d0d62021c43446078452141c16a82db0e1e35244548607205111e616b82db08f211ec4438f111149189644c82290a0e109c31245078e92124c283474985aa3322312c8c708c21a3c25184b505aa1c3c6048d490e92189c454878507d60b1c06c8d228a3f0ecc28f42298452213227ec2a7058108a61d082d505ae0d5429d84fd07420b5416b835506ae047434784a30042003c25a8755031a062c1148c090e1e189c0758d4907d622a2114c3a1023a1a3c2518021001e12d42dd80ed0c4a08a428f875110d23524400475587420b5416b853d06a9147e232851e8ea340bc448470f9812204227ec3a105aa0b5c1aa841d10fe13f438785370e9f109c44c470f90c60e9c44846b18d861dfc7bd8d228d3b1b0c3bf8d2307b234722ddc2d505b6118c2dd860787ce17be2fb80d91f5d16ee16a82db21a5163e34484871a5d15967ba87448a3f0b6416a8eed072e154c0408fbc87ab0f4c1ea8fae8a0f0b545688ad5092234ba27ec2d905aa0b6c23583e51d120e5c2fb855301023fb226dc6770c4d104624e84a70b150f860e8816a87230f9c75083e886db121c1df432b80620b9a144c5090d3908761a28e54827b072c09e40498822356c024421b8a0e16da0dfc04d1c6905f62a085bb0ac90116346868b05ae42aa000c001148601140be851e808b2a7c0008045148501263348dac808b1d5430387790dd61c5410e870f0eaa1de42da8757008a0cac10e8ab5043602fc276868d0d0e13f428e85b900923cd452a81bf15f101263aa87790b6a1d5c022832b09da14742dc8ddf0cba0124303821d156a1dcc10d80bf05120db428182590d620e44529436d8d1a1a1c6818a57037f06fc80a42898d1a1a242d686e715fd087655a86070eaa1de42da8757008a0cac10e80bf04361d3c52a858f07222be210ec4e10d161a1c10e40458ef216d43ab86eb0e2a1d5427686070d161a1c02283e109c20a2410ec21d0c5a0f8c0878a7685130db427082d50d1a112414484410876050c26d84bf14c62abc56f833d0b9a17bc24b86631605011602283e18e1e13f41f08751004e0cdc21082e68ea319a456643e1867e0f82387c68b0d0e087426f862d07a22b54171c4c1066e3822022c3a10d161a1c0228a63043a423c526865d05c60cfc24b404589da1a2c3438045043a423c526865d05c6146a022c4ed0ea20114387834115491d467928f2315be0c5c798470f808a0c5c1a0821b15b5011627082870876111c731875107d2071402244db89b60cf428e85cd0e1d136e34684490512110421d8aa715ae2ba42f7850515d62b9c32f85c30a350b8e2dc82e309b62b8a531c4bd097e2be45748f2515bd2936270868b0d0e087431683e3021e29b22c7c4e10d1a1a1c10e815515f229541c9858e8ef31d54276876d809238c210dc5c91e35011610d80448eab181c0c48af48dcf1a2c344865b07e21992338cda31cdd19ae31b8b06825f120c09746659bf61ad230bc68d0d160b5c81e4607958a044c0008a428a3f044c56244db8d1a1a2479b4407897a16ec28d44058096355a000c001030e05fc141827f04810b8e2e18b00827b1a34344866a8003000418b90788003062c00082e3027a2b62171c001031619942da817f1bc62a5209ec18b02fe000455486650b6a2a5409e8a7b062a19c209ec68d0d12013c6f98def09ca04f430b8af28003061c0bf827f050609040bf81870cca147c20287590e2a000427284ed080e2ae2000c6650b6a0004718800102fe061c332851f0e3a0b8c548830507e2181c26d868d050e09fc34485030dc71b8c2db46078c0e366452e44db82fe2a44332871d09ea2a72171c17f030e199428f84050eb21c5413f828305c6090a203c17f05ae00dc346868b0876111c0a1836d09722a3c26f815d1536311c53580cf18650b8e16b868d08920a24220843b0286142471185ef06da0d2426d84df151e2a4c54b82e3153500060bf81870cca147c20287590e2a16d434684490512110421d8143000219c437382d70a12101c2f7836d09be1d54547841115351d56715816b03961d54531841114c91b9e338800102fe061c332851f080a1d6438a85b50d1a1a243b680530dce05ac0e884c515b91b9e143827f03c6140c1b68ac70982)))) (q (q (ReplayFast.packedGroup 6 0x2922067c001027a033c542413d835e06b452840cf8362292a022ca231312166450e4029827a033c57a804515c600a4194818d148504f60678af5005205ac0078029008a2b8c0678af5027a075c346868b0d1205b458084fb156a05bc25c818310b5075e33a83f3160d060e1f8868b0d12196c335885482df13ec0008a890d1a134c267852f15aa12d457e416d808a2b8c5d68ab4827b033c57a804515c600a409e8b0102da1c8c3788183153e014c6f78ab482db1ad40b5c183153d04f60678af5008a2b8c01484fb0d1a1a240c1818d153e290c55a84f900a61ad439186f102da072c06185af0bae2bba067c04515c6000454484c3064e033c58383f30cc60c02067c029046e2a7c0228ae3019e2c0419380011512130c7838ab4819f01145718029019e2a7c11b804515c60c9c0148441088e2c1c20483f30cc6098450040cf864e000454484c300a6033c5838f031be213d2067c05300022a2419384c30a061b9c32e816e808b04f4220827f0506111c022840d0626092a022c045027a2c1c0678e5d15e9033e0008a8915aa133401880290d161a1c27486630666012471b8dad160a29dc3ac821f019e1c54381832b00760f44844843a808b04f4022850d09fe2bd40b581d7067e290c11fc0391b69075e09e80450a1a13fc0b58a9f048208fc521416b84fe0a0c1254045827a2c1c0008a890882111c0b58af50986075c78187570b6a011453f840d1bca0c4c54f4045827a2c1c0b58af500022a2426181d71e061d6436f823f148600941ef8241153e051402284d90d3909060008a89160e2bd42618f030eae16d4274876c847f018c70f41d7827a2c1c0b58af50cc613a4014833f0672290c577805b1c863c046ee8b0115fa299c20381810eae2a7c2da81d7009605b20b5c68d0d16134c6ae8d7e827b142409e8e4b148504f6711810b14fd00a656280290226290a014c029153e35dc220844702d604f411f8408827b2b8c09e816b158a08fc583866707e641ac500416b958a043453f413d801e0514346868b064e0c6c57a8ad50a02134c25c4029805209fc1418167048100a60b3827f050600a4711824280532ad409e86ef0e421bac36f816704fe0a1c571816b00522c040f183e11bfe02bc53343e180022a24190832706362bbc57a8ad51cc23c0452d814f15f905ae0b387628053059c346828704fe1a2428180290cca0fc437140298a060c84193831b15de2bd456a85d7005218a209ec13d1bc62b8a09ece23160e13dc1f0816b027a2c0221dcad515fa00045448287089210ec52d81c7073a06cc49d484d9d86269c4d6448d849e123241cc3c507c920b64808d0f0555071600781c5038601cc6bd48119e1e3492005c00b1bcd20060fb90108fdb07f42e842c7851a0b1a3efc4870d5113f614884fc8f8f0adc35747bf977a4214651401788f6005a3d6c2ad1e851e8629b867e8e8f07b47e5469d95fa06bc55a400f85b2003c445460784ba0ac22d6cf8d21610c760358b41063a2d2a2bcc0a703da2e7a283c2a5217d0c7618e8b54896b371c36e874e89630a8c16144ab83f6173a251c2a5052234b2246d0b11a1e3bf21c3c2611da10b6e395874685b317e424642d78a7601c216ac2a91f210b2e2bc8ed2858f093c1604227854e089a114c2931f51089e146903f208905061008257044d007629b85e2802f0ea4247400f9002181c00e82c710020d4c114801d10020ecc00b800f148a1a1c34e400f8d0e003c6e5869c803b050416b82d5003a0d5c426401d828200744264021851e3ea200ec2d50452119c16c82cb072e007400785070b0a025c163818505b61a1c08b844d090a12d42c784ab0a7a196c0c68021002e040412342cb828221341148467092a0e1c24284b10956163c2d682c705ae0b541ab82cb026214f40c281e5094622944168899110e1f7c0f98f528947236445e88390fda233c0f88f528597003c00e809905ae0b541ab82c70962128c3d0858b026606340c582cb03811e866b182288b1f119c2b1c487092908a62b1858f028208a43d68487092a119425884a30b0e227c007801d01321e84431855b010e0eac5c447ad8d1212c4251869d109a227c1d9858710c6156c57d42298ac6163c0a088d304521eb22c7c11708d2163a2b1c141109a22440a082c70ac60b5c16a8357096212ac2d68185002e007405581e5114a3fa43ef45638962128c2b187bf0b0d158e2b1869d15f61efc40845638ac61efe1d9884c8ac7218c448889f0ab62bf2163c2c705aa0b5c400835509261f1c1d98141096212ac251800f003a21a434e858f0d0e0a1c00085ad0b0e070c04d886f0ac61efa437c001150a2bc457b8a511a522aaa434c1170f410b1e16a82d710020d5416386871e1e1a72163c2d505ae20041aa83b306b6007408e8f1f058e21dc0438a5914b61a72400c14110991f1e16b82d507720d523dfc8d3100221da2b1c7bf10de158c3e347bf8ab615743df48119122218c400c55b113d1de6242840a8ee7322c61f81b316e51d562338751890a12523a7c1af1b6d1d260d784c6870f005c00e80aa828305041c3471b86520cfc19a8cc08e1f122422646b186360c9c59e414d806205321c3c2d505ae0e1a34ec2d905b61a72283c4651dd90b1e1638d750a0e0b5c38786b106362b82387c50705ae0c6c57146b185ae0b6416a82db0e36) (q (ReplayFast.packedGroup 6 0x121c767478b9e3a407c75e474781b24302195c32b019e025c13380b302711afe1db85e281f30d5c0c68354815312b42528145001a00540a180710a7e064a04bc32b04b203e404b80cf0f7a005400d86bf056a02a43a387d48d7f033c3de87f71076129425b87cd107e189c2ff8ef50faa07b46524097819e1fdc3de800d003e006c04b879701d6021406d8b6681f30cac12c80f88bcf1e743d1880881f303e4402909a81f303e42f3463d814e2ee22f3cf0f156a350a07cc24d002a006c150823104660adc15a87b91e9a02a438287071a1a253407c8bbb0af3029c7ad87f481f30ad43ed801500360ad405482b705420514155881d2162029c2bc8a5f175e03e483b84f71c62179c376873f0c790cae06788290d7e0cac12a889486571afc3d98f8b2092033c0a2800d002a050c038832b0a760d441a5835311961e543dd432b9f1641240678145001a00540a180710a760d441a5879518f631f461d8c69099a13e4029842108361e2c19547bb98f631f461d8c691b8631fa3d9cf8b001a005471047af88ea04923cac7c5106a07ec3de45798fea005400d80a90af1033e15780ce83ab164c3df81d503a22ec209ec8710ff9033e446813d019e3c347f986870f2a203c3d785ff11291ebe21388148f2b3fcc25284b7111a1a1c7868627160904f644686871135033e3dd8ff3111a3c34006801b104204c404b80cf0aa61ecc25284b70d0e189c09e8f130f2904f60a187af010a3fb409e8a4a8f5f1a1c3d78b048f671a1c40c87b3010a036c52447bb9fe6129425b888d0d0e3c3431387bb160921c62ff8870915b22b446d88190c0622ca456c8ad101217f440a47af8f6617fc3d748af865e386a456c5ff0c0a22ba16bc2d7209122360a38149110f3c3c145480f918a203c2ff88c890f700340a381430036371484f48778e0a212624290968f47036c3d148438b0e427a3e2c1f703fa1f12418c145028e005400d905701560ad40f44821801a007c09880ea900b0ad477a47e1814e1faa059c0b30f8709a435fc145001a00540a1900f209109fe1dc8f9481671afc3e18805090a09fc40487f708c602ca13fc829049e0a343e186bf04fe22cc3f0864511691f860a28147105a3bf43f0887b0e0909fe40284851b021afc41480b3826620c424a83c5022e121425984ad094a05140a380150286006c410884307ce048c0558d7f07660d242c38367038e1134344827f20ae07a484d8a39149e02cc5304843895a00541dc8d7e9063192c30f4821895a00546c5480da036048c6d5448d851a1232402c01f002a040435f880510421fdc40690b11a1a1c143fb88310c8a2072418c293028a05244168efd0fa609346ea4821803e00540808145104220c407d86451086408c36c878f1eb618c4130824690431afc40282991091201600f80150202052440c8877107e230414682a52162343438282bd03e23d543f947c38f86003400f83d101e2129425b86bf0c5a00544028887107e18144468bdf0202192c20f88211153098429e867c911b051407a80fb106209841f7488790ca226a441c483054a0a340a28147058e1f9438287f310f70ad46d3485f854e217a432c2a510bf221c75947c381be20123cec0dd01be1e5235fc79d0f9a3b7c769880508ce003400f80f1026204943e1887b10520a3423386bf092a1214424c48d11051afe0408553071e217c150888d056a07f435f87da8f87003400d8e951f8e026a3cec805001a007c0758edd0f3a212406d8687028e052444c87c3148e04cc157828a8f87021404387c31e7a2192424c89908ce107c20a8d631106121424a8849096612940a3814307660ee40e0858a914b0ecc24a489f8772125244cc00d0036025c79e902a912303d4811488b852e412a443c78710ff1aec16347cd822e1a1c6a147c98e0a10b471c47bb8f921eec2ff87cc90df045c43747cf9a2209aa3dcc2b7056a1f3c3dc909b014e40da43bc819049e20fa437c2af1a851c6e32986a88d6313fc714451f8e36147c3588b3890d30044003809890c73c5c095485b8b0a3dca42ac68308b21aca3f2c2a503e23eac7d9476d854a0a443c6878f0f221b0c36c86bb02423c7405a82c28c9b194c32682128ec70a4c75482c28e070a440428fb7216d1b9e15382c68bdb0a2c2f6869a82a7121c0a946e383ee401216dc2db06e91aa624486a88d6b095477e46938d861dfc6918d2b0d251a7624384670d5a03cc357466b890e02c2333c323076229cc71a44b9894e096c10084a9093a12e2332cf0b211a35842b7821281e7140c6b0854501e519163228f508c87018418746298a8a141410942ef85de024c1cb461f890a39321eec03f1efe0bf426e869e801f003c1ee4203801e080a307c00f21311776007907e8353003c0d445af801e183a2b5c00f1f01069e00781a6850b003c1424569801e3ee2280c00f1f3113d6007856a8973003c7b644b5801e3d8a21dc00f1ec910be00785dc880f003c7b443e1801e3bda1efc00f1dd50c4e00785688603003c74f41a1801e0682120c00f0c3d08de007842e81e7003c0794213801e12e2011c00f0045083e6bf84a706cd075e24486430d51060e3f787eb0faa1f943fa81fd1ea505be01c82f682db00040b68a83150e084c534416d841e084410a8a6e819f00040678a81149e06cc555416b80e200d4092413d842a) (ReplayFast.packedGroup 6 0x120c45144b7896e12e6230845d0f3512de34182d305a210cc36888611fea1e7a25ac55b06e512ce2fb9012895b0adc17244a5814e262a01ec19f040e070c6a0803d003d11ce0438fb3014e07d469a443b85a20b4c359442f8ada008a076d0a51fe100ee01d905301d9101e15a825d1d99005e228801687db30244d4427984f235121efc55b0fb5085610a83de87c31794330863a87bf36fc0a8432b89ae151c01142d78986146a006c00d05ad0c4e006862881e700340794301801a1992172c00d0d390b2600684b8838b00340e24289801a0a22007c00d001d0abe0068616850f00343074241801a17720d4c00d035108de0068472844700342b54213801a0a1a0c9c00d0c9905b600684f48293003425a4147801a10ea0a2c00d085d050e0068406827b00341f040eb801a0f7a059c00d062502a60068300813300341204097801a08da011c00d0425007e00680228037013c700400da0f6025c0064015890a35b2006c32b01320034098887a801b129425b801b0166189c0b684b3095a005441f87f70f2e2abc00687c9056a1f547ef863c801b003400f87e101d6036c5f54015803602cc04c832b0ee21eec84f8553002a04f405488e2827b05b409e8d1f0fa504f68408db908ba04f2054c8831031006e04c832b028e050c0e1857d04b2051c1958d3300361dec111409982920cac0d584ad094a0514006801f096e050c17282c90152063c0c9853f062e0abc3138098855f05140a180a9031e0cac17282c90ee20fb2054c32b05ca0b243b882af01520fb6131874a859312cc2528095108502a625284b70292189c17280a9062e0abc19581ab001a007c04cc01b01321dc4075836908ca1d2c164909f111a0e4c22383ed0bcd0b96195814702860702157c149065612b42528145028e050c0c8853f06a207040a484ad094a05140a181910a7e0c5c19584b3028e0abc172858703850b9625284b70c4e0cac0d5800d003e0da404a85bb0bcd0abe0a484ad094a05140a181910a7e0c5c0b6832b035612cc0a384b70386088c2c3812306d21dc43a582b11fbe0abc5d382e51769052619584b3094a051c00f8149028602cc2d98e9b0386088c699861d1c390056243832b028e050c23481c1092a05140068147002a050c00d83b9076e01c404d81930bb2070a3cbc83b0bfe1fda3a5c0970f2e1f3441a8097107e1e5c0a381430e9640bc69981c3104a154c3d947cd907e02cc3e687f68bcf129425b8627001a007c07581430bce22b45f282e517e91f863b887968fb711743b147d7890a3d3a3e9c26b200a093c40e47bd8bfe319a3a5c7710f2e1ef441a874b107d1f3669c883a8f93045c6a147bb812a15f43dd47c388c6227a3c9c94d1a1a120c3c9812a8f77051c0a181c68f5334344a690230f273aac7ad475182b23d9a3a1c5e10a8a178a2d7c195006e064206bc20701ad12f615290bf0f9242f2239c25b0b5d0bbe23982ee82fb12f40be44db89a2136a3a0c4630ea10a162318838837f0c8c0df427b84f60a122a8c5710aa11ab61a48e448c9b1a1c7e445af856a16ba2fac29520e515a60fc9082850f096c2b44161899e0582142c28705090b5e244864d0d590a8610485f483cf0a9440041d38566079a0c1c19f20e105b619588050306025c0b641cd83aa2f6c0e78c7882db427c2a98f0f05ae051c0a181c1054202543c9816d0fe61f4c3fa87d70532117434a87850e8204c400b87e882db21bc2528f0f05ae051425b801b02621dec83287c30c4e07340b6880f014e29920e6c1cd03a629720b6c4a5096e189c3a1816d0ff91d0e0a28743103a05b612e816c8e8711443a14793828e050c0e082a1012a05240a1801b04ae42ba16bc14702921a24159828a85430a843f9887b03ea2342150c14702860704040909f0aa63ef43c9887b03ea1ea20c1c32b213e201419588290f760a840c181430aa6051400680150af615f40f887f30fae0a4c22e86950f0e1aec160824d05ae063a3ddc7bb030707c40c187ea8f8b1a1c14547bb8aa615ec2be87bb03e21f5a3ddcf0f028e0524145868900521f140f887f30526117429d869520921e1c1268f7c8e870ea40ea87428f67020404a8fbd0f2d173e15c828a8b67099c059457988be3ff20f9c1f30b663afa157c0a70fb5025e343888d055e025a0c1c1fd03ea1f52067c2971e75025e09c80cf1d2a1eec04b40cf819e1f340c182b91061060e06787cd056e205406787cd05421eec3d982550fc207f41358705129a173c0c18631046608f460d810b10120e842bc86b88b9f20543dd80cf0f9a0a843d982550fc205142e787ef048d1f8646a87eb09061f84410c1f10f9d1fbe07a81fd04d61c1468687ef1f4e1fd23f7c1fd04d61c1468688908f67232c46f8fe30fdd173e12c87bb019e1f341508815049a173c0c1c2bb08ee12140c181f104d61c14686894d0f663abc45045cf90421eec25284b70c56033c3e682311bda205415d80cf0f9a0a843dd824d030607c413587051a1a1ecc38586b708ce21c42a984950742173c2cc88a090e33b4c067482191d6033a40ac0cf026220a2404c4670929033e44c80cf0ee220a23e2c2a705461fd22eac5d503c91eee1c480b2819f051c0a181c1019d1ee605387ce8f673d0c45c42238292050c11147478bee1d1a3d1cec1092917be11285ef04451e762438f4e8f2b))) (q (ReplayFast.packedGroup 6 0xdde76e837708c222721bbc685019e0b4c16884830d661b541568f4311090dd620d80cf089e214432e856484ef02047e6426f814e3a0a067c1d7105604c425b85e7019e12e43cf845f04ee117c16682d305a2021c1bb872f0e561b4479d826f06ea120c4724375812e122a067c5e7096e113c1ba83a3019e216404b8d6310ba154c34284830b65033e22f82cd05a60b4404383770e5e1cac3688f3b04de033c241842911ba025c47040cf85a60b4422f82cd010e0ddc395872f0da23cec13780cf03a6120c38688e486eb179c25b844f0f321d1c1ba87b50852107c3d88edd0f490dd616682d305a21a0c22e83750e4e1c9424187b70852074c3d845e7896e113c2f3448b9ac6154c2458685090616cc3cf448b859a0b443db88d708be3a541ba848b0fa112e622784b90bcf0e9442544b9812e0da425c889d0f3e09de16682d104ed13d61b18022896f121422781310bce301c227874b092612142278029078a12dc06c8d7107023c3c22644b7896e10a40988485112e0f1416982d103a63b743bb88e50f6e1a0c27a877b9a4611845cb47779ec222743638d230f3d179e422879b0852107c439886703a60f1476e887910ea12e43428483055a3d842f386c7020e348a3a3c5530ab6358c3da44b989721ed422f88748c7b1dfc3618d230e8e34720ebc44f109610a40eb4617890a37b20ebc617089e212c0eb88611e9e121420c88848c2f223c15d88970266045c32288a3054e3fa43ee86170a0e0b1c3e08213100d185e3828d0d129a408c7ad80f50c620e1a113c30d061e127400382f883af075c6d482268c2b0be4142456b80c635fa113c44f044e212c22bc41f0832229a1b9cda51cce430a113c885044e2274341845d054a120407d85e6844f3b742b541d79146185c22b83730eee118c0eb8369089e12543a0809f087a22ec4098227119a185481d90cb1cf20fa230bc77706e63a54227884b074a185a22bc63d089e075c42983730eee115c3d58edf119a113c21488528c7b0e841b98777089e3a5430bc84b08ae1f04044879f013e0b3476f8ed30aa6225c1bc872f0d76414440343738576113c099884b0eee228c44e8429112e3c2434188070906093c1b94565883210a445f451b85ee0bd40038d6a896b113c20f884a88af0e942b2437385a60b4422e8ec90bb9075e0eb82a5090612d444e851b08ae113c1d58373109e01ac0fe8fe91e8a1f8c05086170e0a34344a690230c7a3af230bc2c71e8e202c1c488b086e7075c24184b5113a0da41b98edf022e16e40fe8897089e00a415d82551e8e40dc38288490c2d146e16681d70d0a0b4416984830e4a1c9c1d583750aa612d46b1889c896b0b4c168851a83af0eac25a889d096e075c214889683af1dc41d582a5089e0b3416783891dbe23ac3058ed31dc6135c2a98cc506261dec3ef81d71d191dee16682d1103e22dc22b837510fe1cba25bc44f109512d616682d1096d0e8e16682d109690dce1b988610eee1e7c44e877b054a117c04f879709ea0e8a3cbc6851116207a3bdc5b9089e0ef42c74777889e1d2e425841f10f91cb60fe8fac8e1b0e2440f43a388be0a4415282d305a21c0439285e70e1a1b1c77e8105023d0dce25c8293089e0b3416883730f321e6c37b855b07461cb21b9c44f06e6156c43043739096218416682d107460dca25bc29308ba156c39686f686fb1cac1be444f889e12b425b469d85720b922b2c2cd05a23f1422f8564896f12dc4514665823a04ca25bc4b70cca0ecc43046658cca113c2338495090a10544424665889e119c24a843f087a12dc430887d1e7a027c80d87771b5513f612a84fc8c2f120c15680a1014e185c3f38833117e22ec0fe8f470e0a34344a6812b0c9b1a9431ecf5b0c7703d4314c5930c4f18c481c4617855a106c7a188cd107a1fc4686848d0e0a205c2838d250f9512de2278467096e0ee424a8485110a120c156868501f6179c22f84570f3e21f476f856b8836225a25bc61706d215ac35082cd059e223c25b80b10fba02bc2cc8bcf17a60d045e3461786d215ac053888f0fba12de2418685089e12dc4158d630aa616cc307c1310f3d16ce16982d108be021c72f44b7855a07f47d6879f096e115c43e8edf112e106c7a38877110912de24182ad0d0a0b4c16887250d66179c382878d01ea0b1c1358f5b100e09343188244889f0b3416982d1113a1a0c22783a107660ee42d984f511460ab4430845d096e1c9421982930e0a1c9c36d82c320be0dda2d9c44f0766218422783b907660e8444e860f090216ca307c45d0d060b4c16884b708660a9436d8f430b65113e307844f0c2e118c24a84871145185e4428415116e106c32288b0889f183c22780fb1109113e24182ad113a1a0c2f384610f3e120c811860f113a1a0c15685e708c211742278495087a10fc30b86290db21e3c74e8131101a189c41346298f4e20344354627891a21cc78487fe8c2f22743418483055a179c22c887c8c1f121424a8469089e10dc3a0860f10fa108444b460f890a227434182d305a236a427a872508661b1c36d864b081a03d481188b71eae1eda2f3c2d305a210cc36d812a8bbb0a4c77e45bb84aa34da1efc1fd07bd16ce6d488848b0f1194452456b90c20eac44744b78d060b3416982d108ba1c9439383750ab620dc09884b68a3711742ad8eac89eb) (q (ReplayFast.packedGroup 6 0xdec002806901060332211d01104d609544ae441d84aa105e0f887b88793037c12782be8123024400f408b8792022a1fdc0890abe06e21eec5810ade008a1ebc5150ab217420a0c141122e07c449843cf90d237221d7c44d0be60f3a1bec00506f50b3605782971779003e0078a2083b3120c15283df08ba0a4c3b18eb5058615842ab8705129a3adc75e84ef0bca0df2007c00f03b20b3483d83af054a25440fb90110e0a03442c98d0d14463b6c78e43af852625440fb8fd50e0e1b0c1d78ee112090ebe3ca8a1d052625440fb8fd50e0e1dfc32286f505721a241d783d7143e17d44db43d7822e3e0c100828b010206643a943af8aba285422c90808753150427785e5074f15841bec59b0ec20df20e3c255049e26fa068c94d01a1003e83d82cd03b20e9c00781c70ee10ade304876f056d071e1498183054a0ea41618705129a41742c980d19d7a288a020c68b1b2d003e15d81330572121c344819f022e02547cf828b01a2301410480410446003a020c4650b06071c26f804109c203c47df83e4801f154400743a7859a41ec0ec83a71a12288a1d4c1fd1a1228da1d3c795074e0a9414982c30e0e1dfc50e86f714110e9e0fe8a1c83b341ec0ec82cc802f005c24d437d802e1ce21bdc0170e790d9600b874c856f005c39d4005802e00120ecc2bb0cca0dec057898912021c146868905014e0d9415b8e6d056e1a24480870503e2045c50f80a703b209545e081991bad0dee4c489010e0a3434322829706c90dde14980a71f610b362fc82cc86eb42b470943718afa3ffa1b2cf1d14450b6e2ad837a85a707d45de42d187720072166c13320f604c44ea4297814e2622063cf1d1ce6031a13ecd351e3909960608b6083af0d542848f88828307dc4b8412184023a5a01ec16d0079047e0f2827f0c8503960aa82010bdd033e10082591f81024e0cf885a8117039480d401786ea11f41b2845505a60b4400b811f0d060a7c21987010da21e1468e83d70126075c4174017802e1a0c08f401781160d9416882d306ea115423e87010f0a005c06785f71a3a227200bc36506ea11f422a82d105a610cc36880170116036423a8d07082e109c1d788dc819f0d9404580cf05220a5c14f88410282206a067c0cf06ca0b44169837508aa11f438087850aa63c6408fc08b1139033e1b2837508aa11f416882d308661b440908081215210ec3a2848f07421c043c2808b1b2a033c78c889c819f0d941ba845508fa0b4416984330da2048421d8745091e022c1b888750126209c0a08ef30ffd024e1b282d105a60dd422a847d08761d1421986bb0db60dda00bc08b06ea11f400b836508aa0b4c16888e50d060a7c23a84330e0210ec06c86d10f0a1d140908d1d0d2a123c0408fd10bee0f5c2a983a110f23a9c45b408b8126033c1e2846d011612248458ef90d36184408f86a90e3609f208fc0f306261022045c0cf08da024c1ba847d002e0994470842310ba047c06c8eef10f2358400b83750aa6022c16d88d6823f0d9400b809f103e0a5c236837508aa0b3416982d1023e1b1c3928ad314ea0f8c34d4265802e033c1e8868f096904de26e82f4819f0d9408e80cf026e075e00b837507f6113a049c375082e221200bc375084e225c156837506ca115416982d10d0a11ec212841d1de21d1424787010f0a1e3435281d7002e213c4298edd0b7a3c6442c401783ae005c16982d106ea0d94778878d08f61a9422a8685083a0df43688e8b0e8a105c24787010f0a09942de8f19074e024c76e88c2874f0d941ba845506fa1b44745841d002e10941ee887d0c3a201a132c8bb102621b4455861d2025075e00b82d305a20dd41b28ef10f1a11ec35285930d4618c422a8685084a1d1424783a10e021e142dc82650bee34747ca81d6802f0b4c168837506ca3bc43a2801684cb0dd41b28455084a0df43688e8b074e19ec33c82650a6e1fea1d3c37508f60d9422a82d305a23bc43a2848f06fa1b4425c83a7082e109c7458425106620f43fc88230c3a404c1d4882689730dd41b282d305a23bc41be86d10e0e0a4415382c10222341a045c36506ea115416682d10aa615ec04544b78a5a178a04cc46d01321a7a1bec36506ea115416982d10d0a11ec219408b8fa2022c2ba837d0d9912d645b8edd11c9122e323863f0045095e12b82b088eb0d9416982d10ef509f6344827d08a7064c22684518a8e3582151c2a3209d0d961ba879f06ca107443e43a3a17e0e8c38243a7883a20ba049c41d082e229a047c08f0126007a1b2c45306ca3b7c44e42db859a0b4422883a705b63d7a22bd0cf072d114e2138896889f107421388b087f7107420b88b703a6229a1b2c365019e04e421388a3112e105c0e9888486ef11f42298293054a123c16180bd02590d9620b8885084a1074213847b08a61a0c16982d106ee0d94247437790fa0f141d08377112e212c1d4886107ba0bac406860d0c323b9427a43dd90c221f4809884a875f230c0e98840874705c43c94377875e223a1bac0cf11110b3e23a83dd0f5e010c62182fd09b242820ebc853108a3f1c42c40cf896a075c41583750262228c04b889d019e22140a9863109021a0c16982cf05a203ec1fd87330d6611843cf4375819e075c22783751046106441943758c1e0dd4067844f07460ddc22b884e8747033c227856510ad) (ReplayFast.packedGroup 6 0x10544ca4083963a020a2d7c1910b5e0592296c52d1f4912de1da84b68cab289450b86fb144d193e18a867e89c7075c33c415d82ba138a320ca17217a253a1e3c641078d16b615285ac89eb195432780b309e918361528461217913d61cc8d9505e613d22abc6650aae1832332c32d06720cec59e4651969a0c9c5a1464d80860be2321cf9b216518ae03181008c4f140c0114621855a34344a68f1d2046028432645df878a177a301c0fb0c5d14a60958d0d0e0a42fa0eec28b03ba092a285c24f1a620af20f9c25503e507e60fc850a88db0f14236450b8c060342075cd631d46182c0758525071209a476b850b0a51187623183e88c370a7c349461187724102307d0911c7918366638335169916062c0875084e3067c15a82708c1314146bb81e48c0332b45bc836f1969126e08b849a899703d430b4215899608522bdd0a3204a04021f7c3ef11e6037c47f43ef81b603744d942c99dba003a090c25b02410af6127828d0579091612c8ff0846f07ec49a42258402096464a4219834a1692102c15502e903f62bd80f081cf192c15a811704b60b241008205048a0fbc701802301fa08dc80680e7003e08940d282188be70a3c35a446d88da3be484541d383a604e22d2c2b51b79149e2d285268bcf394473b403d800200f2122c25b0489116e4fe845b1359020e0418b368a9f153c1b345278a4e1782043c087011223a22a7c54f05150fee0fd83fa85b7117416d45598ab2179a2c1c5cb0b0517be1a28c4c8bd7067c73b42c9856a0b221bec4c1115d0b86152886283df0ccc0f740498666012216fc2e105be0df22f3c5e712e607ec48845e783ea07b449945c98b32275a2d4d0a712ed167e102861b004515660fe81f103ee246214bc033052d129e0c384e2807b067c01e42fd80720bf2006c59f001910962e48cee8107020c60d41cd839a1efa183c6510cb215620e8cc9719e230945c68ceb18ea317c73284e703a23562159c0a71319099627c8306801b0acc0064209a0b6129c06180bd163105e621285a904ca2ef201ec179110e08240bd803c8ab308bc2ac45df8d121c3a2e8c4cf2069122624486008b6f0f142e785b700e1173e01c803507cd16de02b805b1d31113e21b8435089e39f420540d78122048c07e80d68b67029c4c745ab814e26422d4c42517ad10261aa835d007242ca0cace5d0811017e02f80550329165e648858319ce170c67645838b7e1724674457b8232360a294c2690a5115c658e87168adf17843a185b68acb3f4c2b28b19017e2d822b2cfd3017202d458645618bd640ca1f7c17901fe0fba2acc1a3004503864b5899501c223c22abc33f06662cea2a8c35500720d722a5c4371edd14561e2840900c637b2287c1f11321138627f840e89bf07c447744b18bfa3ad2228c1f10961064e22881928973029c4b744b58c5a19e2253cc97177a02ec599449b8d12067c2e7448f854a410a23ec0a7130d11ee2a5906288eb07f40f8899688e303fc07e801e88ab045c14581a3033e16da227c4371bb510ee1408f6a8867160c2b88022884f19643288d5c884b109405e80b5171910967c38c968433000410c442396a2043c5fe43d99836042c59b437b87961032166cc2502162d4215fc20f0899055e0cf8156852f00d43d7408d81e2007c04687ae8123023404842878b0218aa138c2070f89071e02d8c0a82eb067c0e0414180c2007a009c013000e03c208fc5f90009020e0818bf2808b051c2ef4005801e00147e3804480d32e2c5be83d916c90116099800f0272001474a8ed311d6154c2b389d500d2020c02240d184a20afa022c5f7023e01140fb8950808b071c0228287054a288c4a88f4d0e0a34344a680d10b263c748118f5b01420a5c07a86311fb1047e3108a150842287a041c00f095a04e2034c9d5001e04e400288eb1d2a0e2409e852500d205042d281751dae047c339850e80d3003c76f838911d617dc76985531d2a01161528951136e093c7a68a09142a1c1c04480df1d75001650e89d5000a003c0fe806901060a9479e8045120a0a444a88a2305861c0c382842d1a1a2534068812d02563adc04cc59304e1020e03489d503fa04e40078487120a0b341bd8ec50b56020c2c985a9094602643b5870a86f727540348005001e3cf448284a30e0e1b0c4a88f4b142906a61d982eb06ad020e1d0858e808b011405880af052e2eda034c9d5001e04e40fe8083000a01a451182a50352287c21182550e0a34344a680d10b26011481b90231eb609c605080f50c4d06a679e800e80d30e2451181a9094e3cf423882a508ce01a41d9849508ee25444db828f1fd234541279019131202840a1817b10c6164c83740699dbe27c420f8a14800b2874504808300d227545118a1f054a07f444080048107003c4ea81fd02721a741664069943a003c09c89d500d20dec5048389010609c4153890f13823f1406d824f0d961bfc10b85f71d450dee322813881071cb4482406994122754007813900d21a7476985531dbe23ac30586130bee045c1c4868707560a940fe8a23142a26dc24180df051a093c16387671a2a218c3828707056a164c05080f5129a1bf47ad82170c6207fc6a3817b034d01a614b80af13aa07f45de400589060eac12a8f47206e1c1438580a5014634344a686c10d6e408c3528f5b07ae03dc2cb85950c66))))) (q (q (q (ReplayFast.packedGroup 6 0x1b540da84831f660c1c0b8878a836b066c36a902301ea1e3424182ad13ee42e43518ebd0c62164c30b80051f66101c4be419b86d21b0c2ba88fb13ee1dfc34b84531a1a1c1423781ab09560b6482880890da6094c1dd87af204a0b6414a86f503560ab4342825d1d960c1c0e18c93014e066c83b81b5041a2e6a1ddc9f70d8615d447d836908a6343438284ab05b2414436982530112048c1dd900b04ba2dda255c6c30aea23ec09889f708a6343438285f3138d11be1568543026220044e6445388a61dfc34b89f888a71b0c2ba88fb09961a1c81180f508de045c3d6811f090a0f1430b865908a50f3e2af83ab09550e9e7bc8da9001d0dc61488f3b0d861c1c153872d1002114422f888b02db0f3c4dc896712463a5401e40f7854e0aec0b6828d049e0b043828d0d01d63d0c07b416d8712269209fc93f200e251203cc2bb13f6001403c86db00521a141568f430daa0a4c09f8d0d0e0a401436c878f1d3a1dfc08b86e3105a0e9c4fb816d0457248c067891282db1a3c15d822b02da26e4692870c845700f44bc416d876e0dc203cc2ad1e861b643c78e9d1a1a1c1407d862f03ce164c4fb80791fd205b4491905d12cd05b60b68389130501e601481170ace08ac4d68a051a4a3ed423c815513061b2c03c8123038108ae0758f3d0455159e4a1894501d6251a292c13111f5048609086d4874f1204152845d0d4a3d6c416908109de150431c83a6886f10dc864413d890a1e8a075c1350ae6159c0a180eb027a14940cb40eb8b2a03ac09941359ac2119c09a4595a0da04e21b9c6431f110b7e34d88e68457282c4fa80a5814a0a941ef89f882db045c2dc80e704b6084c1d1816c814b41ec052864520f6029411583890b720aec4d7848d01ef03dc002422b9fd20a9439688fb022e029434381fd0b720b7c12782d90712259c1158d090dfd0b7e15282bb04d61c146868f43000a04e407bc3bd0ea902962dc907b13ee1ce415d82a50e5a23ec0fe825504d61c146868f43000a25341d583bd13f6211c3a084831e3a408c75b8ebd06e627bc05280a301ee18d4319859505bd1ce615283df0e720ae439dc2e513f11ce64fb825512f61cce15d84171b521204002422b89060eac0fe82a5051e157c28383a31a2a1d9c38380a10b261bd4115819907f50a8e151897a8c1b27e44fa860d12791c5e23f87168dc3045c10090871f0505b6322816d12911b6e15d8005054a0a4c8588d0d0e0a34b216fc2df199112662e68cfa83670be424c82f682fb053c0d986e10eba05f2030c0611749181650c89bb0c0a28aa03ec07d0515076e14081da8c13182472541a78db6069a397cfeb0f591c9e64c85bd1935179e15a85e68d3706ac043808511f1185634d86148e4b13cc71946b996c6041c5b4469b850a010c860461f9822041c5f6428783fa1ae210ac69b1ac20854143457f8c3e08ec74c41c3838607b4183442f8afe10ba23cc25908f11c6e60b810b16691946328833b06720c845a246518ca20cfc1948cd4837f1c740df447389ba2f8a0bdc17b08e625da38bc2550c6e0a9c7e1470f878a0f34078470d930207c44e547039942425464e470184ce19fa2fac93d13f217d44d246ff819e249237dc3b31011180e1528d1282db254c0b680cf18120e244af8603123905b64a982bb000a07f4802816d0e091bde08580cc8b8b027c4dc458389a613642f143ed8b06165c2e285cd19ed0d461a8803905f50b6616c83ec8ccf0b64333442b85b210aa369c2d913910ec616c83b08a870b6450144cb85b227ca1e7c2d913510c1e16c897e83870b644a0419784c219fa0acc2ad090618f43c686d51eb604ac31884ca828f099c0cb405f80aa3e5a01ec03d00be1bdc82e405f807a0ad4787819f20ba017c020814680bf15dc834403d8bd601cc1e7811700be1bec3a8803c80bf0f3c0ac805f04c217ac6e4805d00aa048c0414159856a067c08b804120ba17ac1118dc902b21d442678f5c80bf17ac7168171056a09142fc805f001e070c24685eb014234244f389e513a2413436981288387150c68489c50452270a02fc3cf033e045c0ab85eb00e64174238824901ae01546a58e410386017c0c4808280bf018402f8307081d0f3e1e785ea8df715dc787803c8def067c8338d408ca7194c6cf46db8d161a3401146cd82163042180c46706011ad61868e8d09fe19fa11bc6b5046e27820d0c1a101220702365c1f11f951ad60fe81f712c11ace044855f036d0e8e15383a28b931664513417b8b9225ba0b6cd0d0f5900f60cf82b50082051c0cf82b50082354c0bd803d02da070a301c5990c050f761ee8f668caf03d41c3448981f600120eec2b90d12195c0ee84888bdb2f541f98bca8b53015c080459b85e23e222a1c99f200e2682239c5c913b910e648f85a8832710fc0c942a9875611ca075ce9501d509c615282a882330464138430784660c1a0c9c439032512c622c84b0842b1a2c2f6402d805a08521b0c5430b360d843b242a9855a0aa44bb46a9925a156c49b452d98460fd466b4219893a14b208dc11b04311a7e61283f719e91a4e60883f7194d149e0128150896f30941fa8cd884f710dc75240b383ca078427d827a808b0ed429380b3096e0112136cc25212632d2101c26d04051a0e12c903080ff069403f46558caa241a1b5c36b10a9098e13190008ccb) (q (ReplayFast.packedGroup 6 0x310221dc21f002510ce2428d92885700e417c849d1c9510a621b87788133048c04c437d89ce0df220fc7750035107600382fa85a31a0433f84070bc109fe13f900305a2151420387a088330a7c14e88e888270ecc6d544078bd2189a1c8c46307210fb6642831b19110f061938c82862f0c5c28c43bb862e1472173c31705cd0ed618b842a860b0c5c1824303862e0c0a1d8c317092d0cd618b83b080f30cd403c4337866e01e2199c33300f10e961d28078875b10a403c43a3875a01e2198c33100f10cbe197807886770cec03c4389883201e2194c32900f10c9e1938078864b0c9403c4323864601e2190c32100f10c7e18f807886370c6c03c4319863201e219fc33f00f10cf619e807886730ce403c437b8a2601e21b8c51700f105566be815484330ed410c4361890a15fa1afc1fb0d65064e22581928097012c392435189a60d421acc38918110cb6146850a863b118430d4307890618820ecc82d03b10b8672a90bb03350b7e269864c85b3001404b800e83a719140e942a9865a01e2151c3111cba05de0bb871a832b37b41e281948523107c03c42819ac2003a097c12f1d7908ae31f837a842f137c47b41ff8a9e11320f9c1f30c9e076c34041f380ae374c130904683b70d6c09083b3188501ae035807880cb0fb42cb87270b2e17042e38c9e802b14340328014836b26342cc8a2c82ef044c0bb41b1996604445fd419b8aae0d7c03c4177821a2c7a0b6cdb108e60be20afc0011b12398c1c08d9282ab389c71481e082830ad40f181e5034a34ec0ed40dd81b60374493413f8ee604fc5b681af170904fe0d681b118ad04861ae865100f103de2c182fa81cb018c5d240e386b2147c03c40df863a01e2068c07b0281029627a8f5080f317e403c4099a0aa418203cc9c700f227ec7f2864513ee0954399809912f5028e6d4800481333f940528795013206ac051868f01a2183447d40d181460aec0688005014a3f94322822913ed03460518fe5014a1e5404c81ab1a7e0a9476a89f7096227bc1528099014602947f28ed513ee2004383877f0dea1a3c3ca81ab1a7e0ae4344828f13ea157437085f48147029415c873b1fc9026649e8fe5014a1e5405188fb13ea3f9415c82e513f207f4152829307be0b0c38287071a1a1bf44f4849b022e3f9415c8487033e0aec7cf809501323e4c21d90b10866194c002409981b207fc7f2809904aa03442ff89a481a3085c4d240a39fca029415c82e50f2a0aec051800521621b54686870509461e2450240a39fca0ae417280a300522042051cfe51daa27dc3ca80a30e0e1b0c3bf80d1109a347422d40d19fca1e5406880a38946028c4dc40d19fca1c1c31e89f8814b01e44fd40a39fca123c04cc64513ed01e604c80791eb61e4435d81e7127902667f28631014a02641538483105a03447b886e30e0a1c1c4bd8d0d129a04fc78e90230d4a121405080a301ea164c2778d4706c2185c6bb89ef08260f0442a40d180f224f2052c0a513f101e605289f901ee0a4c7f280e511f6038c08b802901be06ac04c84830fca01e42428f4f01a103de07288fb01c60a4c06f80991356060c24187e512cd038e07288fb01ee0554100825908f2057c74d80e301d217dc0908fdb0efa06840bb87a88243116422e89ea81ef037c0d58099105a05b2072c0f701be3f94072812113ee14e40958371134504ae2be86be8243039427e82a71fca0aec3828707129a1dfc74e8d1d000a18f44d340f781be02644dc80e584b2039206fc0a513f221941468fe513de035e15382c70e0a253412782bb090612347ad81b505c101e614982bb000a1c5c4fb82a70d423f947a1812100f223ea052c0a5052223ec7f28117051a0a3c3438099090604ac07b89f7083a034474a822a81a3250c4dc8d251301029604c89f51fca3a5405284670d0e03446b08553054e24f44f484830fca079c04481f70d9225ec38388fb04020ad437a81171f3903467f28e95014a03dc4fb819b11d63b4c2fb8553134a24f44f480d7011207dc4f780df01a1066e16f89a511f60a9c128857913d102967e380a482570b2c052c9f5013302940958f3d127a0a9c4008705129a34342418fe9013104ae4fc81fd200a1c144a68d0d054e120c41680999eee04ac7ad8ebd013225ea052c1f3014a27b40fe90050e0a343415386db0906066c416812b0c96195c4bc41f39fca03dc0cdc9f7033607cc05289788337342424182a7056a033c0b882a303361c14686894d1b4e04ac7ad82811fb90a8e12682510746248a06bcfe501ee035a14ac29519fa198c68242958cd2198467f425381d612d2106c67b0ac219fa0cdcefd20a20a3c491413f8f5a27c206bc25301ae41ec0cd8483027e12141e28f610d8e0832129c0d720f6066c4fc813f02b21492106c09f026223ec22f8e8b1246181c74a8967055226e209fc9f7200e003c09f8e950c0e27fc7f4897c81af27dc83d819b03861df4382820d01ae41444958fe913963a5483a89cc81af120c0538e910c6218dc00284850a2a10744cd892b0266035c7c1420d93ee41ec0cd81c30e0a08344b682a31226123c47d896701d211e2106c19b00520834129899b12563c54692425386d20294067816c841b41ec0cd89f703861c148288d091255070e24182ad1a1a253481186a3217206d607a86310c2e00120cdc19b0f1a) (ReplayFast.packedGroup 6 0x55c2f58183012a353c1118d4103823ce46bc800109f603f400f860f00fd06a60d4907a81a341ec24280d0863b306c1fa8cb085fb17046514017802e14fa16cc31d0da90b460038522826301640b5401d8772007203dc13120f501ce03d80731ad10ac626c82fc851301ac7a241b5836a289213dc2b317b90946247833f00f2332a11bc0171aa1085e10b8ae5067e28ea10bc33b067228f2108c2a50a5107fe61083f719c907d60fa806b169507d66588111021a2fe471f8c2083771d0c1684141873609ec1cc81bb06c60a243bc4085810e252c04288fc82731e542d381410271072e6d481ca839f0e2408f41cd82de129a0e5d07b05b20ee41c4416b9c2605aa03ec07d03fd04fe09f895a82d30e040218dd91565059e0178759029b1c5436f8f2b05cd03b603582d4802f03b400b84d30a6a41ec0a681851aee01ba0a6c01702d203b429785350a66135462f84d309a2127425d8cc918ea431c01881510dba16d40a681670b62072c7388cd91c960c7a0b3cec719e202bc0258bd6829b16d424e8d2719e2012c5eb8ddd1bc6336200bc4d30a6a005c0a681671aee06ba0b3cb2f00f231c20a6c535002e134c24e81851c9631c418d8c72802f127429a80171bba05342698161991e0c6c64340178a6614d42978161029a349c26784d109aa134c25d8c4502ce07945de8ca1190e32940e68ca30062005c4c641618a6a05846d490ba82c314d40b084d3035f125c1948079198905860d7852f0a6a0efc0b0836d039e16c43e341cf8a6a05a409981cf00ae40c20efcc7b063631f20e7ce171c26430a0d7c52f0a6a0efc0b3836d099e0ef4232816909aa134c39b86af0b62077c0c78ff7039d05860b4852f06fe0ac42d8414d82ce14bc29a816909aa134c26784d10a6605340d790010a5e14d426784d102d213540c784d30a6608440fa866d02c216c2108c3bf077a119410841af82ce063c69381af077e0ef423281f5042301540e741f58cda079422941af9d0e183c33681e5035d073e6e48d5f073906be0fa899703da25820a6c533029a0acc0b0c169099e14bc2998751056208da0a6c167039e05340d780a1093a14d40b484d5031e392c29783bd077e134c26784d117c605846a585b10ea20ae40f082b11f4608440fe8937124217fc6338cd3098e338a108c963126626e4128902c82c3073c050816709aa134c26781e5042224644cc85d102c23a1c04a89b91a72085a108c5bf19c233443a48c64835f02840b484d50a5e14d41df84cf09a214cc0d781fb03ee107c0f28d4b17c60ae410881e11f4626e415887bd13c50536050849d0a6a059c0b484d5031e392c29783bd06d2134c26784d1097605340fd841f03ca352c15c81e11f46318c4dc441f83f61292108c1fb035608dc1588996829b073c0a68ccd063633720a6c14d198632ac6278e7104223e120a6c31b07a6315c6578211029905a6267818d089614340b480b916b10e1627b841e82d3144c28a850b0896063426a84d109762cac5ad80310e9e0f4c3728719070a05a2289c5150a6a01e2286c5150a6a01e428a850b0a263894225818d09aa133c26884bb161e2c542868b168a2b142c22585131c4a134c0c68b4101722f22289c513031a134c5a08cc50a6a0ca2289c53500f2112c0c684d5099e134425d8513164e2d245a3850d80621d3c372871907a614340b445138a6a0c6a1c2c52f0a6a0e12286c3690a5e142c29a83bc84cb014c132450b831a134c29a831e80df01bc59d8329197d112e0c68535089513d61fe8e8c81db13d4297853501da0e9450540ed81da134c64380ed0a6a13d429784cf09a60e841cc84d5017a030c667850b12a606bc5928c5b1751142e27a852f0a66133c26983a120f614d451283990102134404a8d3d120e289c14f8f3f0da21e1c7428a17050a13f61c4800e81db14cc26784d3074214bc27a8535144a0e6426a84d1093a12ec198831901da02f4286850b09fa392c66f450d98ba392c6ee8b0e8a1702041b48031035e1d3c4a986e5012a34f438c8907144e05a47dd8e8081db14d418c8331099e134c1d0852f09ea0e6426a84d1093a142c0768c448a170cc47258b3281db3234598818d030a00cc6da8c7d042203b44dc44fd86622d6227ac535074513ce3268dd909df1274008c367002235fa26fcf611421132e4ec842113a50a3614685ac893f1274298859a864b127c18c83251681127e5a5833119890fb62ae855b129501f603e844c86cf127c179836681bb0374474431f863e332419d8b40863f0aa403c8b5080ff11cc19483ec80df2d4418f8cd8803f0ecc175808b06aa066c02d806f011e007c6d5807b00fd12662e5849881fb067c15a8d2501f90fb65a5833f19b50dc61b88cea87830fb419983c088d730441fa8c8e88af11ac22b43b9877241ea25ac4c100560b9a0a0c25d02e20502255c2b5033e3fda251c52d07ee0fcc60f449b9c4a175c0f2449796820c6c5a5448f96aa0ccc5a0447988f202e423c8329017e2d7a23cc479016a2c4c18d8b1088f32c2418d8b0a88eb11d45e18333179911d618d8327178911ce5aa8327169511be2378b8306362dfa237c32706662dea0fac1fb03ea246a22dc5f10cb5114e23a897503ea2782068c463078a3a64068844c8897112c72e86cd1665112e64783291665005e09d84f30096150437586f1002e))) (q (ReplayFast.packedGroup 6 0x20b44a78213130d0dae3bf847f136226f44da845d21020f0c1b5439d8f5a343438286e685b30e840ac82d9073a28a41ed890707c228748038a251dbe105450b43e182b20e8424243db85b20e840ac816d07b600b450e43db85b2282c22f83a102b20e745148415055a285c70285c485b30eac0ac83a10bf213241ce82d91fd226141c28a0d06b212144d8848d14110e1624182a503fa09547a387cf0e0a0284686894d20463adc31d86a485b30eac508415985b20eac1ed82d90742289c483829f1e761b1c6868159001e10543d68a171452085420f415985b2289c1ed8907053e3cec3638d0d07420f84514815920460e1407a864b02790f860e98a250226108450b43db874206241ed83e1074201ec26482a5144e06248588d0d083e1c1451482c7105a26e4067898a87c30eac16c438585b20eac32a42d9870a132416c8a0d07420f84089841d8842281a1f0c2d9141a106c00742d9941e0e8403d843711fa0f8450382150226107c0078a1105b21eb21f0ca0f053e3fe436383e1082a003a1f0c22303a6137a1c2ca0b141e0e840fe8293070a06241528fd50e0a34347a183db805a003a1c2ca0b141e0a4c0fe88fd070a0a947ea87070d863cfc05b8603001e074c21284cf0962281a1c2c3ab03fa0a9447e8a0f1422118424187630eda16f4352430f8b6616ac36784b885eb061430781e485bf30941978c28855f0e94508420f93ae276c2ae892e82d313ec703413789163082081c2b3036a2f6a016c223038900260048b590652337a00dc1a102d20b7a004c00900f22d62004c009005a0abc09b8ccf041e35dc63b815715f60cec6738381070a340c00d8e7505020fdc613401b89ee2bec111844d07fe309c00d86ed0e7e040c1f08bff1cae33e2107cccf001200b41578afb217636140038ab308660e040894023844608ac1b185330045002601682af15f6333c1138223061e06cc00480071afe083c24e82f507b6121a157caf11592134c1574137805a2cfc5a984d309fe04dc79982f8826f055c2698a3f15f642ec6c28223000e0bec2198381038900b657d806b167e28fc19c8b4f005a2d5c72b8b1b026e055c1c083851a061074111844d07fe041c590413789ba04dc17c8009000e089c10784aa805b0ce45a78a3f15f600b4681840188020e142848e8d061e35fc00381b2870b055c1c084f4805b0ce45a78a3f15f617940168157070235dc596841d07e2088c22683ff070a2c8220ec2811cea0fdc590402d8cd228fc57d8d891652146c1e8802d1636089c111830e870b197c1c2430f89e63692186c30f061a127420e421ba0621314818821b048d142e285833b06523362285cb4b06422d421c2c5e5070913be813905889c3002c02f44d989f6005a245cc1d06323092168c58305f10afe6c081c4842f085c1688d84842f0bdc1138029078a088c10a8217089a13bc17c864d000e0afa17bcd9d05ea05bc17b849d1e660482192c223042a16da037c32500dd0e465f9810718350aa6154833907210aa6245832105523302245c48b198d13561998cda89a30c9c665448b863633521c8c327066632fa0aec6470916167c0ae42bf842a0e4410b8009057d133e5068a2b144a40bc48444c9939e0eac4eb44bb89ae359a1b7cc8706de2dd2256c017046e1382255c22307b50556190815480e701cc83d4141828241ea052c0a520f5129e866907a885310a483d401f803e41ea13fc27f20f512663bc907a8827104c83d4391872241ea24bcb9d20f510ce219907a802b005483d41c3838641ea06bc0d720f512563eb907a83e707cc83d44939aca41ea248c61d20f5123e2c3907a825704ac83d4437886e41ea0d9c1b320f50d861b0907a890f185483d413d827a41ea242c75520f511ee37d907a85cb0b9483d4469901241ea0acc15920f5119e308907a88cb1f7c83d4463895a41ea225c69d20f5109631e907a883f158c83d43dd8c2e41ea1ecc7c320f50efe3ce907a876f191483d415382a641ea1d9c66b20f50a16142907a873b163c83d43999bf241ea1bfcea320f50db6264907a86b7430c83d43139d2a41ea054c0a920f50c066e7907a852f378483d4097812e41ea120c37f20f5088e242907a842b118c83d41e9890e41ea0f1c3b720f5076e1d9907a838b125483d41c1892641ea0d0c49120f50626234907a82db119c83d415788ca41ea0aac2a9195105163818499084a33aa08cce291c4e0792089c74120f503462c484cf09ae19f2000c1710001024e29c82410c7e1d440a240919c1e020a046c3d90226315202fc05f1fde2c8a02fc10f02162f8202ec05f1b91010602d8ba4807b0e240024001a0f6067c15a8001012600f476f8301059e010414b909103d213ec28280de808341ec01e80010602024c76f82cf02320ad40cf808d03c635f425584fb01bd00f683d800102320ad408b819f0f8a0104234905d02ae17ac2c0803d042a41ec08c81570bd64174049847b0d3a3a543438117033e0ad402080d102aa30d4123816d0122045c02e416d831213ec1ee405da0f60154343805d09223a8c1ed80de812341ec74a809103421ebc0c4818700ba0ef40ed8ea280bb41ec071835d02d900f683d805d1cde0714046831306c100060008f9f0079037e1ad80de830700c472440fda0f611a408b83830c49000683d8117033e0ad4020803d20ba) (q (ReplayFast.packedGroup 6 0xf601e8de281e7076c07940f7856618dc2d540f382ae00b2039c0731a2d01be1ab806e815b01ec0778f2104ae02b2076c4c30a4d03ae387849881c3093c14640dd842a363c0a240d789ae101a062cc9705fa3272052c23709b2119200bc4ff002d027e210890280d700440f5818900f600b4002841b002201ac00e809f023a029406290bb1c321782062c06b013e047405280c50a72004409080d7042a03b4179813304d206ea052c01d0022088c08981d3092a0bdc11780a501ba03840a98e4b1cfa1274380825281c300446c283111cba13ba052c01d0022029204fc06b01d6004404f8189038a0384035801d071103b60088437003a173c16840db87e20074062830d0a72035e008801d024200e407b40c5803a004417080a58a720aa204fc133003a03ac03d84fd003a00440898291120501ae03589d9013e01ec484409f818a029406b80ed0daa036c36189bb1e76027c5068a2b1dc23cfc13b895481db031406b86d50d863cec6918a0d1f8e28aa06bc011014a044c50f87ad025228b409c82b2814b286406b80a51459035e03589d9143203147fc86c71a1a3c7476582b2818b0a7c14d8a2b06262552035c0d7145a01ac50c80a59b52105450f406b81ae28b409c898d001a00440898a1f2162120436b86c1056601ac0f880ed018a0e9404080a51419035e15d813301ae28ac189895503ee0b2c7698a0d0332154c044827d05660c1c06b8a2b0626255404481f7054e1af43798705019a06dc7a68067029609340b8818e81af0a4c07989bb10be035c50c40f3905a033c4c64093931e16ec4c34087a00e277201fc08d007e0e241d68087007201c402c81911b12398c0ab8325001e0a0479e809f0b5d021e1a883250592287a01fc03f06660c6c0438107055e0c4460a4087807e0c6c1998cb100b6385c1888bf0807f0e24609810717de00d470b8e3d00b601645df8ca918da13e40ef8dfd007b1bbc390826480670ef4008c5f9002200cc04383b9007a09441dc8d77093500f61dc81ae80230044021803c8023078c1dc8011044e00cc291807e807b004401984e08023078c1dc8011036600fc008835b026500460d081330312045c1dc81e3010e369432683c5002211341dc8028802312742248367002238540d28e9906c208f4145403380660ee404381e31dfe0bd2019c3b903c600cc10b803c806700cc1dc803d010e0ee43078609078211d40498e130395024e1dc83250c1204e40f1817300ae17540f2844f081e168410d868301e6109c2c881cc8067021c1dc860f0c12078c0758539028e05bc111803300e205cc02b85d503ca113c207840b0b42024c099815d20fa1c3c0924033810e0ee43078539028e182410c81310066072e05a846e82df0ee427e4147877214e40f1816f00720be430c80c68263078c1dc83c11e0205bc10b821501970e2414040c784c21a02043c3b900d60e842fc81cb010e16ac0638439019627744c889590d820a3c09840c78396021c2d585f9077201ac1d08313018e032c4ee8991145e1b0414981318e161142063c1cb010e17e428789dc810f072c2fc827103c60ee403581eb015e16e41d0848303b20c4c04380c7051202040e7822b1aee04c44b781d51a1504c678e86d90f1e343438286d50efe120c0f887d9130a263c1ce810d0bb9021e18985b9014e12e42d987d9130a117404387050e0e25343bf8ebd1eb63f6c1d49080810f12e4149818905820b1c04389690a723ed4098814683b3120c0e585f904e2078c1dc806b074207b416a82890fb212e448a898503b202242d980cd01d61b04043870b1e9907b60f6892f03e224520f6c1f703da25ba0e7c3b9039d08ae0c481e307720d6c73d847908ea05ac19285d91f9e004a10cc53908e9085e192816e82a7066c10b812081c3088c00740dd895215ac1154097a17606ba043c2b304aa12e2006c3b903d207140068d8080d319a4601400d84c607a41ec807b04be03bc09c80af08ce00740a98097097609042e985a307720efc0e283ef043200342c1857706aa027406e8087062a1ae40f680e11f1e11f405e806884bf07a41ec807b01de04e40578467003a054c04b84bb0482174c60186051f1e16cc2fe847c801b0ee40168d81001a090210ccf9b1b1e3e2200ec21904be007480184d704fd086610c83b90226127c29b83b904c206ea10cc53704c2411c33f864920060ee4174821903750ba629b83b91b0200b41b942bd84463e82125c0151ada018c12542af820e306214cc29909aa331214cc31b09a108be1578199833207ae2fc81328373108450d41998332062411183a10389066603d811f08fe0e840c4811705b206644e783a5037203ac29b81c5086e276c220845d0f5a0ab436a86d90efe1e3c0f58f49093e267414c82bd0d4e164c2ed855305d217dc3408679045e08cc2a48142857b0e9429b8631032d07ae20a89d28373401c4ec4199823e11fc08b82d90b720a9c1b580fb21621b5468686d90dea1dfc382878f1d722834449839d14561a1c1898ed312aa154c04481f7051e07ac0dc82bd131a06642d289ba86d70b6408f83a10f5a34343828437054e045c1b58f4907860b1c4d843c38f5a1b643c78d0d0e0a1b543bf80fb01d60a9c23f85b9058e200c4de839d88ba20b48408fdb0c5e0ea475b436b8f5a1b54075839d06d6105450d8a071ee2) (ReplayFast.packedGroup 6 0xac63580c116e100ae011804f00760dbc5ba802b004636bc3748712807703041cf8f2d16c201845c940318022008c6438c7118a6173402784ed09860eec3ab85b51bde38ac66880611791000e0c381810046041c006800317d231ac61c81230b9a00c401d80bd176100ee0308dcd18f20da41be4003830e00441a4800d0046013c01d8c4500063cb40308c64807713b4011804f002200c4024802d0c3e3294091821f01de391c1e881ab030500b605c81ee801b008c008834906960d1408980f3005a062401e800d0cba05b409e810d020e1084334803f00762ff403482d90976119a01dc0ef00760964300403f91fe3ebc509403d99d6014c01d8046801b00441a4802d031203cc08983090696008c01e8ceb00a60b6401d810d001a00745c78cb7058a061c01f403d80220d24016818902da04f4079811306120fc41a2834b0022008c0868107007a0e445fe8bf70302061c16c846717d22f9c00e84bb09da00c40248c02807b03bc01d803d199232b45c082d9030e099c162800d007f05d42b7403d898200f47f383b109da16e40ac8cb5030231d201ec7590eb61c5439a83b507a600f46798cb50ce63a4a01ec2d91bd600745bc8e93172900d616c869e802f0fdc67f4011807e00dc0088017004600f40c380350c3e0a64356805b1c26014c026810716cd014e0838c00809b013473286df0eb2014c1998cd080a7139c2e183ad05ad01361998c52806b00d40e382988097008c0868390807f005c0c6803d8046043401f40378022005c0118037031606140c6804b1c2e016c01e8e1700aa016c66c8cc918be325c63a8bd7098e06ac0d68131171900f60268cc518e203ec01e404d863207d2025c017006e0634008802304da0c440aa810517f20c645fb4037802e0044154805b00e2385c7098037009609b4722818103a1012e00880170552016c709804b065e2e040608c868097004400b82a900b6384c023cb8f01823272008c0170bde0044011842901f6047a01cc0fb0045004600b8f010382004410b80ca8023005c01c807100b2011c71e85ef1e020da41c6804b009a129c1b682fb00220a440e4805d064e014c09f405d971e2f6405a8c9c80a70c9c1bd8b8718e6317466f814f02fa1b7467085b51e5216c2026c1c1002e3c04065404b8382005c2f78f0106a2129c0654017802e009e285831f00ba009c675833b16a9009e19f833916a1005e00b8251002200a4011805f1cae010c1c48291075a042c0948b5508e629045ad822302be100478284bf16562d7433c840d1bda002434c813b09d217945188a330e1e155410582b6802f005c17f81af00be395c0218ab3094e0e2409440178046012c00b80071b0d005e0088027035e005c04b822300be023433a840d04ce1c3a013c01109a6148c1c58301004e005c256823703fe0a02013c023004e012e0858b4a804f148c5598381005242ec1118195086606f40848a40804729fc53e8027184a004402581db009a30a40298c2109fe361c00b83112176001c59182230046364c03c8ab31839014e0138c250096076c02983291645014e0268c29004e309402581db18220c6c60e8e6100722dac71e80b5174501360138c250096076c1998327067e307461085ef1645012e0138c2500e6012c591834f183a01346148349184213ac04c8be10e221c543ac8dad00962c8c0268c29004e3094039834f183a044460d87110e261c741a48c2109d6106c18280530302303a04cc04b164600d404c8c0d00e6009c612834918420d3c60e804d185202ec3378421183606046078c1100a607ba05dc03109d613046d68d8d0eb2082c38a80eb05ce02e620a811e813301346148073004e30940258b2306923084275834f183a02e46178187183619bc0888be1044205fc6d68c0f01321d643ab805316d61c5438e84b5082a0c1205cc04b164601346148073004e30941a48c2109d60d3c60e8669017238dc5f040b9809a30a43348073004e30940258b2306923084275834f183a05fc0248c0f182200ac202815c8097019c02f804b182101ce0268c2906660c9c19f8c1d184210ac591404d804e3094008804d06a60ef2026cc111646017c025c0b9017e0572013c06b05b2012c01383211841009e026804b004e30741d0805d9b0a42ec0038113156501360258027183a30a419e832316463134610404b86d2009c60e80f305d6012c61483a100ba30b40268b2302de0482026c027183a08746108073174602dc0268b6b0cce3dfc0a94073a02e05cc608405d985201745d18c1101860304591901716d501762e08027183a02ec5918335043a1cc40df8c208097009c60e82eb06a22c8c0618c10804f012c01382dd07420cc409b83111645012e0258b23031e03cc01382dd074201bc358814a8097063c1b4802705ba0e841a5848f073230840f4816900e6062c6168ba3181a13c40268e5b0e3e0c0a013c18f07420b7c16e8027092610fc24740279852009c2e68c10804f0e8416f8c2905ba063c1b480f300962c8c071802701762e8c030837d1859012e1d082df031e03cc61484c105ba123c1aa81d71f1200540208c3109ca01746078c2d0cc62e8c0258ac1062d063e03582d882e703045b5416f817601845d1415d96d609245d141538b8e30aa0a5c0bb1745051e1fe8d6e8273018c6e9413182460dd2094c37f001d)))) (q (q (ReplayFast.packedGroup 6 0x80408d815b08e100562478010801701ac51440078bf201ac0058223000a1cbc00580070032088c00281e90c6218dc00e8015048e03d4315820704860ad40da82b3025d007601380f5003a002c11180050c6e006423b844308822764512821103fa03844aa8d25137500760058223000a18dc00e801903d202c40da82b307e62f3a013c00b0446001431b8631003a001c00c81e91da202c40da82b3004e0fe45e7402783d202c40da82b31741007611186710071003615290b11a1a1c147a683d512c9002e0f480190446001420d8a2c800f04cc00381a10446015401b400783d2001c00c8027034200740058223001a03e400a8f3904b216440188671046208b411c81e5006a00b2018c22300063b9c009805e801b09640058f7f0446001421a812500863744078800d1b461592016c2950205009e01388eb0342007400580190446001421f82cf1efe0bbc3d7821f0876382c6e88ee91ada013a013c8eb000e068400e800b0032088c00281e901f23ce401383110a56312c773811900c610ec01685850ab21a4a016c2d920b1009e1118f8904b23ba2003c1a1003a002c29d800711d60b2c2b982bd081214142f04007803a002c013853b0342088c21a85e1005a04840cd8015174a14142c18efb1efe001c15e812b1ff60592016c1a10a761784111800500820172013c53b0342002c00c8223087a19c411c82590b220a8414a86050bc2100c09080f90562011413d401d803a068476990410342088c11c86710016006412c8591041206340a282951449007600e81db086a10fc1cd83950016088c0028e0f00be003601e8351001900760d090410446001416c803d0599002e01381a1005a14ec2f18027001601b4111843d003a2eac80d813304462eac21a8125044608b4118844308820134018401d804e002c036843f02660074045808f08250076005802d004e14ec0d0800d001600b401381a10032088c002813300da14ec11185e1174a128c1198503003900f600184b6805b04cc21f843d004e068440682d90032002c1118005192e106c22980fb004608c402b804c804f068400582231caa00140c68e4f00b9002e0058048803b07a4111865b095e012c2f1400b8342088c0058671003a08c41168239006a009c11a801900de148c2698223000a07a429d82d9005a17b40f280f719e9009e118822d047200740138035844613fc125402783520684013401d8446007401e82eb1cea00d200ec03d044610f400e84911ba6018c01a403d844610d421e83e70272037a00ec3e3003a00d60d08120803b088c00584dd05f203941a084230bc20b6200cc261003a006411180351caa08741a481d70cfd00d600e80350032193c340808307c606840cd401d806a0064111843f086a10f427f831121760d0c6b6801d068e0f940318677012205dc6d582d8806b00641118035007a016427f83110cee0d0c6b6806300c1016600c80350886110421f8435032e051c18a867300b60232024c223007300e4002403d8446098435a40358032088c01a90bb018d00d600c803d0446001406d81a100b213fc1a18d6d00c6018433a80490446001421f8435072e00d2030c223000a036c0d0843f086a02440bb839705b1016611180050d0219e411c8038807b06841118e5506220874271401983420064111800500ba00641118005007a013e01183f503fd00f600c8023021a06f200cc1330342016403082230a7a002c1aa803d003242ca01ec05900c214f406340198446013c02c80610a7a0d5417685a901a6006400e867104c2088c5d580570cfe37a411e8649028600f4316856d1da500f67cf844308820d6c10181a71efe15342ac8065094a00f45d9404f80b20184111800b00d2013c29e8120809f076c02790b30cf208e4340406980b201840d0835680c3088c0058e4f00c2068403740619566346c063405983420164111800b088610f40308bab0b5214f4130901b092e006406982f10cfe08f40a1835b0346026a030c3c71dbe10f47a4843500c20fa40d0835d09b615c2030c2610a7a07ca02ec121001a12da02cc22300ab393c01340538a7a007a027c34d1b3901360c48671001604046e9823503c20064092819f0135012e22d8e8f01ae1a2c475845509410126707805e808f0a6411f8010807f004472e81ae807b04445cc403b91d63b4c01d8e0d1cae0d6a01dc22302da07147698687077a004407e838f07fe0d6c71f81ae806301d4145402d8162353415a80b2805713340a6401780d6275a006c023021a008c001842900220d540068017000600ac18e804b000a04a41f180ac8057000c0088023030200ac23583f50836173463985211bc900ae12e8004802f336c1fa811e801b000c214801106aa005c006802300562f445d884eb18b21c8c3788de48057000c01580bd08d500ae001842900220d540068551017a01ac50e814501ba03140e281e9076635e428185e6802f000c0118bd919b60fd4035800f05b202dc09a8393171d0036006808102f100360118003085200440068355017a2dd4235806b05b228741c98144801b04340c08bc08007000c006801106920d141a581d71c4e091a001c00d00220d241a2834b00060044011811f03ae005a001c187030200441a28349004600340018cc918ea325c62f804f0059000e0c3818100220d1400680310006) (q (ReplayFast.packedGroup 6 0x3adc22283cd079603d4318840f06120c2c01586f701121072015c1db00ba10bc0478048804b009c01980f303ce1c2c36081f70056022401280c90016112c036402b883a000a012c00303ce1c2c35b86c10e0e1ca437a81f7051e157c044835f07f60de413783cf07ae1fb40668025033a14442ce875f0e2a1b7c01582e703f20542003c1f70356006401c890d000e02740428b74807300640f38705129a343424190231e3a0aac75b8ebd01ea028431488ec804f0e840b68026806704cc01981db022500ce1e2868702da06ac08b804b08da422c017c54700a5007e00185f913b600b414785070e0a3ea4002801f038600a66d48a2e80470bac809901d00f2383c0318296803f06e4001401b803201ec4854019823a07aa00ac3a70069001e0098071000d0026009800300e2002403a83a306e1004e32e80028023013c0328b908013076c003c07500a9000e00980030012007c0fe800705ca112c39b82b31779001e009800700063cf4008801501ea013200ac003003e0024241821112a9004e00380030012007c0fe8013054a28ac1498fd5145a013438284831eb1004e00980090576028a009c009054a000c00f81fd2162343438282c3052628aa003c009054a005400f83df0026000c15d8133000e28aa00ac0031419004e0018a0d00120a94001801f07be28ac00482a5003e1cb40018909002a02a40018001145a000c009801e802b000c5068009054a00540018954802b007c1d5800903fa0a3c85f855f01121c1c38586f50e521b0435b81b707f60de406683cf0fda04ec13a819d09820cdc2738fe70eb200bc38a86df06ca0b8c07685fb0659001e00f80090576001c002800308c61a1c00c801100273fa44c64011800628b2003c4630d0e03ec00382250006004420a8a348023007c00180cf1fd21992003c003003e00242468481138608447f4892900b625aa001c009002a000c003801100260d3c11f4013802200cc1a6826103e615c2008c2bb00220d041a7808d00be010c01c826701d5001e0038008800700240038009003e01ac00a80290006045c0c481fd05760e84009801b00ae008c33f81f30c96040432480d5007e1a1c0c9804a807f19fc11e823b0ce2001431883b7022e06241ad857b00e617ac1878a668047019c07a81fd049a09ac38587090d821b140668115010203641ad401b8052037c18a819680270054004801f000600fc1a4805f011a008c0fe82bb04ce011c0098c370156006a023c489050a19cc1ee403f8046002400f8015005207f46438c9d191e014461e40298a7a000a00dcb330aca043c7078bec800707f41d180330006006c13082a2803706bc03f801080070a64023800304a1001e15d8006802b01ac00f8009002a0aec003807100fa0984014811703fa011c03f803f003615c203fce4f064a0d440b0407d9cba011a03cc11703121a341b1804a80d71dc4004404784c2011c711867e801b01ac0064007800e0afa03ac06b014901ce003807c80e3001c247406f80d605ea036c06b094901a60358d7280c701ac0b14061800e3d8202ec0070291014e035858a809f01ac2c6404b800e1132022c06b016100ee0358a0a804f001c0e2401f8012009c00f8771008a0a9401d83b7006e002c01681e7090620b438280351a1a25340968eb7014218c46fa404580d6282c022806b006e01740fb808906b23b7c4758135137200f42fb8553079101161528037006207dc364401f857604cc03582bb003e1c1468690b1000a074c0058f1d00c6129200fc06b054a0b1c4dc8359076e018c100825b1e121294005806b1a163c7436a8e9b0efe17dc00f882d0b91007e0358999132611647ed40098bf204cc004807b002d00260f5807b00c20024034807b1fd225ba004c06b00c207ac03d800905b2001c1d084690312107c1d189dd13b6013c29e892f008a007c14e89d308b209840b886950f521df2004c1eb00c2014c0048063009607ac03d800500c200ec49789db008a1eb414e83890daa1b643bf878f0d223d6c2fb863111510026031804b00da03d481186d90f1e3d6c318803b00f6039c07f804500121b643c78f5b0c621b543bf89db133a36cc2fb88a8801301ec01d804501ce0022029c1eb00c2018c025803b00f60edc49c89e70aba014c073864b00da01bc07f8009805201ac0038261022e06240b5800901a2151c6c9820c80df01ac03680e70c96076c130853d115207cc00f8ed9036101b6325838680a70edc03d80050712105402989de807701ac003811703121a1c2348edf11d611ec769801500760e0c3c0404b80f6012c034c3b713b9012e031807b0096273c032892f09060ab40fd80890ece09f42c980a104c205c413c8fc0809701ac15a811703123b7c4758ed30c16184c208832b034e081c025864b125e273c0fd808904fa02846fa40658abe1aa2031c001022e084a030c1eb00f62762026c023009a03ec50f405580aa011a02dc11700b501760168f71006d016e692800080b33d048584055802a0c540318e4308c9011e023807e802b001c00a404f80020254102404d81e60042025c00705060eba024c157028100be266816680330ad400c402b805e00aa022c06b041d010610a85de807b01ac50b403780d6254a01ac06b131500c60358906805b01ac513402780d6289200ec06b0c8100660b8824504b2) (ReplayFast.packedGroup 4 0x5c152829304aa16ec77e803d0e0a070c005868900b6000c00b82a5000e16ec01e825505263bf438281c30016343434780148003006c0128001015e011403d84b900de2f6a000c07b0002006c01280cf13b90096001800705760a9412a80270bba34dc1ef80050e0a007c50881c3140d007e00180f30759006e0018da9001b106c08f4007801a00b400d89db004e001401480030036003400c890b005a276c013800504aa0f5438282a5000e255c7f481c300c2024c223805a8037006c006c0070bf2003400f8003023e0094013c00304aa07f402c400d8006003400f811f090200aa006c003003e047c803800d08960064343805b12190036001801f023e24bc80382550896003200fc0030266007c2258027006e24bc1c28958804f1a1c02d401f8006007c24180270057005c036803504aa2082013c0031fd225bc12a83d50e0a070c2108986803f02bc013801f125e1b2c48a40279b52002a00fc0031b5209c44ee85ab04aa0f543828d0d024e000c12a8f3d031e042c14340078bf2007c0018027000e0eb2013c003023e0084012c463010d00860108002800f03cc0098007003223d408b868702da06ac01380250095009e4758ed309ae00ba012c3c50995001e00181f703ce1c143858d0d129a1b040198027000e009424180612046))) (q (ReplayFast.packedGroup 3 0x3ea42dd80251412281c4c289b100820ae47c190090c4601dc28086aa801b04cc005818f0002001c347892f139e07ec34b80890df200443be878304e6048c68686c10e56033416d806708623f5c02f400b800604cc00080070d1e002c00683c500460eb2006c00d0005002e00589d3003e02e2005c0030266045c0008007054a0a4c0fe8fd509621c1c3bf800b0452253c00e8255004a001425e8569085a105c07a89b5130e08040ee400b80060eb4009868f03b60bac0058e0f01d2115c034829680170bac0ed901b07d6152c2fb85531b7100060008133003200040188607015e23b405382d2800301ec0018001000e) (q (ReplayFast.packedGroup 2 0x2c48682410b261da400488fc8017000c00380190002001403d88e90aba106434790070016003c3be83ad0d2e1a4425988fc8017000c4a68d0d200e408c7ad800f01ea18c41ee40058002001c0058037002e3dc4010803b003e0012005c0030266045c000800700160fb400682a5052607f41ef83771a42) (ReplayFast.packedGroup 1 0x320014000807b0061000600280190002000c03d809e80030064000800500f623a40fd80070832))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21831 : (runProg 6 (evenMask 217) (s21831,get4 s21831 0) p21831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h88 h91 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s21831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4436,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5776,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2232,(R (R Z7282 u64 64) u128 128),Z2232,Z2232⟩,Z2961⟩,⟨⟨Z247,(R (R Z4625 u39 39) u103 103),Z247,Z247⟩,⟨(R u93 Z1493 93),(R Z6356 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5162,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1786 u39 39),(R (R Z6700 u64 64) u128 128),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3591⟩,⟨⟨(R u84 Z1023 84),Z5547,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1951,(R (R Z7000 u64 64) u128 128),Z1951,Z1951⟩,Z2778,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4514,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1353,(R (R Z5826 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z7369 u64 64) u128 128),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z2991⟩,⟨⟨Z300,(R (R Z4646 u39 39) u103 103),Z300,Z300⟩,⟨Z1553,(R Z6452 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3211⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5432,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u44 Z1823 44),Z6774,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2653 u20 20),Z3649⟩,⟨⟨(R u93 Z1076 93),Z5607,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z7064,Z2030,Z2030⟩,Z2817,(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4547,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1407 91),(R (R Z6026 u64 64) u128 128),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2320 109),(R Z7506 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u91 Z3029 91)⟩,⟨⟨(R u8 Z369 8),Z4686,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6524,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z7735,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5468,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1845,(R (R Z6847 u64 64) u128 128),Z1845,Z1845⟩,(R u49 Z2682 49),Z3756⟩,⟨⟨(R (R Z1142 u88 88) u94 94),Z5642,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2083,(R (R Z7127 u64 64) u128 128),Z2083,Z2083⟩,Z2846,(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4591 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 (R u84 Z1448 84) 91),(R Z6124 u88 88),(R u91 (R u84 Z1448 84) 91),(R u91 (R u84 Z1448 84) 91)⟩,⟨(R u45 Z2339 45),(R (R Z7556 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u44 Z3055 44)⟩,⟨⟨Z478,Z4727,Z478,Z478⟩,⟨Z1730,(R (R Z6598 u64 64) u128 128),Z1730,Z1730⟩,⟨(R u113 Z2558 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩,⟨⟨Z927,Z5503,Z927,Z927⟩,⟨(R Z1894 u39 39),(R (R Z6900 u64 64) u128 128),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2751,Z3821⟩,⟨⟨(R Z1195 u88 88),Z5747,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2180,(R (R Z7187 u64 64) u128 128),Z2180,Z2180⟩,(R (R Z2891 u88 88) u128 128),Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4442,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5790 u39 39) u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2236 u108 108),Z7310,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2970⟩,⟨⟨(R u8 Z263 8),(R (R Z4631 u39 39) u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1498 93),(R (R Z6400 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),(R Z7654 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z573 12),(R (R Z5169 u39 39) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1799,Z6721,Z1799,Z1799⟩,(R u113 Z2615 113),Z3616⟩,⟨⟨(R u84 Z1030 84),(R (R Z5560 u39 39) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1961,Z7011,Z1961,Z1961⟩,Z2782,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4522 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1359 u94 94),(R (R Z5834 u39 39) u103 103),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z7387 u64 64) u128 128),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z2995⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4656,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6472 u88 88),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),Z7688,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5440,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u44 Z1827 44),Z6801,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u84 Z2663 84),Z3672⟩,⟨⟨Z1091,Z5612,Z1091,Z1091⟩,⟨(R u8 Z2045 8),Z7085,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2828,Z4174⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4558 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1411 91),Z6036,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2325 109),(R (R Z7521 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u91 Z3034 91)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4702,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u80 Z1638 80),Z6552,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,Z6853,Z1851,Z1851⟩,(R u113 Z2714 113),Z3762⟩,⟨⟨(R (R Z1147 u88 88) u94 94),Z5712,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 Z2116 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2853,Z4358⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4596,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u84 Z1457 84),Z6180,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2359 109),(R Z7567 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u44 Z3066 44)⟩,⟨⟨Z504,(R (R Z5094 u39 39) u103 103),Z504,Z504⟩,⟨Z1737,Z6620,Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z7804,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3498⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z5513 u39 39) u103 103),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1924,(R Z6920 u88 88),Z1924,Z1924⟩,Z2763,Z3827⟩,⟨⟨Z1200,(R (R Z5753 u39 39) u103 103),Z1200,Z1200⟩,⟨(R Z2185 u108 108),(R (R Z7226 u64 64) u128 128),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u113 Z2921 113),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1322,(R (R Z5795 u39 39) u103 103),Z1322,Z1322⟩,⟨(R Z2240 u108 108),(R (R (R Z7342 u64 64) u88 88) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2978⟩,⟨⟨Z290,(R (R Z4636 u39 39) u103 103),Z290,Z290⟩,⟨(R u29 Z1503 29),Z6416,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2470 80),(R Z7661 u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z5420,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1814 u103 103),Z6738,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2633,Z3620⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5565 u39 39) u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1967,(R (R Z7030 u64 64) u128 128),Z1967,Z1967⟩,Z2786,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1392 91),Z5847,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 Z2303 45),(R (R Z7397 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2999⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4663,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1581 93),(R Z6488 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3263⟩,⟨⟨(R u80 Z819 80),Z5458,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1831,(R Z6820 u88 88),Z1831,Z1831⟩,Z2668,Z3689⟩,⟨⟨Z1111,(R (R Z5617 u39 39) u103 103),Z1111,Z1111⟩,⟨(R Z2051 u39 39),(R (R Z7106 u64 64) u128 128),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R Z2836 u103 103),Z4179⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4567,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1426,Z6084,Z1426,Z1426⟩,⟨(R u45 Z2331 45),Z7529,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u91 Z3041 91)⟩,⟨⟨(R u65 Z440 65),Z4714,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6566 u64 64) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3458⟩,⟨⟨(R Z907 u20 20),(R (R Z5482 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1860,(R (R Z6862 u64 64) u128 128),Z1860,Z1860⟩,Z2731,Z3771⟩,⟨⟨Z1155,Z5724,Z1155,Z1155⟩,⟨Z2136,(R (R Z7144 u64 64) u128 128),Z2136,Z2136⟩,(R Z2866 u64 64),Z4367⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4610,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1473 29),Z6200,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),(R (R Z7596 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3080⟩,⟨⟨(R Z509 u76 76),Z5112,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1752,Z6656,Z1752,Z1752⟩,⟨(R u49 Z2587 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3506⟩,⟨⟨(R u91 (R u84 Z967 84) 91),Z5536,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨Z1940,(R (R Z6970 u64 64) u128 128),Z1940,Z1940⟩,Z2770,Z3854⟩,⟨⟨(R u8 Z1209 8),(R (R Z5762 u39 39) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2189,Z7242,Z2189,Z2189⟩,(R u113 Z2934 113),Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,(R (R Z5820 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7347,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z2986⟩,⟨⟨(R Z295 u72 72),(R (R Z4640 u39 39) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1507 29),Z6436,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),(R Z7673 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5427,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1819,(R (R Z6747 u64 64) u128 128),Z1819,Z1819⟩,Z2649,Z3639⟩,⟨⟨Z1042,Z5582,Z1042,Z1042⟩,⟨Z1973,(R Z7041 u88 88),Z1973,Z1973⟩,Z2796,Z4151⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1396 91),(R Z5984 u88 88),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2315 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3011⟩,⟨⟨(R u8 Z359 8),Z4678,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1594 93),Z6500,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3337⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z5463,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u44 Z1835 44),Z6839,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u84 Z2672 84),Z3735⟩,⟨⟨Z1119,(R (R Z5628 u39 39) u103 103),Z1119,Z1119⟩,⟨Z2073,(R Z7115 u88 88),Z2073,Z2073⟩,Z2840,Z4314⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4583,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 (R u84 Z1441 84) 91),(R (R Z6098 u64 64) u128 128),(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u45 Z2335 45),Z7536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u91 Z3045 91)⟩,⟨⟨Z459,Z4720,Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6580,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩,⟨⟨(R u84 Z922 84),(R (R Z5487 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1867,(R (R Z6877 u64 64) u128 128),Z1867,Z1867⟩,Z2746,Z3794⟩,⟨⟨Z1172,(R (R Z5729 u39 39) u103 103),Z1172,Z1172⟩,⟨Z2156,(R (R Z7162 u64 64) u128 128),Z2156,Z2156⟩,Z2878,(R (R Z4389 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4619,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1489 93),(R Z6248 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R (R Z7629 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5148,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1761,Z6680,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z7834,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3531⟩,⟨⟨(R u91 Z979 91),Z5542,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1947,(R (R Z6991 u64 64) u128 128),Z1947,Z1947⟩,Z2774,Z3866⟩,⟨⟨Z1216,(R (R Z5766 u39 39) u103 103),Z1216,Z1216⟩,⟨Z2209,(R (R Z7264 u64 64) u128 128),Z2209,Z2209⟩,Z2950,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4437 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1286 93),Z5781,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,(R (R Z7291 u64 64) u128 128),Z2233,Z2233⟩,Z2962⟩,⟨⟨(R u8 Z260 8),(R (R Z4626 u39 39) u103 103),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1495 93),Z6360,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7643 u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z567 12),(R (R Z5165 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1788 u39 39),Z6704,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨(R u84 Z1024 84),Z5549,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1953,Z7003,Z1953,Z1953⟩,Z2779,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4515,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1354 u94 94),(R (R Z5827 u39 39) u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u44 Z2259 44),Z7375,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z2992⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z4647 u39 39) u103 103),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u29 Z1555 29),(R Z6456 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z708 80),Z5433,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1824,(R (R Z6778 u64 64) u128 128),Z1824,Z1824⟩,(R Z2654 u20 20),Z3651⟩,⟨⟨(R u93 Z1077 93),Z5608,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2042,(R (R Z7067 u64 64) u128 128),Z2042,Z2042⟩,Z2818,Z4162⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4550,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1408 91),(R (R Z6028 u64 64) u128 128),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2321 109),(R Z7510 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3031⟩,⟨⟨(R u8 Z372 8),Z4687,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6528,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z7736,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5469,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,Z6848,Z1847,Z1847⟩,(R u49 Z2693 49),Z3758⟩,⟨⟨(R (R Z1143 u88 88) u94 94),Z5651,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 Z2084 45),Z7128,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2847,Z4342⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4592 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1450 84),Z6132,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2356 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u44 Z3060 44)⟩,⟨⟨Z491,Z4730,Z491,Z491⟩,⟨Z1733,(R (R Z6600 u64 64) u128 128),Z1733,Z1733⟩,⟨Z2574,(R (R Z7795 u64 64) u128 128),Z2574,Z2574⟩,Z3493⟩,⟨⟨Z929,Z5504,Z929,Z929⟩,⟨(R u109 Z1905 109),(R Z6905 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2754,Z3823⟩,⟨⟨(R Z1196 u88 88),Z5748,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2182,Z7206,Z2182,Z2182⟩,(R (R Z2892 u88 88) u128 128),Z4395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R (R Z5792 u39 39) u103 103),Z1307,Z1307⟩,⟨(R Z2237 u108 108),Z7311,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2973⟩,⟨⟨Z267,(R (R Z4632 u39 39) u103 103),Z267,Z267⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z6404 u88 88),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z7655 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5170 u39 39) u103 103),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1800,Z6722,Z1800,Z1800⟩,(R u113 Z2616 113),Z3617⟩,⟨⟨(R u84 Z1031 84),(R (R Z5562 u39 39) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1962,Z7013,Z1962,Z1962⟩,Z2783,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4523 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1388 91),(R (R Z5835 u39 39) u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2263 44),(R (R Z7391 u64 64) u128 128),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z2996⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4659,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1568 29),(R Z6476 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z7692,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5454,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1828,(R (R Z6805 u64 64) u128 128),Z1828,Z1828⟩,(R u84 Z2664 84),Z3675⟩,⟨⟨Z1095,Z5613,Z1095,Z1095⟩,⟨(R u8 Z2046 8),Z7093,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2831,Z4175⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4559 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1412 91),Z6048,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2326 109),Z7522,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u91 Z3035 91)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4710,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z6556,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3454⟩,⟨⟨Z883,(R (R Z5473 u39 39) u103 103),Z883,Z883⟩,⟨Z1854,(R (R Z6855 u64 64) u128 128),Z1854,Z1854⟩,(R u113 Z2719 113),Z3763⟩,⟨⟨Z1148,Z5713,Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z7137,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2856,Z4359⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4599,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u29 Z1468 29),Z6184,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3067⟩,⟨⟨(R Z506 u76 76),Z5099,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1749,Z6624,Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R (R Z7807 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3500⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z5518,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1927,(R (R Z6931 u64 64) u128 128),Z1927,Z1927⟩,Z2764,Z3829⟩,⟨⟨Z1203,Z5754,Z1203,Z1203⟩,⟨(R Z2186 u108 108),(R Z7235 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u113 Z2927 113),Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1323,Z5800,Z1323,Z1323⟩,⟨Z2241,Z7343,Z2241,Z2241⟩,Z2983⟩,⟨⟨Z291,(R (R Z4637 u39 39) u103 103),Z291,Z291⟩,⟨(R u29 Z1504 29),Z6420,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2476 80),(R Z7662 u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z5421,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1815,Z6739,Z1815,Z1815⟩,Z2634,Z3632⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5568,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1969,(R (R Z7033 u64 64) u128 128),Z1969,Z1969⟩,Z2787,Z4134⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1393 91),Z5850,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7489 u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3000⟩,⟨⟨(R u8 Z354 8),Z4666,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1583 93),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z7707,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z5460,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u44 Z1832 44),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u84 Z2669 84),Z3718⟩,⟨⟨Z1114,Z5618,Z1114,Z1114⟩,⟨Z2067,(R Z7107 u88 88),Z2067,Z2067⟩,(R Z2837 u103 103),Z4182⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u12 Z1429 12),Z6088,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2332 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3042⟩,⟨⟨(R u65 Z446 65),Z4716,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6567 u64 64) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩,⟨⟨Z908,(R (R Z5484 u39 39) u103 103),Z908,Z908⟩,⟨Z1863,Z6869,Z1863,Z1863⟩,Z2734,Z3773⟩,⟨⟨Z1156,(R (R Z5725 u39 39) u103 103),Z1156,Z1156⟩,⟨(R u44 Z2150 44),Z7148,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2867,Z4370⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4611,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1474 29),Z6224,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R (R Z7604 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3082⟩,⟨⟨(R Z511 u76 76),Z5118,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1755,Z6660,Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3527⟩,⟨⟨(R u84 Z968 84),Z5538,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1943,(R Z6973 u88 88),Z1943,Z1943⟩,Z2771,Z3855⟩,⟨⟨Z1210,(R (R Z5763 u39 39) u103 103),Z1210,Z1210⟩,⟨(R u44 Z2197 44),(R (R Z7247 u64 64) u128 128),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u113 Z2939 113),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1347,(R (R Z5821 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z7352 u64 64) u128 128),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z2987⟩,⟨⟨(R Z296 u72 72),(R (R Z4642 u39 39) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1508 29),Z6440,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),(R Z7674 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5428,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u44 Z1820 44),Z6759,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2650 u20 20),Z3641⟩,⟨⟨(R u29 Z1044 29),Z5598,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z7042,Z1974,Z1974⟩,(R Z2810 u39 39),Z4155⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4542,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1402 91),Z5998,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u109 Z2316 109),(R Z7501 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3023 u27 27)⟩,⟨⟨(R u8 Z360 8),Z4679,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1606,Z6504,Z1606,Z1606⟩,⟨Z2522,(R (R Z7729 u64 64) u128 128),Z2522,Z2522⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5464,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1836 44),Z6840,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u84 Z2673 84),Z3738⟩,⟨⟨Z1121,(R (R Z5629 u39 39) u103 103),Z1121,Z1121⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7116 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2841,Z4318⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4586,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1443 91),(R (R Z6100 u64 64) u128 128),(R u91 Z1443 91),(R u91 Z1443 91)⟩,⟨(R u45 Z2336 45),Z7537,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3046⟩,⟨⟨(R u12 Z471 12),Z4722,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6584,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩,⟨⟨(R u84 Z923 84),Z5490,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1868 u108 108),(R (R Z6882 u64 64) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2748,Z3797⟩,⟨⟨Z1186,(R (R Z5730 u39 39) u103 103),Z1186,Z1186⟩,⟨Z2170,(R (R Z7169 u64 64) u128 128),Z2170,Z2170⟩,(R Z2887 u128 128),(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4622 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1490 93),Z6272,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z7633 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5149 u39 39) u103 103),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1762,(R (R Z6686 u64 64) u128 128),Z1762,Z1762⟩,⟨(R u113 Z2602 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3536⟩,⟨⟨(R u91 Z980 91),(R (R Z5543 u39 39) u103 103),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1948,Z6992,Z1948,Z1948⟩,Z2775,Z3868⟩,⟨⟨(R u8 Z1217 8),(R (R Z5767 u39 39) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2215,Z7267,Z2215,Z2215⟩,Z2956,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4438 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),Z5784,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2234,Z7307,Z2234,Z2234⟩,Z2965⟩,⟨⟨(R u8 Z261 8),(R (R Z4627 u39 39) u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1496 93),Z6384,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R Z7646 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z568 12),(R (R Z5166 u39 39) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1789,(R (R Z6708 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩,⟨⟨(R u84 Z1025 84),(R (R Z5551 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1956,Z7004,Z1956,Z1956⟩,Z2780,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4518,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1355 u94 94),(R (R Z5832 u39 39) u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z7376 u64 64) u128 128),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z2993⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R (R Z4648 u39 39) u103 103),(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6460 u88 88),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z722 u94 94),(R (R Z5435 u39 39) u103 103),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1825,Z6796,Z1825,Z1825⟩,Z2659,Z3668⟩,⟨⟨(R u93 Z1082 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u8 Z2043 8),Z7082,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2820,Z4163⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4555,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1409 91),Z6030,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2322 109),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u91 Z3032 91)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4698,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6532 u64 64) u128 128),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,Z6850,Z1848,Z1848⟩,(R u113 Z2708 113),Z3759⟩,⟨⟨(R (R Z1145 u88 88) u94 94),Z5652,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z2110 109),Z7131,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2850,Z4354⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4594,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1452,Z6160,Z1452,Z1452⟩,⟨(R u109 Z2357 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3061⟩,⟨⟨Z492,Z4731,Z492,Z492⟩,⟨Z1735,Z6606,Z1735,Z1735⟩,⟨Z2575,(R (R Z7796 u64 64) u128 128),Z2575,Z2575⟩,Z3495⟩,⟨⟨Z934,Z5505,Z934,Z934⟩,⟨(R u109 Z1906 109),Z6909,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2757,Z3824⟩,⟨⟨(R Z1197 u88 88),Z5749,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2183 u108 108),Z7212,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u49 Z2895 49),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1315,(R (R Z5793 u39 39) u103 103),Z1315,Z1315⟩,⟨(R Z2238 u108 108),(R (R Z7319 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2975⟩,⟨⟨Z281,(R (R Z4634 u39 39) u103 103),Z281,Z281⟩,⟨(R u29 Z1501 29),Z6408,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R Z7657 u88 88),Z2435,Z2435⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z5171 u39 39) u103 103),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R Z1812 u103 103),(R (R Z6730 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2617 113),Z3618⟩,⟨⟨(R u84 Z1035 84),(R (R Z5563 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1963,(R (R Z7015 u64 64) u128 128),Z1963,Z1963⟩,Z2784,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4524 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1389 91),(R (R Z5836 u39 39) u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2297 45),(R (R Z7394 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2997⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4660,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6480 u88 88),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2514 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5455,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u44 Z1829 44),Z6813,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2666,Z3677⟩,⟨⟨Z1107,Z5615,Z1107,Z1107⟩,⟨(R u8 Z2049 8),(R (R Z7094 u64 64) u128 128),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R Z2834 u103 103),Z4176⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4560 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1413,Z6052,Z1413,Z1413⟩,⟨(R u109 Z2328 109),Z7525,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3037⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4711,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6560,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z7760,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3455⟩,⟨⟨(R Z905 u20 20),Z5478,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1856,Z6857,Z1856,Z1856⟩,(R u113 Z2720 113),Z3767⟩,⟨⟨Z1153,Z5715,Z1153,Z1153⟩,⟨(R u109 Z2122 109),Z7139,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2859,Z4362⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4607,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1470 29),(R Z6188 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2361 109),Z7578,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u44 Z3068 44)⟩,⟨⟨(R Z507 u76 76),(R (R Z5107 u39 39) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1750,(R (R Z6626 u64 64) u128 128),Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z7808,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3503⟩,⟨⟨(R Z959 u20 20),Z5532,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1936,Z6950,Z1936,Z1936⟩,Z2768,Z3830⟩,⟨⟨(R u8 Z1204 8),Z5759,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2187,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2187,Z2187⟩,(R u113 Z2928 113),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1327,(R (R Z5817 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u44 (R u12 Z2246 12) 44),Z7344,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z2984⟩,⟨⟨Z293,(R (R Z4638 u39 39) u103 103),Z293,Z293⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7663 u88 88),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5423 u39 39) u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1817 u103 103),Z6743,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2639,Z3633⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5569,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1971,(R (R Z7035 u64 64) u128 128),Z1971,Z1971⟩,Z2789,Z4138⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4538,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1394 91),Z5851,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2313 109),Z7492,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3004⟩,⟨⟨(R u8 Z356 8),Z4670,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2518 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z5461,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u44 Z1833 44),Z6831,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u84 Z2670 84),Z3729⟩,⟨⟨Z1116,(R (R Z5625 u39 39) u103 103),Z1116,Z1116⟩,⟨Z2068,(R Z7108 u88 88),Z2068,Z2068⟩,(R Z2838 u103 103),Z4183⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u12 Z1432 12),Z6092,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2333 45),Z7533,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u91 Z3043 91)⟩,⟨⟨(R u65 Z447 65),Z4718,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6568 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z7770,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩,⟨⟨(R u84 Z920 84),(R (R Z5485 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1865 u108 108),(R (R Z6873 u64 64) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2736,Z3774⟩,⟨⟨Z1158,(R (R Z5726 u39 39) u103 103),Z1158,Z1158⟩,⟨(R u44 Z2151 44),Z7150,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2869,Z4378⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4615,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1477 29),(R (R Z6231 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),(R (R Z7611 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3087⟩,⟨⟨Z512,(R (R Z5140 u39 39) u103 103),Z512,Z512⟩,⟨Z1759,(R (R Z6672 u64 64) u128 128),Z1759,Z1759⟩,⟨(R u49 Z2589 49),(R (R Z7817 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3528⟩,⟨⟨(R u84 Z969 84),Z5539,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1945,(R (R (R Z6981 u64 64) u88 88) u128 128),Z1945,Z1945⟩,Z2772,Z3857⟩,⟨⟨(R u8 Z1211 8),(R (R Z5764 u39 39) u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u44 Z2198 44),Z7254,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z2942,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4466,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1348,(R (R Z5824 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z7361 u64 64) u128 128),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z2988⟩,⟨⟨(R Z297 u72 72),(R (R Z4643 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1509 29),Z6444,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z671,Z5429,Z671,Z671⟩,⟨Z1821,(R (R Z6763 u64 64) u128 128),Z1821,Z1821⟩,(R Z2651 u20 20),Z3642⟩,⟨⟨(R u29 Z1051 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1975,Z7054,Z1975,Z1975⟩,(R Z2813 u39 39),(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4543,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1405 91),Z6006,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u109 Z2318 109),(R Z7502 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3025 u27 27)⟩,⟨⟨(R u8 Z363 8),Z4680,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1627 u16 16),Z6516,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2523 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z6842,Z1837,Z1837⟩,(R u84 Z2674 84),Z3739⟩,⟨⟨Z1131,(R (R Z5630 u39 39) u103 103),Z1131,Z1131⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z7117 u64 64) u88 88) u128 128),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2843,Z4326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4587,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 (R u84 Z1444 84) 91),Z6120,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u45 Z2337 45),(R (R Z7538 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3052⟩,⟨⟨(R u12 Z472 12),Z4723,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1712,Z6588,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z7788,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩,⟨⟨(R u84 Z924 84),Z5496,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1869 u108 108),(R (R Z6883 u64 64) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2749,Z3813⟩,⟨⟨Z1187,(R (R Z5731 u39 39) u103 103),Z1187,Z1187⟩,⟨Z2171,(R (R Z7171 u64 64) u128 128),Z2171,Z2171⟩,(R (R Z2888 u88 88) u128 128),(R (R Z4391 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4623 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1491 93),(R (R Z6290 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z7634 u88 88),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z554 91),(R (R Z5157 u39 39) u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1763,(R (R Z6688 u64 64) u128 128),Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3564⟩,⟨⟨(R u84 Z1017 84),Z5545,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1949,Z6993,Z1949,Z1949⟩,Z2776,Z3873⟩,⟨⟨(R u8 Z1221 8),Z5772,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2229,(R (R Z7271 u64 64) u128 128),Z2229,Z2229⟩,Z2958,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4439 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5789 u39 39) u103 103),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2235,(R Z7308 u88 88),Z2235,Z2235⟩,Z2967⟩,⟨⟨(R u8 Z262 8),(R (R Z4628 u39 39) u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1497 93),Z6392,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5168 u39 39) u103 103),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R Z1791 u39 39),(R (R Z6712 u64 64) u128 128),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2614 113),Z3615⟩,⟨⟨(R u84 Z1029 84),(R (R Z5559 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1957,(R (R Z7008 u64 64) u128 128),Z1957,Z1957⟩,Z2781,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1356 u94 94),(R (R Z5833 u39 39) u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7383,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z2994⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4651,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u29 Z1557 29),(R Z6464 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3237⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5436,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u44 Z1826 44),Z6797,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2660,Z3671⟩,⟨⟨(R u93 Z1083 93),Z5610,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2044,(R Z7083 u88 88),Z2044,Z2044⟩,Z2822,Z4167⟩⟩,⟨⟨⟨Z88,(R (R Z4557 u39 39) u103 103),Z88,Z88⟩,⟨(R u91 Z1410 91),Z6034,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2323 109),Z7513,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3033⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4700,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6536,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z7742,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z6851,Z1850,Z1850⟩,(R u113 Z2713 113),Z3761⟩,⟨⟨(R Z1146 u94 94),(R (R Z5709 u39 39) u103 103),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z2115 109),Z7133,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2852,Z4356⟩⟩,⟨⟨⟨Z141,Z4595,Z141,Z141⟩,⟨(R u84 Z1454 84),(R (R Z6168 u64 64) u128 128),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2358 109),(R (R Z7565 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u44 Z3062 44)⟩,⟨⟨Z502,Z5092,Z502,Z502⟩,⟨Z1736,Z6616,Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z7803,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3496⟩,⟨⟨Z936,Z5511,Z936,Z936⟩,⟨(R Z1920 u103 103),(R (R Z6916 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2762,Z3826⟩,⟨⟨(R Z1199 u88 88),Z5752,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2184 u108 108),(R (R Z7214 u64 64) u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u49 Z2908 49),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4450,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1321,(R (R Z5794 u39 39) u103 103),Z1321,Z1321⟩,⟨(R Z2239 u108 108),(R (R Z7331 u64 64) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2976⟩,⟨⟨Z282,(R (R Z4635 u39 39) u103 103),Z282,Z282⟩,⟨(R u29 Z1502 29),Z6412,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7659 u64 64) u88 88) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3158⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5182,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1813 u103 103),Z6734,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2626,Z3619⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5564 u39 39) u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1966,(R (R Z7026 u64 64) u128 128),Z1966,Z1966⟩,Z2785,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1390 91),(R (R Z5837 u39 39) u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2299 45),(R (R Z7396 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2998⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4662,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6484 u88 88),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2515 113),Z7700,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z5456 u39 39) u103 103),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1830,(R (R Z6817 u64 64) u128 128),Z1830,Z1830⟩,(R u84 Z2667 84),Z3679⟩,⟨⟨Z1108,Z5616,Z1108,Z1108⟩,⟨(R u8 Z2050 8),(R Z7095 u88 88),(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2835,Z4178⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u12 Z1425 12),(R Z6056 u88 88),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2329,Z7526,Z2329,Z2329⟩,(R u91 Z3038 91)⟩,⟨⟨(R u65 Z434 65),Z4712,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6564,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3456⟩,⟨⟨(R Z906 u20 20),(R (R Z5481 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1857,Z6858,Z1857,Z1857⟩,(R u113 Z2726 113),Z3769⟩,⟨⟨Z1154,(R (R Z5717 u39 39) u103 103),Z1154,Z1154⟩,⟨Z2133,Z7141,Z2133,Z2133⟩,(R Z2864 u64 64),Z4366⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4608,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1472 29),Z6192,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2362 109),(R (R Z7587 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u44 Z3072 44)⟩,⟨⟨(R Z508 u76 76),Z5111,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1751,(R (R Z6628 u64 64) u128 128),Z1751,Z1751⟩,⟨(R u49 Z2586 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3505⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5534 u39 39) u103 103),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1937,(R (R Z6958 u64 64) u128 128),Z1937,Z1937⟩,Z2769,Z3847⟩,⟨⟨Z1205,(R (R Z5761 u39 39) u103 103),Z1205,Z1205⟩,⟨(R Z2188 u108 108),Z7238,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u113 Z2933 113),Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4459,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1330,(R (R Z5819 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u44 (R u12 Z2249 12) 44),Z7345,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z2985⟩,⟨⟨(R Z294 u72 72),(R (R Z4639 u39 39) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1506 29),Z6432,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5425,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1818,Z6745,Z1818,Z1818⟩,Z2645,Z3637⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5581,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1972,Z7039,Z1972,Z1972⟩,Z2792,Z4146⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4539,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1395 91),Z5859,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2314 109),Z7499,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3005⟩,⟨⟨(R u8 Z357 8),Z4671,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6496,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2519 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3335⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5462,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1834,(R (R Z6838 u64 64) u128 128),Z1834,Z1834⟩,Z2671,Z3733⟩,⟨⟨Z1118,(R (R Z5626 u39 39) u103 103),Z1118,Z1118⟩,⟨Z2070,(R Z7114 u88 88),Z2070,Z2070⟩,(R Z2839 u103 103),Z4187⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1440 91),Z6096,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2334 45),Z7534,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u91 Z3044 91)⟩,⟨⟨Z455,Z4719,Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z7774,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩,⟨⟨(R u84 Z921 84),(R (R Z5486 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1866 u108 108),Z6875,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2742,Z3793⟩,⟨⟨Z1167,(R (R Z5728 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u44 Z2152 44),(R (R Z7151 u64 64) u128 128),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2872,Z4386⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4616,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6232 u64 64) u128 128),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,Z7618,Z2382,Z2382⟩,Z3093⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5144,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1760,Z6676,Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z7833,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3530⟩,⟨⟨(R u91 (R u84 Z970 84) 91),Z5541,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨Z1946,Z6984,Z1946,Z1946⟩,Z2773,Z3861⟩,⟨⟨(R u8 Z1215 8),(R (R Z5765 u39 39) u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2199 44),(R (R Z7256 u64 64) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2946,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1349,(R (R Z5825 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7362,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z2989⟩,⟨⟨(R Z299 u72 72),(R (R Z4644 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1510 29),(R (R Z6448 u64 64) u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),(R Z7678 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5430,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1822,Z6771,Z1822,Z1822⟩,(R Z2652 u20 20),Z3644⟩,⟨⟨(R u93 Z1070 93),Z5605,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R Z7056 u88 88),Z1976,Z1976⟩,Z2815,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4546,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1406 91),Z6012,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2319 109),(R Z7503 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3028⟩,⟨⟨(R u8 Z365 8),Z4683,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1628 u64 64),Z6520,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),Z7733,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5467,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1838 44),Z6843,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2675,Z3741⟩,⟨⟨Z1140,Z5640,Z1140,Z1140⟩,⟨(R (R Z2081 u72 72) u103 103),Z7118,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2844,Z4336⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4590 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1446 91),(R Z6123 u88 88),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u45 Z2338 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3054⟩,⟨⟨(R u12 Z475 12),Z4726,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1729,Z6592,Z1729,Z1729⟩,⟨(R u113 Z2557 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩,⟨⟨Z926,Z5497,Z926,Z926⟩,⟨(R Z1870 u108 108),Z6892,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2750,Z3820⟩,⟨⟨Z1190,Z5737,Z1190,Z1190⟩,⟨Z2179,Z7185,Z2179,Z2179⟩,(R (R Z2890 u88 88) u128 128),(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨Z244,(R (R Z4624 u39 39) u103 103),Z244,Z244⟩,⟨(R u93 Z1492 93),(R (R Z6292 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),(R Z7635 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u91 Z558 91),Z5158,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1765,Z6696,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3566⟩,⟨⟨(R u84 Z1018 84),Z5546,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1950,Z6995,Z1950,Z1950⟩,Z2777,Z3874⟩,⟨⟨Z1254,Z5775,Z1254,Z1254⟩,⟨Z2230,Z7278,Z2230,Z2230⟩,Z2959,Z4435⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21831 ok21831)
