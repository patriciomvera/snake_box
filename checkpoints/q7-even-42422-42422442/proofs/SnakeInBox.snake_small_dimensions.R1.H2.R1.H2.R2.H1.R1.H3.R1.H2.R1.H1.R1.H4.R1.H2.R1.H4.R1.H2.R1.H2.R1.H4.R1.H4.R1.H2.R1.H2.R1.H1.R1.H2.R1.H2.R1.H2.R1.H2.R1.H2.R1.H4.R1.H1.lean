import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s41625 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14020088513050675347548) (lf 7305649325995941199894) (lf 90117)) (node (lf 972878684850667668) (lf 100066497314846) (lf 9076870055333542608976) (lf 972878684850667668)) (node (lf 9076653869361651826838) (lf 1008911876090232862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1062963871671484496) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 1140924421) (lf 3359007) (lf 7305703376888051138596) (lf 1140924421)) (node (lf 8486322024707295297670) (lf 105558351306816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091053) (lf 8264961099116549947444) (lf 16980091053) (lf 16980091053)) (node (lf 794717) (lf 6789194527430081380360) (lf 794717) (lf 794717))) (node (node (lf 9346855575561) (lf 3293511) (lf 7305703377987562766374) (lf 9346855575561)) (node (lf 61026184060967) (lf 8264916043329066860560) (lf 61026184060967) (lf 61026184060967)) (node (lf 13356277897) (lf 1071941932593037320) (lf 13356277897) (lf 13356277897)) (node (lf 7852564549) (lf 9002749775282748817420) (lf 7852564549) (lf 7852564549))) (node (node (lf 810731505810817156) (lf 3391869) (lf 1099005864239333424) (lf 810731505810817156)) (node (lf 12282388627) (lf 7822230218754297856024) (lf 12282388627) (lf 12282388627)) (node (lf 61028197523471) (lf 747687708499165220) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911023) (lf 1071984264193359886) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335443) (lf 17249001663) (lf 1044931880639922198) (lf 1335443)) (node (lf 6509813785) (lf 117653516083230) (lf 9076870070726705397868) (lf 6509813785)) (node (lf 532537) (lf 1135030259721961502) (lf 532537) (lf 532537)) (node (lf 8191327264458147414166) (lf 6493884492663606050824) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 11476787339) (lf 3457321) (lf 9002839860469435924516) (lf 11476787339)) (node (lf 3154485291) (lf 1008918473160097859) (lf 3154485291) (lf 3154485291)) (node (lf 4362543153) (lf 8265060179407863906358) (lf 4362543153) (lf 4362543153)) (node (lf 6510338127) (lf 8781478916191355863048) (lf 6510338127) (lf 6510338127))) (node (node (lf 3288473609) (lf 3391829) (lf 1153022670817132582) (lf 3288473609)) (node (lf 131404458762415) (lf 819734302253563920) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638143113) (lf 127553751842828) (lf 15638143113) (lf 15638143113)) (node (lf 7986798663) (lf 9002893890470824935436) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517438318590189256710) (lf 878297594512916496) (lf 9076734934150581715000) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 954846689524039704) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432081) (lf 1107975678689460260) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 6789140490831622602772) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 7969930271034297679894) (lf 13221568645)) (node (lf 417827) (lf 107213927071788) (lf 417827) (lf 417827)) (node (lf 1007679) (lf 7896125292435443646508) (lf 1007679) (lf 1007679)) (node (lf 14564384981) (lf 7674512142180183867400) (lf 14564384981) (lf 14564384981))) (node (node (lf 112711552835723) (lf 3424565) (lf 8781541981979301953572) (lf 112711552835723)) (node (lf 26941055082509) (lf 1135030259721961539) (lf 26941055082509) (lf 26941055082509)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 8781713103371979554824) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7674638247921714299016) (lf 3318163) (lf 140753058971686) (lf 7674638247921714299016)) (node (lf 26941189365777) (lf 1008885487811280912) (lf 26941189365777) (lf 26941189365777)) (node (lf 51132727140421) (lf 1098963530759962638) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726091) (lf 1153051256375050252) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 1134986279256612880) (lf 1044949475913236548) (lf 1253401)) (node (lf 9002857885867424759956) (lf 954857684640038942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 140748629434406) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 8707655917696434176020) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 1153055655092715542) (lf 2617434119)) (node (lf 1026915284114751620) (lf 864790095440904244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1548349) (lf 9298023799943902789678) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770111562) (lf 7969732104954111623176) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 43432789794827) (lf 3375425) (lf 1153040262869221412) (lf 43432789794827)) (node (lf 97318390243469) (lf 819734300642754576) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758931077) (lf 9298167936022699835476) (lf 13758931077) (lf 13758931077)) (node (lf 1876163) (lf 6051207673089068548108) (lf 1876163) (lf 1876163))) (node (node (lf 3556941843) (lf 3457393) (lf 1044943977012838448) (lf 3556941843)) (node (lf 97318524526737) (lf 1008889885857398808) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960662733) (lf 140747891441684) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1153011674090078222) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410057) (lf 954870333587488792) (lf 9076861042636729712710) (lf 3825410057)) (node (lf 105015777091751) (lf 98961281417246) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771141) (lf 127555698122808) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 1044949472692011028) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 8707601875600417259542) (lf 1106053)) (node (lf 1269899) (lf 105557613084702) (lf 1108013066178445400) (lf 1269899)) (node (lf 3825655861) (lf 963882476215304222) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 127557845344344) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 9731907719) (lf 3490079) (lf 8707655926492527198244) (lf 9731907719)) (node (lf 3825606695) (lf 1008911880586788928) (lf 3825606695) (lf 3825606695)) (node (lf 4362592303) (lf 8265060178308352278580) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 7969786148149640167432) (lf 8389369933) (lf 8389369933))) (node (node (lf 1140973577) (lf 3457357) (lf 8707655927592038826022) (lf 1140973577)) (node (lf 91277957943850287122169894) (lf 7822203192758487072784) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638143175) (lf 698136016963354636) (lf 15638143175) (lf 15638143175)) (node (lf 15638241477) (lf 7969741114352389636108) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087049461892) (lf 3506557) (lf 9076861030542101807152) (lf 954862087049461892)) (node (lf 31339638579237) (lf 8264961083723387158552) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644899552838074382) (lf 828752499644497956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449747505) (lf 1153051256509267982) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 872488965) (lf 140753999085790) (lf 7305739397988488773654) (lf 872488965)) (node (lf 204817) (lf 123151745310750) (lf 204817) (lf 204817)) (node (lf 101717107974297) (lf 8264925065921484406828) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 8707493781512778776584) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1155085) (lf 3440941) (lf 7674728330355460833316) (lf 1155085)) (node (lf 7181033515) (lf 117653516173347) (lf 7181033515) (lf 7181033515)) (node (lf 141300197744817) (lf 8265096208204882935862) (lf 141300197744817) (lf 141300197744817)) (node (lf 6375989279) (lf 9002893888271801679880) (lf 6375989279) (lf 6375989279))) (node (node (lf 79724190736521) (lf 3408215) (lf 1044943976341749798) (lf 79724190736521)) (node (lf 105015105872015) (lf 7527136352371890192400) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874094915720) (lf 698139315632504846) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577798375) (lf 1044949472155140108) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879251) (lf 878307490117713936) (lf 9076770962947600744504) (lf 118207768879251)) (node (lf 134702322573461) (lf 7896161310237346398232) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 828753601303609382) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 7969732111551181389844) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 1044953870872805398) (lf 11074183301)) (node (lf 1466531) (lf 1008900880973979692) (lf 1466531) (lf 1466531)) (node (lf 11585104751533025017898) (lf 1135001672419491884) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14564384921) (lf 9002677715489687502856) (lf 14564384921) (lf 14564384921))) (node (node (lf 112711552835717) (lf 3359031) (lf 7969930278730879074340) (lf 112711552835717)) (node (lf 90671650296583557193433100) (lf 6420151563962208682000) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630403) (lf 9298167925027583557696) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 6051171644292049518604) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1204243) (lf 3473761) (lf 1153052357631524902) (lf 1204243)) (node (lf 401455) (lf 8265105194513416765456) (lf 401455) (lf 401455)) (node (lf 59928551661581) (lf 747682760227078164) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 6125057700878335901710) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48929945346069) (lf 107212584501272) (lf 8707836088069808390212) (lf 48929945346069)) (node (lf 1499191) (lf 810743593928343582) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 936845489918836784) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980628) (lf 1044936278552281108) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 7231871364596804927524) (lf 10134560903)) (node (lf 3691372583) (lf 1008905283517022260) (lf 3691372583) (lf 3691372583)) (node (lf 8389140541) (lf 9298077843139431333934) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 9002749773083725561864) (lf 1810587) (lf 1810587))) (node (node (lf 81605370651179753903570950) (lf 3522881) (lf 1108013062688784420) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 954842291477135376) (lf 130304007577741) (lf 130304007577741)) (node (lf 117111747289221) (lf 698139315229851656) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 1044917586317459468) (lf 1892547) (lf 1892547))) (node (node (lf 46732801155093) (lf 3252619) (lf 1153030368069730352) (lf 46732801155093)) (node (lf 105564995961004) (lf 7527046284777389129752) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886822541) (lf 792718756635082774) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 1153012773601722382) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 8781623070961850581072) (lf 84122774184073)) (node (lf 135802102669479) (lf 1135006070465789982) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 891820488761327684) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805189939383) (lf 8707836061681529323540) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1597573) (lf 139104664527037) (lf 1153011674626949142) (lf 1597573)) (node (lf 2080563215) (lf 112163272884254) (lf 1071986469256413292) (lf 2080563215)) (node (lf 4362543159) (lf 117653516173342) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 134155989114996) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 10268778629) (lf 3309861) (lf 1153018272636338212) (lf 10268778629)) (node (lf 3288637449) (lf 1135012667535679552) (lf 3288637449) (lf 3288637449)) (node (lf 4228243487) (lf 8265096207105371308084) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 9002803816279254106120) (lf 15101305037) (lf 15101305037))) (node (node (lf 5435957263) (lf 3408207) (lf 1153018272770555942) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 7084360451406527102992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638077637) (lf 747682759690207244) (lf 15638077637) (lf 15638077637)) (node (lf 15906676901) (lf 7969786150348663422988) (lf 15906676901) (lf 15906676901))) (node (node (lf 30238650343447) (lf 878285499884830736) (lf 1153056756349190192) (lf 30238650343447)) (node (lf 64325255864357) (lf 7822284261949826400280) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523155985) (lf 972867689868099620) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657385143260282928) (lf 6789077440436839301140) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 1409392645) (lf 135255903944894) (lf 8781478923887937257494) (lf 1409392645)) (node (lf 794641) (lf 138551552344094) (lf 794641) (lf 794641)) (node (lf 101717040857240) (lf 8264952087519248678956) (lf 101717040857240) (lf 101717040857240)) (node (lf 48934106603545) (lf 1044913188002447368) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 5167521805) (lf 3359023) (lf 8781532974780047196196) (lf 5167521805)) (node (lf 15772000427) (lf 1008922871206674499) (lf 15772000427) (lf 15772000427)) (node (lf 141300197695665) (lf 7822338327135587500096) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 9076734907762302648328) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059465) (lf 3211609) (lf 1153035864956862502) (lf 114908697059465)) (node (lf 8781505959783715651750) (lf 8265006115321614434320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302231115) (lf 792718756098211854) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 8707836057283482812428) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145171) (lf 107212048023568) (lf 1108013064030961720) (lf 118209782145171)) (node (lf 101716973625493) (lf 9298122867041077215256) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 936839992360697894) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 9002749779680795328532) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1062977065475473430) (lf 1105927)) (node (lf 6778429477) (lf 864786796906020910) (lf 6778429477) (lf 6778429477)) (node (lf 1548443) (lf 9298167914032467279916) (lf 1548443) (lf 1548443)) (node (lf 15101272217) (lf 8707538817509052563464) (lf 15101272217) (lf 15101272217))) (node (node (lf 918828891648401546) (lf 3506487) (lf 9002947946860493013028) (lf 918828891648401546)) (node (lf 90673421238059478307602444) (lf 684626313432203280) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734412128261) (lf 8265096220299510841420) (lf 46734412128261) (lf 46734412128261)) (node (lf 942181) (lf 8707502790911056789516) (lf 942181) (lf 942181))) (node (node (lf 10134659219) (lf 3162467) (lf 8707691961886615994416) (lf 10134659219)) (node (lf 401453) (lf 783709901133430808) (lf 401453) (lf 401453)) (node (lf 100344827939109294114947084) (lf 891797948303196180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 7305649321597894688782) (lf 7315693613) (lf 7315693613))) (node (node (lf 31337759301641) (lf 810731500307120152) (lf 7969930297422576746566) (lf 31337759301641)) (node (lf 93696104730989123407855654) (lf 95662746484766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 1071953478740197424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298262528114529304756) (lf 7969876226739257507860) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 1044926384021225508) (lf 11208351879)) (node (lf 6912663591) (lf 1135014320561684532) (lf 6912663591) (lf 6912663591)) (node (lf 499757) (lf 1135002771931119662) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 7231871349203642138632) (lf 1728715) (lf 1728715))) (node (node (lf 96216999387271) (lf 3227973) (lf 9076861023945032040484) (lf 96216999387271)) (node (lf 6936768500368374268044) (lf 6420241635954756255760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027664488512300269574) (lf 792718755695558664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925283) (lf 6789140486433576091660) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 9076734929752535203888) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 8264916047727113371672) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 936833944711200790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 1044936278149627918) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 119307280507017) (lf 94568939094046) (lf 1062977069367787600) (lf 119307280507017)) (node (lf 135801968418967) (lf 954863182198259742) (lf 135801968418967) (lf 135801968418967)) (node (lf 9002984002601856041108) (lf 1071964473856475204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986683961) (lf 9003074038853966594068) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1153012774138593302) (lf 1597575)) (node (lf 253969) (lf 116559171977246) (lf 140753462165614) (lf 253969)) (node (lf 4362543157) (lf 1008922871206674462) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 1099008061853302892) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1006739467) (lf 3326247) (lf 7969822192339821985828) (lf 1006739467)) (node (lf 1333096278577676296) (lf 112155421147203) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 12819292335) (lf 864791189248278582) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 7674674271766769500168) (lf 16980353229) (lf 16980353229))) (node (node (lf 44531361882121) (lf 3178833) (lf 8707691956389057855526) (lf 44531361882121)) (node (lf 105015240155303) (lf 8264952072126085890064) (lf 105015240155303) (lf 105015240155303)) (node (lf 15637979273) (lf 891797947766325260) (lf 15637979273) (lf 15637979273)) (node (lf 9003074085041038983332) (lf 7674674273965792755724) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47830836371475) (lf 107212047630352) (lf 1044943977549709368) (lf 47830836371475)) (node (lf 93091568025198314593337364) (lf 7822338305145354944536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448785) (lf 1062939680268189732) (lf 5436448785) (lf 5436448785)) (node (lf 1990771) (lf 8707538824106122330132) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630814725) (lf 141304224555201) (lf 7674737329858134196246) (lf 4630814725)) (node (lf 10625756967207314849808) (lf 864785697394393132) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 499763) (lf 8265006130714777223212) (lf 499763) (lf 499763)) (node (lf 5973385241) (lf 1152999579059339272) (lf 5973385241) (lf 5973385241))) (node (node (lf 5167751181) (lf 3506479) (lf 7674737337554715590692) (lf 5167751181)) (node (lf 8633859947400709554314) (lf 1008923970718318659) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620231151792) (lf 954868679756595264) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490649) (lf 9002983960264349253640) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 114910844559501) (lf 3440987) (lf 1153040263003439142) (lf 114910844559501)) (node (lf 8781505959233624260750) (lf 7896125277042280857616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 936833944174329870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 1099005861823414284) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870386017198226) (lf 1008895936393117712) (lf 1153051259327840312) (lf 963870386017198226)) (node (lf 134702859460757) (lf 819749693805658142) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929188018558074372242) (lf 1071947981182058534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300565) (lf 8781397857995132813332) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 9076861016248450646038) (lf 4764803079)) (node (lf 125906229502117) (lf 954870335063883822) (lf 125906229502117) (lf 125906229502117)) (node (lf 1466539) (lf 8264961095818015064110) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931))) (node (node (lf 25840603766799) (lf 3440955) (lf 8707836070477622345764) (lf 25840603766799)) (node (lf 95119232770189) (lf 9297843639466133225488) (lf 95119232770189) (lf 95119232770189)) (node (lf 11953940565910645915652) (lf 1008922871206674510) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 7969660049559096819724) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161207443) (lf 3285391) (lf 8781532981377116962864) (lf 14161207443)) (node (lf 532529) (lf 918817891967811608) (lf 532529) (lf 532529)) (node (lf 130305886871749) (lf 1062934734143586324) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 8707601871202370748430) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3825410069) (lf 878307490654584856) (lf 1062977068696698950) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 1135002771930857502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470319301) (lf 882806692436803640) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798679) (lf 7674737328758622568468) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 9076545771971115532324) (lf 13356032135)) (node (lf 819750800901554310) (lf 918839888039215168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559213) (lf 8265105211006091182126) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 8707610875103090622472) (lf 1810525) (lf 1810525))) (node (node (lf 95667176464522) (lf 3162439) (lf 9076897052742051069988) (lf 95667176464522)) (node (lf 8707709974640019669132) (lf 7527046280379342618640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036103) (lf 936833943771676680) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190661) (lf 3539321) (lf 9002983982254581809200) (lf 99516071190661)) (node (lf 7717969971) (lf 7822203197156533583896) (lf 7717969971) (lf 7717969971)) (node (lf 61028331806795) (lf 1062934734277804054) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927727) (lf 1044949472289357838) (lf 7449927727) (lf 7449927727))) (node (node (lf 119309428007061) (lf 95662008287262) (lf 140753059315792) (lf 119309428007061)) (node (lf 7010591510958326464662) (lf 918839882200645662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587207) (lf 1062958374113345606) (lf 48934106587207) (lf 48934106587207)) (node (lf 206716105588792) (lf 6125057705276382412822) (lf 206716105588792) (lf 206716105588792)))))) (node (node (node (node (node (lf 155653) (lf 14020088513050675347516) (lf 7674584207470803320854) (lf 155653)) (node (lf 972878684850667656) (lf 100060054863902) (lf 1062977069904658520) (lf 972878684850667656)) (node (lf 9076653868811560468630) (lf 1135012667535654942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1062963869524000848) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1677795333) (lf 3408159) (lf 7674638258362913259556) (lf 1677795333)) (node (lf 3288653861) (lf 107215269249088) (lf 3288653861) (lf 3288653861)) (node (lf 1135012671898681516) (lf 7822284277342989189172) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241820749) (lf 7231916385199915925512) (lf 6241820749) (lf 6241820749))) (node (node (lf 1140973581) (lf 3342663) (lf 7674638259462424887334) (lf 1140973581)) (node (lf 61026184060943) (lf 9297933711458680799248) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564335815) (lf 1098963530357309448) (lf 14564335815) (lf 14564335815)) (node (lf 6778560549) (lf 9076536751577721241612) (lf 6778560549) (lf 6778560549))) (node (node (lf 954846693886673028) (lf 3416479) (lf 1108013063494090800) (lf 954846693886673028)) (node (lf 16308953267) (lf 7896017195049270280216) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465414) (lf 747687706351681572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 1099005861957632014) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1597587) (lf 17248936159) (lf 8707655918795945803798) (lf 1597587)) (node (lf 4362330129) (lf 117660831105054) (lf 1153052362329145452) (lf 4362330129)) (node (lf 4362543129) (lf 7084333445201925619756) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571222) (lf 6789032397843495747592) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 13624270987) (lf 3244331) (lf 9076626836764408348708) (lf 13624270987)) (node (lf 3020251147) (lf 1008918479804039244) (lf 3020251147) (lf 3020251147)) (node (lf 11806208975238779568176) (lf 9298077847537477845046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 9002839845076273135624) (lf 6510338079) (lf 6510338079))) (node (node (lf 5435957257) (lf 3424597) (lf 7305793449980110340134) (lf 5435957257)) (node (lf 131403519221903) (lf 7896026197850478526480) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044953874766020804) (lf 1062934733606715404) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7986798631) (lf 7674737324360576057356) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546404981246148614) (lf 810737552788455440) (lf 1153035866164822072) (lf 84023517546404981246148614)) (node (lf 134702591025331) (lf 963853888912998424) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556881) (lf 140748495478820) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 7231862348601457147924) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8781587010278994346006) (lf 10000375941)) (node (lf 1351843) (lf 963877534184423468) (lf 1351843) (lf 1351843)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 119311441764505) (lf 7969660047360073564168) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 95117487743109) (lf 3473717) (lf 9002902910864219226148) (lf 95117487743109)) (node (lf 59926672416805) (lf 1135030264486920288) (lf 59926672416805) (lf 59926672416805)) (node (lf 614467) (lf 9298113881832055013440) (lf 614467) (lf 614467)) (node (lf 141302345441489) (lf 9076861008551869251592) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 936845489248256140) (lf 3375457) (lf 9003074048749571244070) (lf 936845489248256140)) (node (lf 3288719405) (lf 1134986279256702992) (lf 3288719405) (lf 3288719405)) (node (lf 59928820162629) (lf 140747891392526) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 6051198666989325418510) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 1135014318145765392) (lf 8707800059272789360708) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 963864884028997662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 828759098861748272) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 8781442893991406600212) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 1153056754604359702) (lf 4764917767)) (node (lf 1026919682161262724) (lf 954862087988478004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362575925) (lf 918829986730311726) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1044925282630533128) (lf 1827037) (lf 1827037))) (node (node (lf 25840603750407) (lf 3408193) (lf 1062977066414997540) (lf 25840603750407)) (node (lf 130304007577765) (lf 864770297587548176) (lf 130304007577765) (lf 130304007577765)) (node (lf 15369674949) (lf 9298167937122211463254) (lf 15369674949) (lf 15369674949)) (node (lf 1876131) (lf 7231799293808627335180) (lf 1876131) (lf 1876131))) (node (node (lf 5704425491) (lf 3482023) (lf 8707755012281399296048) (lf 5704425491)) (node (lf 106114751783057) (lf 1134990677302820888) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306155323533) (lf 738675561106538518) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 6494001589552452780046) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5972893705) (lf 963853888912908312) (lf 1153051260267364422) (lf 5972893705)) (node (lf 105015777091735) (lf 954862082686615582) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 1062950677531951160) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 8707800032884510294036) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 141304224719085) (lf 8781388851895389683734) (lf 1138821)) (node (lf 172045) (lf 107215269134366) (lf 140753059381336) (lf 172045)) (node (lf 31339772813337) (lf 1008918473160097822) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 1062968269717995608) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 10268778631) (lf 3522847) (lf 8781442902787499622436) (lf 10268778631)) (node (lf 3288653833) (lf 1008911876090257472) (lf 3288653833) (lf 3288653833)) (node (lf 4362592287) (lf 9298077846437966217268) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 1044931879700398088) (lf 761933) (lf 761933))) (node (node (lf 26939175854089) (lf 3490125) (lf 8781442903887011250214) (lf 26939175854089)) (node (lf 91277957880799342247591950) (lf 7895990169053459496976) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564253833) (lf 698139315498287116) (lf 14564253833) (lf 14564253833)) (node (lf 15638241445) (lf 1044926382410612748) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087250813060) (lf 3539325) (lf 1153051258790969392) (lf 954862087250813060)) (node (lf 64325255864371) (lf 9297978751853001097240) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 882795697320525860) (lf 1712209) (lf 1712209)) (node (lf 7315529777) (lf 1153052356020912142) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1409359877) (lf 140753999085758) (lf 7674674279463350894614) (lf 1409359877)) (node (lf 532505) (lf 123158389325854) (lf 532505) (lf 532505)) (node (lf 106115288719513) (lf 9297942734051098345516) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 6051171642093026263048) (lf 1777753) (lf 1777753))) (node (node (lf 3020005387) (lf 3457325) (lf 7969876235535350530084) (lf 3020005387)) (node (lf 90068884478223274941366282) (lf 123156241842254) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115557171377) (lf 8265105215404137693238) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321431) (lf 7969930263337716285448) (lf 15101321431) (lf 15101321431))) (node (node (lf 97316511015053) (lf 3424599) (lf 8781541983078813581350) (lf 97316511015053)) (node (lf 131404458746023) (lf 864770298527350800) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044953874766020744) (lf 698140415144149006) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15638257863) (lf 8707800028486463782924) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834823) (lf 918813493921603600) (lf 1062977067757174840) (lf 100615582834823)) (node (lf 103916265447589) (lf 8265096191712208519192) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 828753599156125734) (lf 5839167571) (lf 5839167571)) (node (lf 1108019665060905138) (lf 1044925283435839508) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 8707836062781040951318) (lf 13221666949)) (node (lf 1351717) (lf 1008913530458210348) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 7896161321232462676012) (lf 1564861) (lf 1564861)) (node (lf 15101272277) (lf 6789077433839769534472) (lf 15101272277) (lf 15101272277))) (node (node (lf 774698310208405636) (lf 3408183) (lf 1044949473765752868) (lf 774698310208405636)) (node (lf 90673421238059478307651620) (lf 6641512492847125954576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 954875276826361932) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909264) (lf 6493893502061884063756) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1543675923) (lf 3490145) (lf 1153055656166457382) (lf 1543675923)) (node (lf 4362477615) (lf 9298122862643030704144) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947140) (lf 792718756500865044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 6493992582353198022670) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 774708756306296856) (lf 1099005865581510724) (lf 1677910025)) (node (lf 31339772698647) (lf 819750793317302302) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 972874286937866288) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 8707691946493453205524) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11208302727) (lf 3211535) (lf 7305658340891777351716) (lf 11208302727)) (node (lf 3154436103) (lf 1008905279020490804) (lf 3154436103) (lf 3154436103)) (node (lf 4094074925) (lf 954858784151945262) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1153011673687425032) (lf 1827027) (lf 1827027))) (node (node (lf 81605370723237347941498886) (lf 3547567) (lf 140753058955300) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 963849490866094096) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412670172895966150788) (lf 698140414741495816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1153003977374351372) (lf 1892515) (lf 1892515))) (node (node (lf 3556941829) (lf 3309943) (lf 1044949474571059248) (lf 3556941829)) (node (lf 97318457409680) (lf 774702704026288152) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306960629901) (lf 828747553654112278) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598604) (lf 1044931880103051278) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715094462613) (lf 1134996726496591896) (lf 9002983999846767853648) (lf 101715094462613)) (node (lf 135802102669463) (lf 864791188308672542) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 936856485035114564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1112522164304265398) (lf 9002983966861419020308) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138823) (lf 1153060609204256988) (lf 6789149499130388987926) (lf 1138823)) (node (lf 6375596055) (lf 10939383838) (lf 1099008067020685420) (lf 6375596055)) (node (lf 466999) (lf 123151745400862) (lf 466999) (lf 466999)) (node (lf 103367511432038389123694614) (lf 135255500742774) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 10268844169) (lf 3162407) (lf 7231952429390097743908) (lf 10268844169)) (node (lf 3825508361) (lf 1135014321366990912) (lf 3825508361) (lf 3825508361)) (node (lf 12953575607) (lf 8265105214304626065460) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 9076590792574226530312) (lf 16980386013) (lf 16980386013))) (node (node (lf 44533509398543) (lf 3457359) (lf 7231952430489609371686) (lf 44533509398543)) (node (lf 97318524510375) (lf 7527082309176361648144) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027366537) (lf 792718755963994124) (lf 14027366537) (lf 14027366537)) (node (lf 16443547845) (lf 1044931879968833548) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836387863) (lf 79167186255888) (lf 7305793459875714990136) (lf 47830836387863)) (node (lf 64325255864341) (lf 7896071238244798824472) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 972867687720615972) (lf 6510223439) (lf 6510223439)) (node (lf 1657385143260282928) (lf 7231799298206673846292) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 2483134469) (lf 17249050849) (lf 9076626829067826954262) (lf 2483134469)) (node (lf 794689) (lf 783720904101576748) (lf 794689) (lf 794689)) (node (lf 105565532897432) (lf 9297969755648862617644) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288983) (lf 8707502788712033533960) (lf 6510288983) (lf 6510288983))) (node (node (lf 42334217707533) (lf 3408175) (lf 9002893903664964468772) (lf 42334217707533)) (node (lf 11745452171) (lf 1008922877850550356) (lf 11745452171) (lf 11745452171)) (node (lf 869299194305118384) (lf 7896125303430559924288) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338129) (lf 1153035862943596552) (lf 6510338129) (lf 6510338129))) (node (node (lf 114910844559503) (lf 3277145) (lf 1044953871946547238) (lf 114910844559503)) (node (lf 8781442908838841073806) (lf 9298023783451228373008) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 828747553117241358) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 9002983962463372509196) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782145159) (lf 954870333050617872) (lf 140753059119160) (lf 118209782145159)) (node (lf 134702591025317) (lf 9298167903037351002136) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 972868789379727398) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 7231871355800711905300) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1071984264730230806) (lf 1006706695)) (node (lf 55528894341157) (lf 918841538044854318) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638552) (lf 8781325793804024987656) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 918828891447050372) (lf 3522871) (lf 9076734923155465437220) (lf 918828891447050372)) (node (lf 97318390292645) (lf 7822104113566684741648) (lf 97318390292645) (lf 97318390292645)) (node (lf 11953940565911115702338) (lf 8265105227498765598796) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 827427) (lf 5534689831825006821388) (lf 827427) (lf 827427))) (node (node (lf 12013707411) (lf 3195235) (lf 9002839867066505691184) (lf 12013707411)) (node (lf 4362477613) (lf 810731499300306968) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 936833944576983060) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 7674584203072756809742) (lf 8389501005) (lf 8389501005))) (node (node (lf 48929945346057) (lf 819738699561877528) (lf 9076734941847163109446) (lf 48929945346057)) (node (lf 93696104730989123407855638) (lf 954858784151683102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 1098975076504469552) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041811574325428) (lf 1044942875622146068) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 864791194952532022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 7896161322331974303790) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 7674593206973476683784) (lf 1728667) (lf 1728667))) (node (node (lf 783705509597364358) (lf 3260741) (lf 1153051257985663012) (lf 783705509597364358)) (node (lf 8707709976289488486564) (lf 6641602564839673528336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12027736546106338197510) (lf 828747552714588168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990851) (lf 7231862344203410636812) (lf 1990851) (lf 1990851))) (node (node (lf 99516071190675) (lf 3449251) (lf 1153035865627951152) (lf 99516071190675)) (node (lf 3691421747) (lf 9297933715856727310360) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 972862741730230294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 8781478919489890746382) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 119309428007063) (lf 94562496643102) (lf 1071984268622544976) (lf 119309428007063)) (node (lf 105015642742935) (lf 963870381587218462) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 936857584546742342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852466233) (lf 9076861015148939018260) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1204363) (lf 1139544861982818492) (lf 6789194535126662774806) (lf 1204363)) (node (lf 532511) (lf 116553870237726) (lf 1108019664321953908) (lf 532511)) (node (lf 3825639449) (lf 1135023662652096542) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 1108015261108060268) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 9597722763) (lf 3375401) (lf 1044936279626022948) (lf 9597722763)) (node (lf 1333096279248781320) (lf 112163272900684) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 1564855) (lf 8265006136212335362102) (lf 1564855) (lf 1564855)) (node (lf 1135030266232471756) (lf 7969822176946659196936) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 3288473613) (lf 3244369) (lf 8781478932684030279718) (lf 3288473613)) (node (lf 97318524477583) (lf 9297969740255699828752) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638143185) (lf 936833944040112140) (lf 15638143185) (lf 15638143185)) (node (lf 1892455) (lf 1044936278015410188) (lf 1892455) (lf 1892455))) (node (node (lf 30238650327047) (lf 774708755769425936) (lf 9076689898154307928120) (lf 30238650327047)) (node (lf 93091568007182266614972436) (lf 7896125281440327368728) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510223377) (lf 1071946881670430756) (lf 6510223377) (lf 6510223377)) (node (lf 7986913395) (lf 9002686729286012026900) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9463472261) (lf 141304157438144) (lf 1044943975268007958) (lf 9463472261)) (node (lf 303139) (lf 918828892922937388) (lf 303139) (lf 303139)) (node (lf 499755) (lf 9298023798844391161900) (lf 499755) (lf 499755)) (node (lf 6510288921) (lf 5534689829625983565832) (lf 6510288921) (lf 6510288921))) (node (node (lf 81000834017446539126980612) (lf 3522863) (lf 7969885242734605287460) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 1153027620231119024) (lf 963875879145553984) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490641) (lf 1062977064535949320) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 114910844559497) (lf 3473755) (lf 1062977066549215270) (lf 114910844559497)) (node (lf 1450033) (lf 8265060158517142978576) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 127553751859214) (lf 1679437) (lf 1679437)) (node (lf 15638249700) (lf 140753058758668) (lf 15638249700) (lf 15638249700))) (node (node (lf 7896026202252887867526) (lf 1008885487811190800) (lf 1153055657374416952) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 864785690750451742) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1098969578946330662) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 7674638249566820237332) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 1153051257046138902) (lf 1543626759)) (node (lf 125905692565637) (lf 1008901984982138926) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466523) (lf 7527136368864564609070) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 6789140484234552836104) (lf 778323) (lf 778323))) (node (node (lf 43432789811215) (lf 3473723) (lf 8781623046772594769956) (lf 43432789811215)) (node (lf 130303739125925) (lf 774698303697960976) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115943859833552900) (lf 1008923970718318670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1044916486805815308) (lf 1892581) (lf 1892581))) (node (node (lf 14161436819) (lf 3375473) (lf 1153029268558086192) (lf 14161436819)) (node (lf 401425) (lf 83568118448152) (lf 401425) (lf 401425)) (node (lf 112713566560397) (lf 1071941933398343700) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 8781388847497343172622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972893717) (lf 918841536568459288) (lf 1099005865715728454) (lf 5972893717)) (node (lf 101717107957927) (lf 819754091852234782) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 891813891691561016) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 1044943975133790228) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7305658333200028598407) (lf 3440925) (lf 1153012775078117412) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 918839882200670272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980123837) (lf 9298122879135705120814) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 8781397851398063046664) (lf 6510321749) (lf 6510321749))) (node (node (lf 95667176464518) (lf 3211591) (lf 1153055656032239652) (lf 95667176464518)) (node (lf 8707709976289488437388) (lf 774698305979777040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575395639430) (lf 972862740790706184) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 1044925282898968588) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108257235077) (lf 3187075) (lf 9076770958549554233392) (lf 117108257235077)) (node (lf 12282405043) (lf 8264925054926368129048) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806791) (lf 1071941933532561430) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 9076734911060837531662) (lf 7449731119) (lf 7449731119))) (node (node (lf 119309428007049) (lf 107214061027358) (lf 9003074071839315427408) (lf 119309428007049)) (node (lf 9076653869361651925158) (lf 105558351282206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254355) (lf 1071965573368102982) (lf 65426915254355) (lf 65426915254355)) (node (lf 206715971371064) (lf 6493992586751244533782) (lf 206715971371064) (lf 206715971371064)))))) (node (node (node (node (node (lf 155659) (lf 14020088513050675216444) (lf 7969732112650693017622) (lf 155659)) (node (lf 972878684850651272) (lf 105557411520542) (lf 1071984269159415896) (lf 972878684850651272)) (node (lf 1515577) (lf 112155421147166) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 1071971070926241872) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 9739988966106397196292) (lf 3440927) (lf 7969786163542802956324) (lf 9739988966106397196292)) (node (lf 3825524773) (lf 954868679756505152) (lf 3825524773) (lf 3825524773)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 7305703361494888349704) (lf 8389369941) (lf 8389369941))) (node (node (lf 26939175854093) (lf 3375437) (lf 7969786164642314584102) (lf 26939175854093)) (node (lf 61026049777679) (lf 7084333429808762830864) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638077639) (lf 1107970729612066824) (lf 15638077639) (lf 15638077639)) (node (lf 15906709733) (lf 6494001588452941152268) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087250813074) (lf 3441021) (lf 140753059053616) (lf 954862087250813074)) (node (lf 8929043885775664726162) (lf 8264952076524132401176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100948774286038799349235726) (lf 792723704772952100) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976913) (lf 140753058775054) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 7158066364012550996100) (lf 17248936127) (lf 9076590800270807924758) (lf 7158066364012550996100)) (node (lf 6509813777) (lf 123151745048606) (lf 9076897092324469669996) (lf 6509813777)) (node (lf 466969) (lf 783720898397323308) (lf 466969) (lf 466969)) (node (lf 9076770979996205891734) (lf 7674476113383164837896) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13624500363) (lf 3375405) (lf 1153022670682914852) (lf 13624500363)) (node (lf 7181017131) (lf 1135019267223158860) (lf 7181017131) (lf 7181017131)) (node (lf 106115691389105) (lf 963870381587415094) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376054863) (lf 1153022668803866632) (lf 6376054863) (lf 6376054863))) (node (node (lf 44533509398537) (lf 3539285) (lf 1044942876830105638) (lf 44533509398537)) (node (lf 96218744414351) (lf 8264961079325340647440) (lf 96218744414351) (lf 96218744414351)) (node (lf 972891882010476680) (lf 1071941932861472780) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 6912794663) (lf 1044943974596919308) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546408279848181766) (lf 864770297587589136) (lf 1044953873154506808) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 1008889885857792024) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 140748495216676) (lf 15101206673) (lf 15101206673)) (node (lf 16577880275) (lf 7305649324896429572116) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 3227907) (lf 9076734915458884042774) (lf 11074117765)) (node (lf 1368227) (lf 1008900880973791267) (lf 1368227) (lf 1368227)) (node (lf 1007667) (lf 9298077842039919706156) (lf 1007667) (lf 1007667)) (node (lf 15101272279) (lf 8707529810309797806088) (lf 15101272279) (lf 15101272279))) (node (node (lf 112709673787525) (lf 3506485) (lf 9076689887159191650340) (lf 112709673787525)) (node (lf 59926672416781) (lf 684626310210977808) (lf 59926672416781) (lf 59926672416781)) (node (lf 680003) (lf 8265105220901695832128) (lf 680003) (lf 680003)) (node (lf 1013431976714764496) (lf 1153051256106614792) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 936845489248256136) (lf 3408225) (lf 9076861025044543668262) (lf 936845489248256136)) (node (lf 4362477615) (lf 8265096187314162008080) (lf 4362477615) (lf 4362477615)) (node (lf 44535388872717) (lf 698140415546802196) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 6051207674188580175886) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 89620398456856) (lf 1153035866970128452) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 1008900880973791262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 882802294390292528) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 7674674278363839266836) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4765048839) (lf 3195149) (lf 6494001601647080685604) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575917) (lf 7822338317239982850094) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 8707601867903835865096) (lf 1810643) (lf 1810643))) (node (node (lf 43433863667727) (lf 3440961) (lf 1071984265669754916) (lf 43433863667727)) (node (lf 103915728511117) (lf 918813493921300496) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295801989) (lf 698134917183275016) (lf 14295801989) (lf 14295801989)) (node (lf 1925351) (lf 7674521151578461880332) (lf 1925351) (lf 1925351))) (node (node (lf 3556974613) (lf 3506545) (lf 8781541988576371720240) (lf 3556974613)) (node (lf 106114751766673) (lf 6420241640352802766872) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306960629957) (lf 738672810515529750) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 6789149494732342476814) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5973155865) (lf 1008895936929988632) (lf 1044953874765119568) (lf 5973155865)) (node (lf 135802505339063) (lf 963869282075574302) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771093) (lf 1071957876786708536) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 8781587009179482718228) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 141304224719037) (lf 9002749780780306956310) (lf 1204357)) (node (lf 761869) (lf 112161125400606) (lf 9003074076237361938520) (lf 761869)) (node (lf 3825655861) (lf 1135019264605519902) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 129757942603884) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 84122371432581) (lf 3244321) (lf 9002803831672416895012) (lf 84122371432581)) (node (lf 3825524745) (lf 1008913531800387648) (lf 3825524745) (lf 3825524745)) (node (lf 4228309039) (lf 1008905279020580916) (lf 4228309039) (lf 4228309039)) (node (lf 1024093) (lf 8707655911099364409352) (lf 1024093) (lf 1024093))) (node (node (lf 44531361898505) (lf 3539277) (lf 9002803832771928522790) (lf 44531361898505)) (node (lf 91277957943850287122169870) (lf 8264925050528321617936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15637995657) (lf 698140415009931276) (lf 15637995657) (lf 15637995657)) (node (lf 16443613413) (lf 7231916387398939181068) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3383707) (lf 9076870037741356564528) (lf 1237015)) (node (lf 64324987412517) (lf 7527136356769936703512) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412365) (lf 891802896575283236) (lf 53331750412365) (lf 53331750412365)) (node (lf 202317522370640) (lf 1153055654555844622) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 2483101701) (lf 140753998954686) (lf 7969822184643240591382) (lf 2483101701)) (node (lf 794649) (lf 138549404860446) (lf 794649) (lf 794649)) (node (lf 106115288703129) (lf 7527082324569524437036) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348821) (lf 6124958618387998687240) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 5167489035) (lf 3506477) (lf 1044942876695887908) (lf 5167489035)) (node (lf 11745468587) (lf 123151745400899) (lf 11745468587) (lf 11745468587)) (node (lf 141300197728441) (lf 9298167919530025418806) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843423) (lf 8707800026287440527368) (lf 1843423) (lf 1843423))) (node (node (lf 114908697059469) (lf 3490135) (lf 1044949473899970598) (lf 114908697059469)) (node (lf 131403384938639) (lf 7822284257551779889168) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874766004360) (lf 738675560569667598) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15638257831) (lf 1153035863212032012) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879239) (lf 918841536031588368) (lf 1071984267011932216) (lf 118207768879239)) (node (lf 103916265447573) (lf 9298113859841822457880) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 882796796832153638) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 8707601874500905631764) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 9076770944255903072278) (lf 13221798021)) (node (lf 3557138469) (lf 1135001675037114412) (lf 3557138469) (lf 3557138469)) (node (lf 1548467) (lf 8265096202707324796972) (lf 1548467) (lf 1548467)) (node (lf 123709622493337) (lf 7674521149379438624776) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 918813498284261508) (lf 3424567) (lf 8707800041680603316260) (lf 918813498284261508)) (node (lf 90673421184014633310388236) (lf 7084234350616960499728) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1728707) (lf 963882476215320652) (lf 1728707) (lf 1728707)) (node (lf 1153045214430691536) (lf 7231763265011608305676) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 3422740499) (lf 3514795) (lf 7969822198936891752496) (lf 3422740499)) (node (lf 4362477613) (lf 9298167898639304491024) (lf 4362477613) (lf 4362477613)) (node (lf 100344237589254090412032012) (lf 828747553519894548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501035) (lf 6789140487533087719438) (lf 8389501035) (lf 8389501035))) (node (node (lf 3825410071) (lf 878296495538143256) (lf 1108013064836268100) (lf 3825410071)) (node (lf 65424633159703) (lf 864786790262095902) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 127555161251888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513849524) (lf 8781478922788425629716) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13355786375) (lf 3244303) (lf 7674593222366639472676) (lf 13355786375)) (node (lf 6912598055) (lf 1008913530995081268) (lf 6912598055) (lf 6912598055)) (node (lf 499765) (lf 963865983540903982) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 6494001586253917896712) (lf 1827019) (lf 1827019))) (node (node (lf 81605370723245044590043142) (lf 3178821) (lf 8781713118765142343716) (lf 81605370723245044590043142)) (node (lf 130303739076749) (lf 1008885487810887696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630279) (lf 738675560167014408) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 6125057699778824273932) (lf 1990891) (lf 1990891))) (node (node (lf 5704425477) (lf 3375481) (lf 8781587024572645507120) (lf 5704425477)) (node (lf 105564995960976) (lf 7822194189957278826520) (lf 105564995960976) (lf 105564995960976)) (node (lf 8707854109071898132676) (lf 882790749182656534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 9002803819577788989454) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 119307280507029) (lf 1134990677303123992) (lf 9076770976141740277840) (lf 119307280507029)) (node (lf 100617327796375) (lf 918834384642424862) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 127556503429188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913369) (lf 1099005862360285204) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1204359) (lf 1153060609204256956) (lf 1044926383081701398) (lf 1204359)) (node (lf 10551960982613777367054) (lf 5235040286) (lf 1108015266275442796) (lf 10551960982613777367054)) (node (lf 3825655833) (lf 138546787237918) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 17181769883) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 684626317392527492) (lf 3211559) (lf 7305739405685070168100) (lf 684626317392527492)) (node (lf 3825606665) (lf 112155421147171) (lf 3825606665) (lf 3825606665)) (node (lf 12953575599) (lf 9298167918430513791028) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 1153018270757289992) (lf 14832804045) (lf 14832804045))) (node (node (lf 1140957193) (lf 3490127) (lf 7969822193439333613606) (lf 1140957193)) (node (lf 97318524510351) (lf 7822230214356251344912) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638143173) (lf 828747552983023628) (lf 15638143173) (lf 15638143173)) (node (lf 16443547813) (lf 8707655913298387664908) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 89619861585936) (lf 1044942878038065208) (lf 47832447000599)) (node (lf 93089501971846011145191444) (lf 8265006119719660945432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436465169) (lf 127554355945508) (lf 5436465169) (lf 5436465169)) (node (lf 202317522141232) (lf 7674521155976508391444) (lf 202317522141232) (lf 202317522141232)))) (node (node (node (lf 4630618117) (lf 17249050817) (lf 1153022669743390742) (lf 4630618117)) (node (lf 6509764625) (lf 878297596391964716) (lf 6509764625) (lf 6509764625)) (node (lf 105565532881048) (lf 8264961094718503436332) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973401625) (lf 9002650693891923230728) (lf 5973401625) (lf 5973401625))) (node (node (lf 3020005381) (lf 3440943) (lf 9076680879959936892964) (lf 3020005381)) (node (lf 15772016811) (lf 1135023665269669972) (lf 15772016811) (lf 15772016811)) (node (lf 9445602264933595545776) (lf 8265060184905422045248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510288977) (lf 8707836055084459556872) (lf 6510288977) (lf 6510288977))) (node (node (lf 97316510998665) (lf 3359067) (lf 8707836071577133973542) (lf 97316510998665)) (node (lf 8781505959783715651726) (lf 918813494055895056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 882790748645785614) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 9076770938758344933388) (lf 16577781959) (lf 16577781959))) (node (node (lf 819738705199775878) (lf 963877532305375248) (lf 9003074058645175894072) (lf 819738705199775878)) (node (lf 134702591025301) (lf 783720896249823262) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 127554490163238) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1044926382947483668) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1108013061749260310) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 95668451000366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564843) (lf 9297969756748374245422) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 1153003977105915912) (lf 778333) (lf 778333))) (node (node (lf 918828891648401540) (lf 3359035) (lf 1153035864822644772) (lf 918828891648401540)) (node (lf 97318390292621) (lf 7895891089861657165840) (lf 97318390292621) (lf 97318390292621)) (node (lf 11953868503918561476612) (lf 9298167931624653324364) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 843811) (lf 6124985642184786214924) (lf 843811) (lf 843811))) (node (node (lf 14161191059) (lf 3309923) (lf 1153022671488221232) (lf 14161191059)) (node (lf 3288702993) (lf 819738698689265688) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114897932) (lf 972862741596012564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 7969732108252646506510) (lf 8389500973) (lf 8389500973))) (node (node (lf 48932092846103) (lf 864780748853870616) (lf 1044953874094030918) (lf 48932092846103)) (node (lf 93696104703966975552176150) (lf 963865983540641822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771155) (lf 1107982275759226928) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 3162391) (lf 8781397866791225835556) (lf 11208417415)) (node (lf 100617059360903) (lf 1008906378532118582) (lf 100617059360903) (lf 100617059360903)) (node (lf 1024061) (lf 8265096203806836424750) (lf 1024061) (lf 1024061)) (node (lf 1663131) (lf 7969741112153366380552) (lf 1663131) (lf 1663131))) (node (node (lf 79174434898054) (lf 3293509) (lf 9003083054849314373668) (lf 79174434898054)) (node (lf 8707655931444491223180) (lf 6715389541134645952528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027736550504384708614) (lf 882790748243132424) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 7305649320498383061004) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 3473785) (lf 1044953872617635888) (lf 117108257235091)) (node (lf 7717953587) (lf 7084333434206809341976) (lf 7717953587) (lf 7717953587)) (node (lf 8707854107422429315212) (lf 127553751924758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 9002839848374808018958) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 107213926793246) (lf 1099005866386817104) (lf 101715094446217)) (node (lf 135802505322663) (lf 1008906378532012062) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834291348) (lf 127556637646918) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716105818168) (lf 1153051256911921172) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1335435) (lf 17249001711) (lf 7305703369191469744150) (lf 1335435)) (node (lf 794655) (lf 116561319460894) (lf 140753864818804) (lf 794655)) (node (lf 466997) (lf 1008923970718318622) (lf 466997) (lf 466997)) (node (lf 135804116066455) (lf 140753327317100) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11476770955) (lf 3408169) (lf 8707691955289546227748) (lf 11476770955)) (node (lf 1333096279248764936) (lf 954875284275494988) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 1564847) (lf 9298023804341949300790) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 1044936277746974728) (lf 1826911) (lf 1826911))) (node (node (lf 5435957261) (lf 3342673) (lf 9002839861568947552294) (lf 5435957261)) (node (lf 131403519221927) (lf 7084369458605781860368) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564335753) (lf 936825696562053132) (lf 14564335753) (lf 14564335753)) (node (lf 7449927751) (lf 7969876222341210996748) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447049751) (lf 878296495001272336) (lf 1044949475107930168) (lf 47832447049751)) (node (lf 93091568025198314593222676) (lf 8265060162915189489688) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396644407632502292496) (lf 1071946879522947108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7852679251) (lf 6125057704176870785044) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 9002902903167637831702) (lf 10000343173)) (node (lf 319523) (lf 918841537910636588) (lf 319523) (lf 319523)) (node (lf 516147) (lf 918828887218683948) (lf 516147) (lf 516147)) (node (lf 12691792317210438565912) (lf 6493920521460625080328) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 95117487743115) (lf 3375413) (lf 1044943976207532068) (lf 95117487743115)) (node (lf 26941055131685) (lf 1135024766928781398) (lf 26941055131685) (lf 26941055131685)) (node (lf 1153027620096901296) (lf 1008911876090347584) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709890961617) (lf 1099005861554978824) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 792713258540826760) (lf 3490139) (lf 1071984265803972646) (lf 792713258540826760)) (node (lf 3288719405) (lf 9298077826646756917264) (lf 3288719405) (lf 3288719405)) (node (lf 44535388921925) (lf 1062934733740933134) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 9003074034455920082956) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386017198214) (lf 1008913528579162128) (lf 1044943978355015748) (lf 963870386017198214)) (node (lf 6936804533563976614036) (lf 918828887084204062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 1107976778201088038) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576213) (lf 7969786154746709934100) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 9003083047152732979222) (lf 2617368583)) (node (lf 810742502000967812) (lf 1008901980485607470) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1400987) (lf 864786791201767470) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 7231862342004387381256) (lf 778315) (lf 778315))) (node (node (lf 43433863553039) (lf 3522875) (lf 9002983975657512042532) (lf 43433863553039)) (node (lf 130303739125901) (lf 783705503086919696) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295867589) (lf 1135030259721961550) (lf 14295867589) (lf 14295867589)) (node (lf 1925349) (lf 8707529812508821061644) (lf 1925349) (lf 1925349))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7674737344151785357360) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 954846689523646488) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871693) (lf 1098963531162615828) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 9002749776382260445198) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759285257) (lf 954852741401444376) (lf 1108013064970485830) (lf 31337759285257)) (node (lf 101717107957911) (lf 864790088797028382) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319253) (lf 936849887965347896) (lf 134704470319253) (lf 134704470319253)) (node (lf 13798700558169410289718) (lf 9002902902068126203924) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1122313) (lf 3490077) (lf 6789194542823244169252) (lf 1122313)) (node (lf 1035923583015338118) (lf 918841539252813888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12685058221) (lf 9298167915131978907694) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 9002758780282980319240) (lf 6510321741) (lf 6510321741))) (node (node (lf 95667109314694) (lf 3227975) (lf 6789194543922755797030) (lf 95667109314694)) (node (lf 1433647) (lf 7822194185559232315408) (lf 1433647) (lf 1433647)) (node (lf 14027382981) (lf 127553751810056) (lf 14027382981) (lf 14027382981)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136316053) (lf 3219847) (lf 1062977067220303920) (lf 117110136316053)) (node (lf 12148170899) (lf 9297942723055982067736) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 1098963531296833558) (lf 44535523106831) (lf 44535523106831)) (node (lf 61030076637231) (lf 1153035863346249742) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 828746454143238280) (lf 98966985670686) (lf 9076861048134287851600) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 954868679756480542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 972891876976427088) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 6789140491931134230550) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050138345532) (lf 1044925283570057238) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 105564055535646) (lf 1099005866923688024) (lf 1269907)) (node (lf 35737953558581) (lf 954875276826345502) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 127557845606488) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 84122371432583) (lf 3473695) (lf 1044931881579446308) (lf 84122371432583)) (node (lf 2617548809) (lf 1008911876090232867) (lf 2617548809) (lf 2617548809)) (node (lf 4362592311) (lf 9298023803242437673012) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 7674638242969750470664) (lf 761941) (lf 761941))) (node (node (lf 44531361898509) (lf 3391821) (lf 1044931881713664038) (lf 44531361898509)) (node (lf 91276186993368266130636814) (lf 783705505234534416) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027382921) (lf 140747891343368) (lf 14027382921) (lf 14027382921)) (node (lf 16443580645) (lf 7231871351402665394188) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230218758660702340) (lf 3473789) (lf 9003074054247129382960) (lf 7822230218758660702340)) (node (lf 1482805) (lf 7084369463003828371480) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 828752501791981604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976881) (lf 9076861011850404134926) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 1089541) (lf 16577847487) (lf 1153018271696814102) (lf 1089541)) (node (lf 6510092319) (lf 123156241842206) (lf 1153055660864077932) (lf 6510092319)) (node (lf 106115288719541) (lf 7822203208151649861676) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 1044912088490803208) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 7305793448880598712356) (lf 7453250302387237781643)) (node (lf 3154468875) (lf 1135019269370642508) (lf 3154468875) (lf 3154468875)) (node (lf 141300197744825) (lf 1008906378532208694) (lf 141300197744825) (lf 141300197744825)) (node (lf 6376054815) (lf 7969876220142187741192) (lf 6376054815) (lf 6376054815))) (node (node (lf 5436219409) (lf 3359063) (lf 8781532975879558823974) (lf 5436219409)) (node (lf 131403384971431) (lf 9297978747454954586128) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476048404616) (lf 1107970729880502284) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040927463) (lf 7969930265536739541004) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834835) (lf 864780748316999696) (lf 8707836081472738623544) (lf 100615582834835)) (node (lf 134702322573477) (lf 1134990677303214104) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734800) (lf 792724804284579878) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880243) (lf 7674584206371291693076) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 3260675) (lf 1153035863883120662) (lf 13221601413)) (node (lf 1400995) (lf 1008900885470511148) (lf 1400995) (lf 1400995)) (node (lf 1007659) (lf 1008900880974069804) (lf 1007659) (lf 1007659)) (node (lf 123709622509721) (lf 8781316786604770230280) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 112711552868493) (lf 3522869) (lf 1153030367264423972) (lf 112711552868493)) (node (lf 59926403915789) (lf 6346364587667236257808) (lf 59926403915789) (lf 59926403915789)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 1153052355618258952) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 936845489248239752) (lf 3440993) (lf 1153051258119880742) (lf 936845489248239752)) (node (lf 3288719377) (lf 9298113855443775946768) (lf 3288719377) (lf 3288719377)) (node (lf 59928820162573) (lf 738675560972320788) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 1153003977508569102) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301653) (lf 83567380250648) (lf 1044953873959813188) (lf 31337759301653)) (node (lf 9002857885867424645268) (lf 1135001672419213342) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 891809493645049904) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 7969822183543728963604) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 6789149506826970382372) (lf 9597689991)) (node (lf 1368103) (lf 963877534721294388) (lf 1368103) (lf 1368103)) (node (lf 532541) (lf 8265060175009817395246) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 8781388844198808289288) (lf 1810635) (lf 1810635))) (node (node (lf 81604190059559036492267526) (lf 3473729) (lf 1099005863434027044) (lf 81604190059559036492267526)) (node (lf 130304812916909) (lf 79170071937040) (lf 130304812916909) (lf 130304812916909)) (node (lf 125908377247941) (lf 698136016694919176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 7969669056758351577100) (lf 1990887) (lf 1990887))) (node (node (lf 5704458261) (lf 3539313) (lf 9076689893756261417008) (lf 5704458261)) (node (lf 864788446912544912) (lf 7084324427007554584600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793800333) (lf 747682760361295894) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 1044926382544830478) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48932092846089) (lf 1008889885857701912) (lf 8707836094666878156880) (lf 48932092846089)) (node (lf 101717107859607) (lf 1008905279020367902) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1098979474550980664) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 9002947938064399990804) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 141304224653533) (lf 9076536757075279380502) (lf 1335429)) (node (lf 1279072875734794252) (lf 112155286855710) (lf 9076861052532334362712) (lf 1279072875734794252)) (node (lf 4362543159) (lf 116553870327838) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 130857454231662) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 9731907717) (lf 3277089) (lf 9076590807967389319204) (lf 9731907717)) (node (lf 3825606693) (lf 1135012670153392192) (lf 3825606693) (lf 3825606693)) (node (lf 4228309023) (lf 7896161325630509187124) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 8781442887394336833544) (lf 15101305045) (lf 15101305045))) (node (node (lf 3288473615) (lf 3359055) (lf 9076590809066900946982) (lf 3288473615)) (node (lf 91277957943850287122137102) (lf 9297942718657935556624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564335813) (lf 738675560435449868) (lf 14564335813) (lf 14564335813)) (node (lf 15906676933) (lf 7674638245168773726220) (lf 15906676933) (lf 15906676933))) (node (node (lf 17044108140563) (lf 734170311808974864) (lf 1153055656837546032) (lf 17044108140563)) (node (lf 31339638464533) (lf 864774696573861912) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465229) (lf 936838892849070116) (lf 5436465229) (lf 5436465229)) (node (lf 202317522370608) (lf 6051207677487115059220) (lf 202317522370608) (lf 202317522370608)))) (node (node (node (lf 4630585349) (lf 140753462083774) (lf 1044936278686498838) (lf 4630585349)) (node (lf 532497) (lf 138546787147806) (lf 532497) (lf 532497)) (node (lf 105565532897460) (lf 7896017206044386557996) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401685) (lf 6493893499862860808200) (lf 5973401685) (lf 5973401685))) (node (node (lf 3020038157) (lf 3522861) (lf 8707745998485074772004) (lf 3020038157)) (node (lf 11611234443) (lf 123158389325902) (lf 11611234443) (lf 11611234443)) (node (lf 141300197728433) (lf 918839882334961728) (lf 141300197728433) (lf 141300197728433)) (node (lf 1827031) (lf 8781587002582412951560) (lf 1827031) (lf 1827031))) (node (node (lf 97316511015049) (lf 3178841) (lf 8781587019075087368230) (lf 97316511015049)) (node (lf 7010555477762724118670) (lf 7896071233846752313360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1044953870201716748) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 79170072240144) (lf 1099005864776204344) (lf 118209782161559)) (node (lf 134702859493557) (lf 8265105198911463276568) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 891803996086911014) (lf 16309199059) (lf 16309199059)) (node (lf 7852679221) (lf 8781388850795878055956) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 1153040261929697302) (lf 7231862348606289805445)) (node (lf 6778363941) (lf 1135014320024813612) (lf 6778363941) (lf 6778363941)) (node (lf 1548459) (lf 8265105209906579554348) (lf 1548459) (lf 1548459)) (node (lf 14564368537) (lf 7969669054559328321544) (lf 14564368537) (lf 14564368537))) (node (node (lf 7527046280383705464964) (lf 3473719) (lf 8781587017975575740452) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 7526956208386795044880) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1613893) (lf 1135019264605536332) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1044913188270882828) (lf 843877) (lf 843877))) (node (node (lf 5570224147) (lf 3539297) (lf 1044936280431329328) (lf 5570224147)) (node (lf 3288702993) (lf 774702701744472088) (lf 3288702993) (lf 3288702993)) (node (lf 100344827885064449117683724) (lf 882790749048438804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742765) (lf 7231862345302922264590) (lf 7315742765) (lf 7315742765))) (node (node (lf 5972893719) (lf 810737553325326360) (lf 9076861041537218084932) (lf 5972893719)) (node (lf 93694038668630720082395158) (lf 918829986595848222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 1062946279485440048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 7305793440084505690132) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10134610055) (lf 3260687) (lf 7969741127546529169444) (lf 10134610055)) (node (lf 3691307015) (lf 1135006073083625524) (lf 3691307015) (lf 3691307015)) (node (lf 8389107765) (lf 1008901980485697582) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 6789149491433807593480) (lf 1826971) (lf 1826971))) (node (node (lf 96216999387275) (lf 3195205) (lf 9003074047650059616292) (lf 96216999387275)) (node (lf 130304812884109) (lf 1134986279256309776) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736550504854511682) (lf 747682759421771784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925315) (lf 6493992581253686394892) (lf 1925315) (lf 1925315))) (node (node (lf 5704687637) (lf 3408249) (lf 9002947953457562779696) (lf 5704687637)) (node (lf 105564995944592) (lf 7895981166252251250712) (lf 105564995944592) (lf 105564995944592)) (node (lf 8117504253868195217548) (lf 891797948437413910) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 1153018271159943182) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462601) (lf 1135014318682636312) (lf 1153040265822011472) (lf 101715094462601)) (node (lf 135801968418983) (lf 100060793061406) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 1062957274601717828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913337) (lf 140753058824212) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1335431) (lf 1153060609204125884) (lf 8707610882799672016918) (lf 1335431)) (node (lf 253977) (lf 13086867486) (lf 140753327947884) (lf 253977)) (node (lf 4362543157) (lf 963886874261880862) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415303) (lf 1071986464089030764) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1138699) (lf 3309863) (lf 7674674287159932289060) (lf 1138699)) (node (lf 1333096279248781348) (lf 112161125417036) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1581247) (lf 7527136373262611120182) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 7231952413996934955016) (lf 16980353237) (lf 16980353237))) (node (node (lf 26939175837705) (lf 3539279) (lf 1044936279760240678) (lf 26939175837705)) (node (lf 131403519221931) (lf 7896017190651223769104) (lf 131403519221931) (lf 131403519221931)) (node (lf 14564237449) (lf 882790748511567884) (lf 14564237449) (lf 14564237449)) (node (lf 15369543845) (lf 9002803818478277361676) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650327059) (lf 79169333739536) (lf 7969885253729721565240) (lf 30238650327059)) (node (lf 93091568025198314593337380) (lf 9298023787849274884120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 1062939682415673380) (lf 6510223437) (lf 6510223437)) (node (lf 202317387923504) (lf 7969669061156398088212) (lf 202317387923504) (lf 202317387923504)))) (node (node (node (lf 4630683653) (lf 17248821441) (lf 1153029266813255702) (lf 4630683653)) (node (lf 6510092305) (lf 810742501865848876) (lf 6510092305) (lf 6510092305)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 6510288981) (lf 9076437670186895654920) (lf 6510288981) (lf 6510288981))) (node (node (lf 5167489029) (lf 3457327) (lf 1153029267752779812) (lf 5167489029)) (node (lf 15771984011) (lf 1135023667417153620) (lf 15771984011) (lf 15771984011)) (node (lf 1153027620231151800) (lf 9298077853035035983936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 8781623031379431981064) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114908697043081) (lf 3391835) (lf 9002983976757023670310) (lf 114908697043081)) (node (lf 8781505959783715618958) (lf 7822338300747308433424) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772246155) (lf 891797947900542990) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 1062977064804384780) (lf 16577781927) (lf 16577781927))) (node (node (lf 963853893275631750) (lf 1008885487810928656) (lf 9076861034940148318264) (lf 963853893275631750)) (node (lf 103915996881045) (lf 810742494416699422) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 1062940781927301158) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 8707610881700160389140) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 140753058840598) (lf 2617319431)) (node (lf 99517413499013) (lf 107214061289518) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564827) (lf 7896026214343152943150) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939))) (node (node (lf 1171471) (lf 3391803) (lf 1044953871812329508) (lf 1171471)) (node (lf 130304007577771) (lf 8264825971336519286800) (lf 130304007577771) (lf 130304007577771)) (node (lf 11953940561512599404548) (lf 963886874261880910) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942115) (lf 7231790286609372577804) (lf 942115) (lf 942115))) (node (node (lf 12013723795) (lf 3342691) (lf 7674728336952530599984) (lf 12013723795)) (node (lf 4362477585) (lf 864774695634059288) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323595) (lf 127553751908372) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 1044925283033186318) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677893641) (lf 864774695835664408) (lf 9002983994349209714758) (lf 1677893641)) (node (lf 93696104730989123407757334) (lf 1008901980485435422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530389) (lf 140749300785200) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896983) (lf 9076680871163843870740) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13355901063) (lf 3277079) (lf 9002758795676143108132) (lf 13355901063)) (node (lf 127005875364007) (lf 1008913531129298998) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559221) (lf 9298113871936450363438) (lf 12953559221) (lf 12953559221)) (node (lf 999920077649821850) (lf 1044926382142177288) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 783705509597364358) (lf 3342661) (lf 1153052357497307172) (lf 783705509597364358)) (node (lf 8707709976289488486540) (lf 7084324422609508073488) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503909063) (lf 891797947497889800) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 7674584201973245181964) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283283) (lf 3506553) (lf 8707836077074692112432) (lf 117110136283283)) (node (lf 3691405331) (lf 783709903281045528) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898083468) (lf 127553416159254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960495) (lf 1153022669206519822) (lf 7449960495) (lf 7449960495))) (node (node (lf 119307280490633) (lf 95668450738206) (lf 1108013065641574480) (lf 119307280490633)) (node (lf 135801968320663) (lf 1135007169977434142) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 127556637384774) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 1153055654958497812) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1597579) (lf 17249001695) (lf 7969786155846221561878) (lf 1597579)) (node (lf 4362330137) (lf 117658683621406) (lf 140753999036534) (lf 4362330137)) (node (lf 3825639449) (lf 1135024762163740702) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 140753461272686) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13624254603) (lf 3424553) (lf 8781478931584518651940) (lf 13624254603)) (node (lf 1400875) (lf 963882483530252364) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 918834384776822838) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 8707691939896383438856) (lf 6510338135) (lf 6510338135))) (node (node (lf 44533509398541) (lf 3375445) (lf 9076626837863919976486) (lf 44533509398541)) (node (lf 105015240155279) (lf 7527091316375616405520) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638077577) (lf 972862741059141644) (lf 15638077577) (lf 15638077577)) (node (lf 7449927719) (lf 1044942875085275148) (lf 7449927719) (lf 7449927719))) (node (node (lf 84022336846697872777953286) (lf 783715955024183312) (lf 8781587028970692018232) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 9298077831044803428376) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 1098968479434702884) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 6493992585651732906004) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1153030366324899862) (lf 11074084997)) (node (lf 352291) (lf 94568939372588) (lf 352291) (lf 352291)) (node (lf 516139) (lf 7822338316140471222316) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 6789068426640514777096) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 112709673787531) (lf 3391797) (lf 8707755005684329529380) (lf 112709673787531)) (node (lf 24741897609229) (lf 1135030262339436640) (lf 24741897609229) (lf 24741897609229)) (node (lf 565315) (lf 1135012667535769664) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 140753058725896) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 936828446616682632) (lf 3539291) (lf 1099005863568244774) (lf 936828446616682632)) (node (lf 35737416622125) (lf 963849490866487312) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 1071941932995690510) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 9076861010750892507148) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870385950048390) (lf 1134996725959720976) (lf 7969930296323065118788) (lf 963870385950048390)) (node (lf 9002857885867424759972) (lf 94563234840606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 140748629696550) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576181) (lf 1044931880505704468) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764852231) (lf 3260681) (lf 1153052356557783062) (lf 4764852231)) (node (lf 1026919682631049378) (lf 1008913530592428078) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 855787295240175770) (lf 8265006131814288850990) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007691) (lf 7674584199774221926408) (lf 1007691) (lf 1007691))) (node (node (lf 25840603750411) (lf 3350935) (lf 9076770951952484466724) (lf 25840603750411)) (node (lf 103915728511141) (lf 810727101253795856) (lf 103915728511141) (lf 103915728511141)) (node (lf 15369609413) (lf 8265105231896812109908) (lf 15369609413) (lf 15369609413)) (node (lf 1990885) (lf 9002677717688710758412) (lf 1990885) (lf 1990885))) (node (node (lf 1220629) (lf 3441009) (lf 7969885249331675054128) (lf 1220629)) (node (lf 106114751783085) (lf 963853888912605208) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 1098959681194197012) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 9076536752677232869390) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48929945329673) (lf 954846689523949592) (lf 140753059233862) (lf 48929945329673)) (node (lf 135802102669491) (lf 918833285130780702) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510599237781) (lf 972878684984377400) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880279) (lf 7969930269934786052116) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1140924423) (lf 3522845) (lf 7231916400593078714404) (lf 1140924423)) (node (lf 1035927981061849222) (lf 105564055650368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16980091061) (lf 7084369478396991160372) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 1153012773199069192) (lf 8389402717) (lf 8389402717))) (node (node (lf 1187857) (lf 3260743) (lf 7231916401692590342182) (lf 1187857)) (node (lf 26941189316623) (lf 7895981161854204739600) (lf 26941189316623) (lf 26941189316623)) (node (lf 15637995717) (lf 1062934733338279944) (lf 15637995717) (lf 15637995717)) (node (lf 7315693605) (lf 8781388846397831544844) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136283269) (lf 3375485) (lf 1071984266475061296) (lf 117110136283269)) (node (lf 16308936883) (lf 7084360455804573614104) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806735) (lf 140747891458070) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943791) (lf 1044953870335934478) (lf 16040943791) (lf 16040943791))) (node (node (lf 972861642219094152) (lf 98960543219742) (lf 1153051260938453072) (lf 972861642219094152)) (node (lf 9076626847213796245654) (lf 963875879145439262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317923927) (lf 127557308735568) (lf 65427317923927) (lf 65427317923927)) (node (lf 2072701) (lf 7231862349700968775702) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p41625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c4ae895f109a213c4c089710ff64c942128b8a9f23263446a48918e1a202c3b584fb25fe1e843b687ad0e961dd47c8844f08b20ab416d87830dce1c9c39987c90f9617941de9303264e4cac7e942558476224412a532b880a20dc213932b045a4c64656532b8c564c749925327880a18ac7e988370ff625bc116884d18fa26049925303a60610143159326a653122425153278ff625bc4b8884d109e26044af93250f1e0d245be53258d1a2002991c9850fee4c864278970a63f11a4401531d9302213498dc96f0ff54c661a48269220d4c5e33f8800a62b12fc26b44ef898213ba989c97b11f14c4610e8b50a5ff19a433a856e9f2313ec41287a10e1a202c3b68f910e1a0bac22f87a3074e1f2a7c8c2f108fa11e47e987d290071ff44014f0f822a048c0908f0e8bab075c0e581e11f2115ae562821b159913ee41187a10e1a202c3b5876d018e0ba406482ed0aba03042b582dd05de13ec33b92ff0baa1f2227dc825040e13ec37386f30dea009439d931300d6019c9885313a62601e429353138a4e01cc988c32f0f0520063fe8800a61f355c0eb81c319fa01a46ba530da61633ac0e18ce8a617075c0e58d44a60f1ff4237880289f7116c3e487cb0bca0ef427d93038c9a45d6216883a89f713ec2138fd38c9620ea27dc2071fa613ec37486eb0f021c9c398802501f245d40348526a2eb37346ff8d571b6a35d469d812703860bfc56444fb8e7645d437b8017012a149c32084faa2eb006426480950a4d3f4e12287330dee006413f47a18e1a202c3b5876d104620943d0820708a219a433986750d8a15bc41d82e9019212cc7e987cb0fa61b9c2f6818103ea3f8639d852c9fa7114425986730cd249c41da85ed0f921b9c39d86690ce617b47038dff0d6a37b49848d568f432094411870d10161db43b58fd305d215742b582dd05de1b1433b845f10761e8425983a30f953f4e41288230e1a202c3b5876d26061b9c37a87a3260e1a4434a883b0fa611e4924845f05ae0b6c2599271076a109c39d827b1fa644cc8ba828321ad3f4e7e986b51e52082c7f04fd39e3e4c247da8fab05063efa78fcfd304163c7a984c1db0b8e2eaa983c82510461b1441d8479260b1e0c156845ea607202c38687c90f961a5423e86c50ade20ec33885ed076a0ea4259930185ae117a2ecc80b0e1a15642b288230cee1e842ec87c8a5ff1e8433b52fd855a028407952fb8f8a205a06ac15103050346068800b01a94be634a84dd0add4bde35787e710594bd63e087bd0ded4bc6239875b100d196624b86ad106e20b4397847b0d26206439f818a8aab1ab4978454f8a9e19642aa52f38d121d4c91d52f1906e4bbe24b882ea5db4a3444252eb845208bc5ca52e98d3220620c5c81710321e7c38686f6830b0614006818a897b090c01f87150766098a25dc4bd089612ea421c00710862102972c07725c94b9e1af9272a5cb132430e873509f54b5e30e92d6a5c7127441852e19266217a96fc24507ce09fa96ec49b10554b6e2f28652a5b30914396827ca5af0fdc96152d58e0e1cea969c79f25a30fac3f552cf8706117a966c37b07f547de8ce91e50fe247da965c01b036d4b260a881baa58f131c121804d00494b16387856509d534fe69f8676a5871e7c3f552c182a6117a053c209014d0c6618c831308bd24ce4ac8932a57f028c07a52bd8e621ce419847d1874e1c543d187d0a5771a343408c50a5731a8c3548c46a56f006c0df52b590a2221a959c90f12fd4ac639b827ea55f091414052ad82ae06d2955c15103694aa62cf86c4a54f05d40bd8024a54b1bb43e552a38d2a17b2950c735253f132427d529d89921ce427d529b848a1ce414052998d22167c2b752978e960b2a94ac8f110cf25a4433490f931a243a463c79f0f91215642a88c6a52725f447749278e7209fa489c98d124d21464288912914f260c4535291a46e2512947c8d10c2524b64a6892ca51b213c49548d1925a2534468489191ea2504448528b88f249a2944c8ef12fa24c2943c8c112e621ea916c6d9245a23b2942c20901e94a0e3d9846f10094a061269086a4ff1cfc3b6527d918225cc4c2527b855a0cc293cc853131149de4c08755109a25743cb5275a49a1d544c3879312c321444b0524d88e24932939c479096549862369260a4e310b4918526f8806116419c526d848e092422f526b82ae0092934c2ad05ed499e2408769103525463fe8950a4cb07fc1d08202a4c701bc07a485790ae23241e952618ffa1a343d98804a4bf121c9224879930621e292ed2330945496e3ea92598eea20c245fc983117d495e26584cd0ced495631785ab0b9d494e064825705f149461cf9248a47348e43cb524f8eaa0b3a926c68d0eaa201a925c37b24930ab423e845ea48f1ff420c87b30946200c919d23711c519563fe84730eaa1e4c4ad895d10ae21344878981100e1954919524586e60f4a4a8c68d1009224e0be820481f725ec44940f981f2004c07d48e990aa23a245dc855117520fe41f89510db1490e0d58202916f258c45b524182fa0802458c98d116148fe0a88024a47b16b42f7523b8f26201c91cc95d246f260c4c0523580ce03d2440c98d110122264a68888a46719642c3523188ee12ca917c47d05e548b64bd895090fb10fc167485390a621f2915c5330ad948a63a4845d0ced) (ReplayFast.packedGroup 6 0x434c200900307924354392823d0982185447a8941112e1dec13946159b1e4f5426b864b0d721afc29d85490c2a19dc9a58ef6a803434c392823d00b213049ed90c9279e23ec47c897d12f6254c42c86d9010a1e6c017802b21a242a47d385e9076a1f3a9edd0d30e4a08f402c84c127ae021442d886312fa237c4a9890328094f4e9f3906d0516420c9ed90c903c60164a0393e720da1c94a0480592802130443188df12064ff49e984f4a813078c1e4805927f6400c1f59407a1a64f3c47c897b10b25006042802f21521c2439d53fb80b2130430184f511f223fc4bd895910b221dc9fd53dba19a4f6c0e0940128074efc2195401a19a4f6c0e093d727ce41b4392823d00b213041e4940121a61cec37086e30dba1c2438390a921a21e6ca0188f51282255444b86d904e61cf4a045403a1a643443cd83c920da1c9411e84c1219a135c26c85490b963bdc7d394070db2254c4be8895280609cca04d347219d501e8668d8f0e7a433c86a8043104a12c421a837b075a100c22f8151013a0092a02c6d90fae13d2a01c725047a225413982fd060a3d4c04d812b01ed50061f593ff8396400a9edd3d727ce41b439280590982021442d886310c221644be88df128225ec4a988ef1082240c44b8875268613d42fb93db27fa1fac8698401200607cc0dc53fd8dbe1cea9edc23d079209cc17e93db20060fac869873b0dba1c1c3c190d1219e1e6c39e86d8a7b74f6c0a4814b1f4e07e49ee85152152135c2a48ef70086060a9f3c0590982091439692df04fe400c1e483e921a6100430588f911fe25ec4ac885910ee4f9c86481d327f7021400181a2a7cf01649eb81cb010913ce85c805909820a3414a906d21060914396827d279a4f9c18d82fd219e3d4c38e84f311f223f44bd896910b221b4075800103c202129fcc7050e754fde39f876ea7eb127422f53f387d209fa9f8c73f0f054b262fb8603200607ac96453ef8e521cea9d8d3b10ed54fb638293e0a7d71e7c40587c8a6c312fc01784d90c4e171c9b090d1076a3e9a9f2c7ed27c94cae99588eea7d300bc3135361805e136431385bb21a21c1c9b047998f321e6c86887070f9d4f5632985bb27a94f9e9e6831b219e16047a953d589b24f529f2d2d521a14f8e38393e18e5a1cea9efc72d25bd4f762dd85e309b242a29edc19f000e025c07080fd1ea54f66122827ea7af00bc9eac51521514f4e2fb87eaa7a3433c40e90d4a79f1304390860109e94f3618e92d8a7970f2421953c98bc6060a9e3c2e505aa117a9e2d29311f54f0e18290cea783237c48153bf896243529dec7eb0e5e15529ddc1c103f607d48648fa70c06052c9d253b98cda15b29dbc3eb21a54ed6172937ca7671db49d8c6ed0f91189e25f87010b8a1362312c6250cd6189a9d7c643275b16b431153ab8f3e1c4c37b53a988024e8e9d181a2a74f00b40148ef6a74b130427a81a127470f1c47f44018e42182c27a43ff87fe114c2005363807604a49b153a180b608440d0539f8b5a17c29cec7c906fe1dca9cdc49724e14e664b4886ca72f003400481b4a72b00240db43c792b221da1e1c3c7089a0f0a9c9c68f27231aac362492780f2249a0dec49b105906e60de801503714e3e121804504b94e36212842116fd1f4e0a881808f9b1a3c32586c48ee71f4c36f87cc8ee31dcc36e8770a7171b1c28e86c8a713167c3488576a70f1ff434480b325e21d6c1679385930e22ae4b188aaa7071ecc3db8cc2915f23ac457538185420c329bfc71704c9176e2ed86768cab16541aa865493030c344c0898311654df604d80caa6f71e7c3e553798f3e1c4c3e553778e264dd69ae9370a6e70f941ef845ea6e31ab4362536f89320fe29b5d36b1ee14db60a881b6a4d749ac22f536b9efe1fcc7c153698e1e49fa9b3d1f523ca1fcc8ce5365813603ca9b1c09b019d4d863cf87ce9f2311247c8897e85031cdc140535f906e1b2a9aec4c70d1e1a44275535b88f2125c25c46cd84624d6a365c6cd0cc61b2a46ec44911d62372466c97311994d6e114821916c14bae11892eaa6b308bc114821916ad4d5e04d80cca6ab082406653538b5e1eaa9a8c09b01e94d3e12382af00494d36562821d15ad4d2e04f8538a6931254259534785fa1e0a9a2c0170ded4d0e392933ea6831ccc3c1533f898213ca99ec4c100ca13d299dc37b08bd4ce61e28434a66f1fbc3f691a4a66b012c0c15333848a1ccc37b461582b218542dc53318e6601ac13e532f80ce050a996c2ff160d2c6e9968b1b0f622c52996c7b30f6e2d1a995c97d10b54c9e4118676a64b4c4c48c530391f248ee4bd885892e3005400d80f492470ab419748918b9a1e864c285e192e6248a2ecc7fd247513ee386880b0ed61db427d8823103a20942ec85650ad2202c38685e109ba1f4a2f0c70d0bc2213469045e190161c343a585e10f4220ec36285151b2a0eec427c20b1aad1e8623e845d0e1a1e8425982e3109a36522f0c47d08ba116c103877504960bc419d878f12be213c4b885e110761e844268e131bc21fc47038517052633f22f0c7ad0d8a18ac2f087fb080a0ef4025865103052136393873a8f4311e41d984b105e113ee386880b0ed61db43d6874b0eea1e8441284fb25fe224419d82e705ae117c3d187c90f960dec327862b109a1e3c4af884f12e22e2e20987fa909b)) (q (ReplayFast.packedGroup 6 0x397c260906d029a0914396827f03ea0f241f48fa721a6052c9d44171a19601fc72f90b926c2146485485212192024c0b88ef7006a0e6c9ef906d0e4a21cc841812f2816433c393873b0dba1c1c8688627268e23d2439d3df20da1c940328ef7006a1304439843117060ed496490d109ea4f143134b839dee082c7d3487380ca0fac9e090d306024f3c86788fb12fa23bc31390d110db1c1c426439ba19601fc72f90b926c2146485481711dee00d404780930a424324260900300c6180c0a6872509ea23ec47f897d12b223bc43b862721a2082c7d383b508620f2414cc1a3029206020a6d0b92192400c3018063219601fc20284c120da0914396827f07920fa48698625080223fc14c87ed12b22284868887712c6068c461814d02960e6c7d383b5170505c685c9361012614648548521219204d409490831ea6017ca06906d0e4a0bfca08900311ea4f04218838702e24aac7d3417180be130401b85c70c4e4344a0984f511f623e447e897d12f625a4439892f10da05c431e8005043a039aa09c5f70c02434c39492c2a7831c9411e83c907d609cc869889927824f3a47ac725047a3d4c02f84c111ea23b44a0897b112e23e413984f5079217dc0dc541180be1304301821109ea4e9447e800512d221b4073540d9ea6432485c82450e5a4b7c13f900307d2180c108862516bd502e0328135025e3bdc7a980990b020c14a03d33f280b03ac9ffd39911f94d869b09096a7fb1cec9e9c6dd0f054efe9fe87eaa6cb0bf41b553618a4243243f887f321a64344935c72925a91cf6227832e810725ec43a407fa196020c03f93d30e7948b62f185e527fe42a230dc61b0efb0fac0dc473da172016403f80ff00fa363c09090830efa41b41469097021204547a98ef701361cf4a0290d328224d2c80186e90dd64354258836d06de49ac292473d851a425c85c80591b1e1cf48699411200607cc9b294028e7b13cc86685150dfa42a2040c3ad0742117a03fd407010203fc3be906d047a0a2c841940b0e5613fc854807f21a61c8c28481091ea6026c07b90c921a60c8c867873b097e1c1c38290d1219a1e6c313873d2459159e1da818480ff502c27f90a90efa41b41459083051a425c03f807d0a1243249b088f51282225c9df856687bf0f7c1f293c6a77f4efc284872b047a03fca0982fd063e0c8c867871f27fa09cc1e4842f08661faca06861d24c9504e04d80ff01ed502e3be906d0516420c146909700fe03fc03e8d8f217204247a9809b2816434ca08900328264354258940f06de0db429286e90dd649ae17282d5063e011c9355413a172434ca08900303e6500c85c90d32822400c6c7936587ba0f8c9e39365062a117c255836ea8231c94260823d079a10044808941112e09cc17e9364a81701f4394940b281f1cec3848524a81b363ca04540b8e520a2c841828d212e363ca06940b095612c4252936506460c54a08540b8516420c14690971b1e502c217836d063e503c1b7541188be1e9c36887eaa81f1ca492487a70c921faaa06c09b1b1e0f7c1f293c706de12ac22f831501ed502e1469097086610d41bd828b2106363c1f29409a78e0dbaa03c1151ded25ae18d92d892a71ba437580248efb1df496c831b0acf04247a9455b8ace156c33b477d8242420a368c6af105d020e86580830df22254a0290d3280241b41459083051a425c02b86f90d9e01f485c86d127f21b9c374877d0516420c14690970da21be428a90a90e02434486a87dd89623f4a368d0d300ae1b4436790cd0df61bf486890a90a2a43249e78601120223e44a0897b12d621643ee90d300ae0f241e68953200602140158fa7076a07ac21854058df24fbaa00c6f927c14ffe38090d0a7cf01649e753e58f46117a9e9c72b26954e9e1f783f508bd4d2e37c873a8107020c865530183a601549a544d783a61c849fd408381061c1426b88958e561cea26bc08309e6434c382807d2172016439093f90dd21b94396872720da0a3414590972106135c3bed0c90a4a4f3c48088f9128225ec44b88590efa4efc217843303820214013802b274e3e9c2b4817d09d51df6864823d079209cc17e93bf06d20ba49d393e689af0a2c841828d212e434c26b877d079a400c0f994028efb254c3be44d78a2a42a49eb823d21a61c8402c84c10e0a363c1e4877d27a60bf424c8273112a22644be88df11de240c26b84010a76400c3b783dd05ce4c029e9d3d321a94f6e39084c10802182c48087dd128225aa9e9c1c11b1e12c41b4843505ce0b5c1bd845f07c64ffa3bed3d7047a433c869872100b24f6c042886310c2237c4a08903112e4d0c3be82729fa7202c7e987c889e71c149f7408381061cac27990c927a64f9486953d389fe42a401790c927a641b402b828d212e4d84477897d10b64f9e0f18084a7a71cac122827f21920fa41fb90972006079c02a93e10e121c1c85490d1269700bc995c6270f334cac04244f38a12020e85c8059219a13cc84b93e720da0a2c84193d30dce1b6c3938729219e1cf4a0081c10106254c3cc81e32191254e0e094028f33433439390cf0e7a1ca48698725047a13041e4934b11f624044be894112a623bc44b86d904e60bf41828f530a2a42a426b84d90a9216ec77b87990256109c1b6534b8e4e1ca437286e90dce1c9426084f50bee145485490cf2686) (q (ReplayFast.packedGroup 6 0x1cdc13d492b848a09fc13e83db0631186e122861a9243260c49048978982225a493c01b0311179e03c929c8bb7179c2ed44d9897e1362480c47f08bd23e61f3843291df1cbc9f8428180ea09141fb828091ab1c349f54861848a218244bc60309e921a6330892b12e624e2430c3e7124d2106039929e8c371cdc9f946158e8219da26bd23b10d10f7e0a581c903450e6e4bd8868864307cc30d4187803603f20b8c6ad0d910016002819e829b263446a844880ff432c03f817100e63d4c0368e5f00ee400c395850921921cec084814c82e301fc02890cb217213040b8818700d201ac033900320da3d4c392832107361484864860309ea23fc4ac88770422073c0d283c928050e6e035906d00ce3d4c84182ff0e4a01a4801810f0a4243241b3c1cf28210c8610893ba830f432c03f81711cbe135c83690b90736061c1459083064201bc0288009002a075c7d3836728050e86372873a86cf0f241f183dd06ce109c0c043679ea61c9411e8d8f086a0eb422f836704e6226446f890310ea433c39383170e8a1e0a1b3cd8f05fa0db41b493c7027d0c860c3806f1ea60e6c26b906d1cbe05c4028801906420a2c841810906ce23e44bd88592192397c85c8085005e42a438490d5096210cc42693c327810d9e86490b9279e4d1a190d0b927ae0c84084808486434f5c39284c110b6218c4be88df11de240c43a84f5219e17dc393828b21061cec37c86df0dba1c2438293d50f0642a486686ad06421854968882c830f397c80181cb09ae400c85c906d0e4a08f40b884c100a2061c864860309ea24044a0889706ce420c1d080ff27510e8685c872521924d8472f43678516397a0c3c4d700f6400c85c906d0e4a08f42608051108203fc0c390d308020f344808941112e09cc17e80f8830f397c42081212106045477b80ff27ae135c03d9003073642e4836872502e213040288009002a363c43085f709ea23ec480897d128223bc44b93011f4e4ed4916818707420d9c21984a508be0c5407c4367847a0f241ef842704e60bf41b35301829608649d2486182e200246c790d107be4df2420ce5f27ae135c03d9003073642e48368725098201440048015010a216c431886112fa237c4a088ef1206225c20084f521a617dc4208fa7245a060a420c841079243421cdc1c12172397c0b88051073601bc0f981eb1ea643247d381090056021443188df12064f3c980439ba172135c8368725047a397c0b884c100a2400c03d839b2192180c27a89011282225c9d180ff0242420c9d4d09721a60f3413990d505fa12c41b653a39cbe42e439290c903824d869fd83cd268f434c84bc729281d0e6e80181c109824f5c0fc8fa702960e6c042828b022a420c77b909721a6182c20083cd2745425e07f90970c92434639493bea12f363c21583df06dd0e6e0fc8fa727ae400c39284c110b6218c430897d11be25044778903112e100427a90d30bee1ca442083c92586434428a839b21512106392823d04e60bf4145908301f204ac1058ef689af397c0b8805100ea01c484b807520064d8486480711ea605c439690b900a2005c084860303a6363c9a3884100023e9c26b8431086609ec1d083ad092a0bf422f8327219e4e7e2c0940510e9135e1e483e909ae434a9b0c0752006072c0b893d700e23d4c03a90030e5a42e4028801702124d1e2608d8f010a218c46f8903080221d486990cf07d210c4219827b08ee1254193845f07420dfc7d387eb0bee210284bcf5320061cb472f90b9212e503a420c02b02962104042509783821cb49eb81f91f4e04240a58085108217dc30590d307d24efa0b8d361212e397c0b890b91cbe4d1c396940ea68f425c9a3807502e14d1e84b828d20da425c80181d127ae130402880711ea60424042886311be240c200930190ea4f4486952c98e0a4fda916d22d27b921d638e8581267d210642c897b10ea218c46f890310b625f442084c109ea068427886d501c2001a47ac6ed0f050e6e38085cb09b105c6146906c829b1c2438390a92602434203fd0cb00fe397c286817101fe01fc72f90cb217213049b092c90a4202548648519001a009c01e803b21523e9c77b85c7029a4f7c1cd906d00ca1c9427a88fb12fa23bc47a84d509b2434429d85490df2433439d86e50ed6202c86a414d80fe397c865817126c203fc9648095007a3e9c28c90a90a42432480181c902994b26865807f1cbe05c49b080ff038207bc0fd8519029a42a20b8c07f1cbe432c28681709707091449348f5804e010431390a88beb00f404a45f18be219942fa47d389420d445c992e716dd05c685c807f1cbe432c9b08171038223d480193df20da148428c90c921521f4c04a803d03b63e9a3e9c72500ca0704260808f03b63e9c0a8839b09ea23ec4be88ef17063bdc01a862721a20ed43e94b8380ca04d409490831ea60bfc9e081b491eb14840e790c882e3432c03f8e5f26c242e42908519219242a40b8814d03de0254006803d1f4e171c569839b15aa4e7c2d687070bda198c439d3ef0c3d0e6e2fb8601276e06ea0a6d0c900fe397c85c84c12006018c301814d047a1c9427a88fb12fa23bc420839b012a009c01e803b1f4e3bdc0a585c7000e02b426a439b8c06130403184f511f225ec49781f527763e9c2e3821d0c79053685c90c92006180c03190cb00fe) (ReplayFast.packedGroup 6 0x24c0e0805f0afa4d0c47f83c728ae07dc0fd900727563eac84d814b0796067aa2bd00528ab0444a25c21115cd5126438941492e721c44b9944b282b435c28590bc92e707c486b487192e6510ca0a944720e201fc31584cf0a4601b44a6925f281e0174438544780fe18ac267852300da503c049807f2756507e0888ae6a82b18ac4b99443099e148c036807f282a41c402e823d129a507aa0ac62b12e6510c267852303de50524b9c07f0afa51244b994471ff2514e3019451839e2e8aa23c05f00fe15f49a188fd2732511c07f8135289f4eac77d809901d1511e03f8111200e4eac0e78ac492e701fc2be809312e63fe4088943492e7070403f891d03ea511a48ec4ed123a401c9d58fab0c06052c4b9544d8c662cfaa24d449289741c403f805f098208f49a180311205512603f81ef20e2511e9bf805f09da24749a189031132426c20990eb04e6207418290e4a88b140485e5443a17a14048565441a5ce4c942ce543fa86a3fe2a1cc5c709a93ea60888fa9001201a480293bb042203a400094389f53253404a8ef9007a082c7d4543d8b76060aa1dc11103d23ea401b820b1df250e687094370a86033c86c809705d24d940755437a62a135437e87010b76436486e82e926c13b8677094358c062cfa770cee10d6a15142ce5433a84a3ffc0e7860315a950960349424a86350c44a643279dea041c85d93b7277e0c9c01e8095286301a480081cf04222b12193cef5020e02642a293bf006a017419393b503d24004108942f11da23c41cd886701ce02ec17e82bb06d550be98a89198df221321ffc3ff27822c8a193cef50132041c2ce93bf123207a41cd8327200150b624d845ea8570ba41b5542989620dba652cc1103223292018c069129a3bec04c81b726da05247d5803110954fce315900104224fcaa0bd417201521c677d93ab0132151435a80e910e21672a13c3b50bd5507ea0f8efaa84b025400681b6a83f00d4a0f85bb0b8e3eaca11c03d01a9507e25f80990a8a507c47684d4a8431cc494f541f907a05240db541d8d1e17b2a0dc81d211506660cc8842a83320747b05417903a4042863d0c5218e4302a0ad2e526fd504e26a84d90a76150c37c90e305d24fdaa08c6910ad9033e29d8543019e0ba486c540f8afe4a7c39890e4a81b05dc0ae50c7903a431aa05c70109b1500e8428605211d4fee33686c8923b1c9485e487190e224729f9d0bb039e2d6a806c7090e0e3ffc80693eb806e189a9efc60b21bd4f768028601201d4f6e1c0815ca19f433c84d46d38da64c529ebd3ff01d14f563679314a7a319b436253c380d643329e0c6030c0a43129dfcef504163e929ddcef9200a026419353b78d6a42ea9dac57f0afa43029bfd37f21354ece29a80a69b1b363433b526f893249ba9d5c211200d4ea61088ff8a747017c2be8eed20d24e8c04c80e910d64e6494988fd262a1b3c99f53a5a0d642541449080a7473bb42a290689de3424c2a28ef0a7271e2c84e53878f1243929bfc7f121d14bce3c590e2a5e3397c7af524da49a4212941d0850f16436293ac78b217d497e088811d1d91493e2be857b1eb54936300908ea19f421c1449070a19b0c747e9c73304f93e767ce820b1dd926361e481b893072e5410d8b6092fb04440938f4a92f71c347e9497380c64e924b4c7fd25e5258e3fe927492b3018c9ed495788e64e1a27dc73f09f52556239924e929b00ec867494b80ce43324a0c4c7275510062608400927f1ff497846598cb21552404c7fd1011134e25f84d289ab12fc26a44db897e136a49ec40724bd09ce11e827289eb130427a493b8ffa4932475c7fd250520163fe880489e3130427848078ffa201a469c8eb11a5222e475888a90ff23ac43f48d9929a236248ac94d1295242e4a6891491bf2534485484b91be212a438c8df10e1218e46f886290932504424490992c62422450c963114123064b988c0913f25cc44f48d79306235a423c983108d241e4c1890691b7263446d48c9931a2322447c959111d0aae4b482aa923725a448d488d92d22232432c97d10c920f64bd883c8db3255c36c493992aa1b62330c93f0cc124de49c8660926b24ec33048db926a198246cc93d0cc1235e49b86608893236422448a391b61122423c8d708910aae45182aa800f211c0034845908a001a41ec83d000d212642480069097212c003536190161c349d953478dda1db29a1c72500ca15f499f487580be21d2998c63f27254c06121937ea5ef091499852e780ca4d0a96fc49525cd4b1626392c4a5a301d496f415d840e057215cc247057109f6122827c84f7091413d4539899614e2132c24304c9098e121826284bf090c12f42618486098213cc24504f113ae26384ea870b09241c245b9899a16e212ec24304b9254623a89509cbf01d472f52b180ea4f7a4b5c07112d54a6e24d92f6a4cf01e494d524b8d32499a91dc05f00ca3d22916c45908aa0fea86ac0250dd209f2869c5ad0c3d433e09a809485f70ea422f42f585ea113c17d487790ee256443750cd825e0252865c06d253d432639f876aa1730db4924836ea15312649254327842203a213fc06b048a4cc43998327065609fa841c06b0c35226646f8898a0db199430f50038a6a15ca13fc27f1f4f0f6c22f4f53825e03d277bc72f0e7e1bda72fc24507ee4ac26c7c24507d2)))) (q (q (ReplayFast.packedGroup 6 0x17c8478ffb12e64ffc20040cfa64a4cfa000c06b0e5a09f417e805f0afa0cec7ac887511f623f4949939901d6025c00080991df200ec09a80cf286d08e680393ab039a25cc11c888f10dd203640687728da7024c09a944f1df600c401a85450da53d6684290cd21b53bfe17e89729dc317a427545418dca1daa193c3270a812e863a2888d813a0ae2193c05d07fe42f43968327111a3b8484a488da562420c5d0432780ba0c9c1ff90bd0e5a1464315833b0382024c4468ee18fe64b54861488da12a4ac40fa888c9743400410881cf27822d7a4b9c05b1dc115062a090bd0a4242ea2a0c50b0a1a435a193c05d00d60c9c02e806b00fe43341ff90bd21821cb43c293f9217d0ffe02e806b25390c9e94e908080bb01fc02e83271e961e2c3c48f571eb23c0c7ad405d864e0174832907100fe1e2c3c490731e0641d202ec07f064e044402e83ff12e6148428c8ba100be4d0c48188990e4a0bfc2be88fd27321504778c0ed0f161e2477882111e064022778c21120152e869a18903113204442be908520fe1ad4a20854321122e84a298ffa97431c9402f854105fa0c14845898d8e4e4fc24b9c05d00fe4d0c481889911fa4e64392811100be15f41ff897305fe03b42a093aa92e70c9c843453d8dfa026401a82c501764a5498a405d80ba41ac286907080bb0ffc193807f00ba148428690bb210214f44b993f28a7b0c9c1ff805d0a42143484090bb0a3201a429e81db26da3e9229ec07f0a7a25ce9da8f0324e914f69b690a7217601fc9db8fa50b8e2e945d0868f0f9a19ac2f6405da82a017403f8327022218ac29e94450a4625cc35a9087200e4eac17f81cf01da21bc4478359047114f629e832707fe421c0dc807f07d643a43f6891da1ce43ac97984fb270d15064c682728a7b0c9c86743ff812601fc08883ff0a821484286906f20d615f429e4541a0e20ffe03f83270222024c0e0805d0a8207ec0f781f5123a143428c888d0afa4d0c47e93991de201fc9a188fb252615f41ff488d80fe044480093b7217642047d290a70422171c01b8ae7276a3c0c85f854309aa0d64478888d047124762a081f503de070403f8eff123a515a77fc54103f6435c2a081ef288e510a2a0c07f064e044404990cf0a42143428c93a50afa150477f86b5210a0a2484c4eff80fe510459f85431dfe0a243c4909d213e3c0e382884c9dff493477ac4f321113bc6842900505fe3b8610880ec8a8341fc1449092864f0c9c2a08b219eaa21c62908f568a830c9c7a4807f0c561ad42a08f51247617f47a6887116423d1430181cf175e1b2c2588d6596be086c5c94b218d6a01a44a68ec924be3d5c28c8f4f0a8a5104927884d0e0e3d743f694191ebd21c639281c103de07d47a28f430c0613d447f89330c7a171c7a785191ead17f63f987f11eae3d749358f5e8a8314347ab432780fe21c4286832720d6146483481110a8217f404481351dda00d49d18f9d26da4ea22fec54100fe21c4290832720de0444286906b0afa5094a1f454180fe21c4290832720de0444286906b0afa024c29ecb3f0c0618047fc907903de1ca483387f325aa41da1ffcb3f0c064f747c78729201a1cea193c05d10e21464290807f064e15f49a188fb11fa4a4c9cc854107fe42ac0888fa9026a3be404c854501d20874a2043ff8a8201fc19388710a320ffc09a86b501fe4d0c481889911fa4e64392857d00ba510429d853d0bfa15142a18efd0e0a213439d8eff0dca0c143b7827306ca4f2a2fec05d1de602642a380eb215e0c14382884d216114f67788f0287ff150403f83270afa21c428c850d284a0ffc08894250a3201f429e943287ff01fc9a188fd123615f41ff8f028a8301fc193934311fa4e6447d92930afa017443885190a42024c048854121560444a1d90052776084407680e9060a025c00090db019e50ba2a0c093038201fc193934311fe0f1c2be88710a3201f459081ef03ea3b84088853d880a0ceca26807f2882150429e829d11362cfc30185fd0bf2359446d4ee19ffe3e8c301814b27412c86049807f064e4d0c47e891b0afa21c428c850d1e062c841ffcee1022201fc2be90b307fe50d47fe43ff80fe4d0c48188990e4a15f402e944d2882150c209827305fa0c141b5900f05d20ffc879881d21d93b8603f925f1dc12c8603f80930a323c0c0f48ef500fe044403f934311f64a4c2be90b316423e8485185c7006e1ca49a584d8964301fc2be90b3216a104c59050b5a686240c44c87250afa01741e4827305fa0c141b6836b092611e417484b70d6a51042a190ed103a43c2859c601167d3c0e84987f30fe242cc93590b49deb15f492f8ef50d6a5104778c5450a863bc477e87f10e0a4fbc7814ef59f46082c779432780ba21c428c850d0a4201fc85d90a7022243141938089026a3bd404c80350a8a4efc9b6900127e608449da8727109a1be436e93150f0623b417e839b01cd0c9e08890bb28620c9a862c50d0a4242ec862909500fe044404981ef20020844573857f276a213438390c30fda431a862c7f30fe2430c93590c4a01f505c807497380da503a438c07f10e225cca24941f20e2017c03f857d268623ec47e92932732435c28b90ad2756044407680e9289e0bf41828001026a4394a09942b0b76438c32985430d625102a0fc57d0126515c9d4941ea8af) (q (ReplayFast.packedGroup 6 0xa649108b391e7e00ec82c920f1c36018c301871d09ea23ec94992150a3223e48e790f10e0600e498a853b26ad2ce6778920f20b23d0c27686030c4a485405485190a3e473c8fe83ff0a8a2ce27a1c19f0236462259fd215228a23e6396870b111b4f6413e8263215209822f4c71704c5067e59f91452786488403585e91f0e225c8f0805f10ea160447e9399033e3cfc04c888d23fa041c47c419f911a17f40cf47d38e2e09820cfc8970bd22cfc8a293c300d625347c3922123c221d447d92930fa63fcc8e780371e86067c82c81f1241e148c2e3940109b1067e2f48f87167e45149e19221112e478443a88ff078e1f4c7f9814b033d3d0e59f914500d60f249ec872d2429067e0e0805f0422067a778c89723c12cfe43b920f0fa63fcc2f48f87242a14648e780370b8e147c28691fd23c24d0c47d929309b2135437c87030a8a43c479f803f16430b84130497d80d207bc04a491d807e09723e9c7d3241e21de29092148fa700f443b905900d207a404a85e91f0e21dc82c889723c2017c03480ff027604d48fe8f3f0d6a15f404c87d3228a4f0c910887511fa4e6447cc0eb05fa4b6490a47d38afa51042a287d2912f143490a487790ee223e8fe888d8a3e485243bc5e91f0e485443b886f111921de2f48f870222084409a8f3f013221dc446c50d23c121de02d857d0c064f5c278486f8222063431584ed0afa180c3128b3e8bd317a43e9d1cf0bfb146490a45e9825e019c2fe91b70fa64514437809503f607bc90790590bd223ec90a850d23c21c9413f45e98bfa46dc033812f10de02540fd920f03ea3fcc94985e910e3082c79f486f8fa6451409780670016009c01f803d21e23fcc38192150a42143428f920f23c247f42e384d911da4c4c973857b01ee0c8c91047d392d648522fec5fd21e24854033812f007e025426785210a1a147c385920f23c247f413082e11e7e0ffc2a2820b1fe607a482c8625023a180c59c45fd850a48544b591448bd300dc2e384d509b214ec381936305c243c22dbc067012915de17080ca8ae320ec253883087ff15c43338576865700dca1c4299865a3f4a0ead3dd0c064f7a02ec5b70f4e0572000c05d00d600040ea929d1ea107560ea800100ba01fc14c88711eaa0cac92783ff1e8a180c4be86b51822336c2fe82230d963d342588cba87ff07bc2fe8f4c86574f0c4be429983aa03fc000805d00d601fc04a8027008200ec01e8f4f1d923d0c2a2811f1e9643347ad924f0e3a3d5c2908f550b8e1354476931309de09fc30092f11e8909fe031889683ab000402e807f07fe3d442f4886f1e8a018c43b8f550c0607548418f5f080223fc1e3827f249e514213fcd2d00d61ccc13f93d907920f7c7a1803d075a073c14c41d580020ffc7a8886f1e8a21dc7aa860300fe01742f48f4d03aa0cac9278ba286573d340358733278609f47a5832b0fa521de000887090df000402e8b211cbe3d7c7ab92b10fe23d322f4c001164200042f48f4501260ffc7a8805d00d601fc3018b3f249e1ccc9e1827d27b23d2c195835106b22bfc59784790da710ac25945e9800201740f881ef1cbe3d547a687f11ebd0b7616e874311190c9e29d876a8473017c43a8303280907de1bd83bc834b1cdc13e41498bd20efa018c38326a5000e15a86f6800301740009083064e017c03f857d00d6044400185210e5a4ac413e82fd00624f34447814911fa4cfc27887d927ba180c86f414980d61cb413e82fd256204449cc8ef0806301fc2be8149034a437a001c001000607ec02e908300fe0c9c874857d006203b4803403187ce06e2001d0d7000601fc088805d0002420c193857d1b2a43a401887ed0c0209fc8738b3f21d60ebc2568093086900c69c3908680070174000908300fe0c9c2be800321be43842588031034b4014076c2110c163042018c1ef11f1000e02e800100fe044484190e9064e017c03f857d09824f3c30088fd12062cfc5549399012604d4018944e800301fc193805d00d6000c290872d0a3209f49ec82fd09320f2400080ed0faa397c0fb87751e064a0c088857d0472017c0f2900f0422180c4b98877034907de17e807f0afa0cd422784b3029242648429005094208445fd4149a7f20522076c05d064e000c290851900021cb403f80ed1e064a0c78181f704734e4c83e41f78fe61fc496a90f881db017419380030a421464000806b0e5a4f6413e849900fe04442be8335089e12cc07690db0f124212076c0ed20fa1e2484f40ed8fe2079484784a11656024c5c7400180d61cb413e82fd00fe044486693f901da397c0008149822215f40a488fd273225cc80587852011052602f887509e2180c80540ed8e5a4fe403590cd01da427c3c2909c81db03b486f87f327c643e2076c7f10003438400090aa800701fc088832700be15f402e806b0472145c369909b215a421c48e90e90e6e397c13e93d9200e4eac17e83c9039a03b4435886f27324a4c1e388fd033e4cfc0a4800302961b3c7d584d9007a07dca1e491d923a01fa369c05d00d60c9c11c851700fe044402f857d0982433484d90ad21ca21d447d88fd12064a4c9cc86d3084a2b440f893ab15cd08e603f81110afa3d6486b937f0d6a1cdc72f827d05fa426c84384a104713d6686690d726fe1cdc72f827d05fa4394803871d06cd24763f7891c911f) (ReplayFast.packedGroup 6 0x2943a38538a5e70f1422c82f2a5e3125c41b84b8a52b1a143d88804a5071ec44a848f5a77a1cbc47a5275892e12da92fc5e10b99493e1b1924d892a12e291fc495066948c633585eaa44b0dcc0a651fd8d5647f2910c46b0d0602e490ac16f041d483e34786c6a3fb18fc36351e18e5a09ea8e7c8bb122d46de3fa9189a64226128a2c8df131143e638a825ea1e34c843fd4f7f9efe084482450e58a7219da86fc98721b724242a850c785e20ac43b54fd184163f42862c70d0f96430e376876aa183124c2139230a17f17943b950b580920972859c70b04bd42ae249842b096d428e0f4936ca12b2b4456480e5158941e6385906b807e098282cc06f247d24063e787c906f62402807c1530709061e0378187037d403618688b71145016e2ca859900b5402e356882ca00b172ca0550018b0e214449a429980e20a627ffc14d114a0b3a7fcc6e711e93fce02282609d871c5c0268260800b001490a405ba62a4f1497340058daa451402d8ec3000a0a1c8784fd38092225a002cfa100091b5690a805b1d861b548c480051f420a448784fa98012098a7d2c7a307093e86385884c9f3b010c0c44f8784fa42a49ec4f5d925218327acc717009a13aa7aac49324e11b56002831d0e664f4c90a884d0009066699f84f101d21b540cc4f5182aa16e279fc6ed0dba1f3a07bc31b01ed2ce602483bb111d25ce1d982628abf157c9ab492b8aa2242449a48978e16135e1d8826287c71c0c98a42e58e161cea0d1c5330e91052e1bd83fc81ef04cc1b54005a442016c7618e1b000a0024013921501ee3cfc02380450086473c8788ff3050e0a441498703228a46248db872d12d624ac9588f8709560b9482c805312e6052c8fe810d010a3d0c42d91e125262ce47ae414b82720dba07bd215004e002402d8ec301ee462414582950522045c8a291b721e21cb4958804d00924f6482c91cf1fe60f2402a81c50296021442d88592526020c0d183e323fa14148f086030a36483a1f1c05b1d86135c7aa91e081ef485401380090016016c76183e3228a0a1c14690f1236e013402491cf1fe6225c8f08f5901ee47f40eb84d681ef0f8c8a2870b112e478438f805b1d86015c28d920f03be3d440428f8710b62164099929301f6189c91283b301ee097c17e835f04e60f242174f5980b60454761489780b63b0c7ac8119112d3d667ce805b1d86015c7ac80849f3b016c76181df1ebb14249074f5990b64a4c7aac50523fa14242a2832b241d0f8e02d8ec312d64b647c382fd00a60264080939f23c20f8c042885907363e721f1c05b1d863d6402d8ec3256214248db81e7241d001691080051e7e016c7618f55242a0f8c8788287052645148db92b11eb3072c82c43e380b63b0c70d870b04c6098423e8f5920b23d748a2828d051646dc8c482d307c53d7603a88f887c73d6482c81c11c360e7c22f84a507c610ca7acc05b1d8607440e291b707623fca7aac05b1d8600a47ae91e11eaa3e1c0298101010a216c42c88650736485402d8ec3020202640298f5921e20a1c8a2807925b20bf47cec0eb0afe225a7acc05b1d8600a43858261057602ec27f91cf0a8a225a7aac05b1d8600a490a8f551eb246248fe896b023245141438057051a43c404291b70e16216c13192930766489427f8509239e189c9074f8f8e7209f27aec05b1d86135c8fe8f511f0e3d6490a4f5b85a6117a7acc05b1d86386c7aa9189026625ac8a28287051a43c48db870b04c6098416f82d3073e117c18f84a506d93d5602d8ec31c360a2c148914521e201c447c4f51805204047a144d78e3a0164014857b023221dc99f400580b63b0c7a890f1050e45141489189242a0a4c8db802d00090d9e26b8084800b016c761896b1f0e014c95890590e5a488408481cb04223d5417e836727b20f240028f5790b202127aad2b120b2016c76181cb12d63e1c08492d900f247847c3805b1d863d0e0298f4292e7016c0e58ec286cf48844b58f8700f247842c0871d00b63b0c958905905fa0d9c8fe810d10ea23f49cc897286cf016c761851b241e04241b34f5180b63b0c7a891450516462490a82e100c53d4690a8f4f8e164f827a1c87510ef4c0c042405b90ee016a59fc5e1126d223e38a826280b7016c90a48718cc6188a437c47d24d1016e286805a8bfb031c1ff456782fa48f20cfc1a902b9018e385826080b7223c8f085fd00c6022402d90f1007e067c8c48e1b0b16148c47c870b228a098c2b38289236d159e2fe91cf00c6016c878920f097a0ec49128ff30e0200dc59c88ed26264d0c7c3812910e1016e2fe92150a3e21bc82c920f239e073c0cf91890506451403592150e5a4f641e4827d05fa0a3c8db80390e06018c8fe805b1f0e04a40498b3e80b7483c0e7806301fe084400288ed167213643138ff30b7648940fa8566800b016c1cd8083000a039a778c66b0d892cfe2c591cf0496462479f82f507fe0b042a28b6890df067c4379188912f14148fe4063912e018a59cc5c709b1225e034819f2312386c43790f1007e25f48db8289167d21be141828f242a451495891b680c73bc4031920f242a41647c3851f10de47f2031cb391e7e00ec82c920f033e4624033809500c64514030889723c2180c39284f511f64a4c14491b703ea3fcc14190f1242a12f428c922527d6473a031cef100ce))) (q (ReplayFast.packedGroup 6 0xb041628d96aaaf555c18182ff1b71555e33a866f0cd219cc69783011a7d555610480fcaa9b28d4228845d05ee19d410384570cd208246e78d131ba23614aab82c70aea131c01282450662369c519830501fa34c251ac45108ba0bdc33a82070cd2082451a8dcf1a2655346c295570ae655542ba55579b0a0b1c10382092aa2151c2a48dc91b8a55562638025048a369c2899553850e33c2aa6c45108ba0bdcaa0554b9a22342468782ff058628caaa0c2070412554a51ad54108a2117417b8207041228d416182c52aa6343a51ad54108a2117417b8a350cea081c33482092a9615d4aa695512a9e550caa3955384c2090c3708024aaa3081c1048a3b147a0092aa7d54f0a8e150c68b554f9a3615246f5554d88ba081c22b8209065e28cc5208025147e27c4aa68a3a9483290451e89f52a9b039469a85491a11552e228845d05ee28d41038209258e5526aa285192a8f551c141829119dd551e6c0828b19d955166ca82831b69550e0989284aa83114422e82f7146a081c1048db72a8200941219542aa83114422e82f7146a36dcaa095438506365aaa0c6e104c154fe09880f2946b19d410386690412091401284c70dc215d451a8d232a7e09846cb553f898e37bc1608a3d0a8a380470682910a3e33fa51ac6690cea131c2ba8a35058628f4a9f8d210dc22132a9fc6e1098e15244268dec946b1b842638a35058a28f42a482611b1528d61308d0e9467081c1048a3514660092a9ec2c31a1d4bee34b847f25f554ee1d9825eaa731c3c38685eaaa6f16b432085ecaa3f0eeca8f553585660cd2a99c4c7099615b2a98c67d291554be3df87c30ded54b637386db0f9d54ae29685250e564a7a168c6710cda188a166c2d108760b32a94c2312a4f087457155258462269aa91c9c5044e2792a8bc7fd2a2d54863d992268c6316ac31885cea73b4e741de551f8e2a099219bc6af10590cce19b8455066524fe33e93b5127d54761a88796aa3702a409f55198b56236aa8bd463100d537e3f394deaa2b035c10a522da45a0cc2a89c5bd11b554460d68202a7d710649f5550f91d21982a86c49d105d542e23283530945542634986ad10661b22a83c7b308e61d544018985130e230445594a4aa0b1aac32386c4aa07125c41b94ecaa03125ca7654c18d265302a7fc24b059153f639b827aa9f719fc475495788f6125c41a84b886830a841a08956a9f316d40ae54f7892a0daa940c24d083a4a04258909aa9eb1edca64540f906e11ec3498817288e53c4a0754f38ee2489aa78c47b107242aaa77c47b103153b623b842d096d53ae0388278a9d30d0c150875729cf02e416754e586860a84a71c2690611538615080e506195216a428984a9bf06bc1fe520f8c9a483aa6ec6ad0d8d536e1a8928104ba4e3c02494d99e26082c7df54d786a24612a6ac83525d1534ea4387faa9a3125ca67c835096d533641a8816a9971abc97754c988d6093420e839ca98f12541b184b2a98b1c4413054c381ca473e18691cf0b0d525624a9494a98320e440c54bf8d12201a7ffc2a11ffd4a061a89280a97b1e942dc54bb87ce01d495554b98f4e403aa5bc477096d52d69918950a9671dd42aa4171906e05c2a58c373295f039444254ad829a229416554ab80ea09e2466c71104bd228e13483cf891e112445188cd116e0f3aa54c8891171529e1348306a4fb49f41cb51fd8d1e47f232ec5510cba1adaa52c351049a0b2c2218396a9470dcc2068396a943261ca4fc9610f1d523e239893b015e523aa4ec9871156524a33dc67b0c6e1adaa4dc25f0e2a1c4440d5499849a43aaa4bc47b106a493aa4ac36324e1524e1508343059d5246344893e857b110c15e8396a91f4e14168548d894610f41cc548b8a621542a44c5ab0c5e1842a43c85512f152162f085cea9070634308548184ea4dbaa3fc08d028d51f63a988068da7124c369547b92da1fe2a3cc3c904d2104c88b9441235951de1b9840d281551d624b84b2a8e7262448a85970d6d51c62d1946f8d221b12a34c0c328d151b61568361093a0cd2a35c417283151a605e8024a8cf02a486d546586f60f02a31c8d91311518692e8804a8bf0e64a2ec8551249516e1b994598f76502aa2bc49d2491514e34287f723122012a28c4a32466201aa27c693288d51368a2854aa89314c42a554478d5a20cc36354458ea6152aa21c373281711bca054885891e1a9c0ce87db042a0f4c4668884a8831ccc13d543f921e161a907c6ad241d50f60388334a8771a24402543990661b2aa1bc5b102b950ce1439106a86309d4a17c0f1065d50ae49288550739509643f8924a83f23a44bc541986b2128a1e7c3cf04220c1aa0bc6a901ca0852a0ac2f128271c44131540f8c8e155424b86ad105a1cbc961540b873223044c28804a80b0d6c3cb54018ea64ffe91c8800a49b11e41af924ca7e716b431053eb8f6e1fda9f1c26907a14f7e35586470d8d4f762988586a7af4f442b953cf82fa0f029e6c3cf04220c3a9e5c07100494f1622f90c3870a1b7c86153c1883a1edc8d753bf8b3225a29ddc47925e14ede03380fca76b262448a86b6a757031c17b53a98d0a23aa9d2c3b50ee54e8e95a8586a7431d5449d9393a70a0b2a9c3c37304d2228c45b8308a6ff11ec927536388f20d94978534b86e611bc3d988eb02ca4d0e93e8398a607) (q (ReplayFast.packedGroup 6 0x5552681c029005e345a4acc53d0e0a020c104845d08ae03f49f083308c4f020c288862712b2340a952cc39043a2eea4acc5110cea4a642d08959146a55fc22e8457066a2c3496c9556a4534a943b64b0d961a087456e4d038a7a309e38283a187421dba36bc291052a361a313c08319ca14f43828a35040e0824313876d0ee21bbc37886e5004a1b5c6138cef0512551ca9d8cf2984f28d4041853d0e0a189c3b8876d0dca117422b8c268daf117422b86d7184f256419a827c92b3168494246d79a02117422b8cef06620c04aaa8ce7020a551c6818cf50cd219cc0248ce90be6172c2d08b088c4f33d4680870508ba115c33486730c4e4f84677833106021b5ca9d8fd31a0633a42f985cb06a2309a36bcd071016114422d90b32a8201241e046278e0a1cec3969546810714f4781808281cf00b40148d0e810714f40418a3501ce33f21efc0492a3d039e39f828b05220a546da8d951bc2091439987112a8248a400886f6810728d422e820708a2082417892c72b0a560c6908ded0052045c0738e0705160a54ac38db51bc2384c399829927b24b4469d83c91aea014c0e98605010a216c42c92930106189c1ef8e111672355a073c209040e4b1c6f680e70e665592073c5031bea016425f811700525624709828b052a36d46f0829904fa4f649688d3b05fa0f246ba8099080223ec47e89032732218c0738085031e256436b8842ab13207470a558785160a546da861b1bc1560e393853d08a21174ac182f0ab0b14f4228845d05e233f439395838e221ceaac0c125022e346aabfc10b022e3422abec147250955ee04c81050473160411c557980b213d2abbc2070092060aabac73f266528d651a8dccaae7272410d89d8aae3131c2648528aadf18ac10386690ce608246e294271a9617b42e381c913c227740125427840e19a43398183284e0602ab6c623253d21de43b8400aa9f1b943b7554b840e18640db553d84ae0bc251aca3512a652ee9fc853c985f15bc3b74a41944e086c5444953840e08244a94a358a7a344c5208cf10e0a28d439d4b6f860a369a51ac45d08ae1c9c396872b1ba2369c1988dc700ae28d4aaa8d3101320c149cf4a41aa9e344a51ac20901fe04040798d308a7b117422882f7146a14f46e78d13148237145b785151b992dbe0208cf10096352c6e581df009a3614163866f0ce60a4c14384e51b9a370c6d3861b25621cb46ea86231ad24f643028b6f189605bc2148c2e948314f46898dcf146a29041638d85009254f2520c6690cea133c2ba853d1a26373c2a486fd146a009c228845d05ee52ec01f804919e2352caa58dc303ba373498a88f710c62904284851b1b8e372402c8119010929066a584cf0cd219cc5208dcaaa97552caaec7152a75552e6a584cf0cd219cc6e985f32ab952ee3348675099e15d429e8d131b9e152451a802708a2117417b8d852a9e33c4027956d297605fc1da8c3f1036552c6e9556d99e236141498dc2a977152437e94bb038207ac6b48055022a557e3cc9314a97715245de8b69030a0a1c6d394bb1ad2064c0e98c410c82372aaa7c03d2a7b082c6a5453d946a114422e82f70cea19a429e8d232a9e15d46f7955f19fe00fca9e808f2ace3804ab5c51f1c19559e08f854515f1557e29e8e0d0522365c385828b27c236daaa7c04119fe01341488d968a7b28d4228845d05ee19d4334853d2ace0b14aaf8041007a15d4047956b2ada37acaa7811f15f155b628f8decaad70b142a48af90416041408f8d292a86354aab0c099020a02eaaafca350a7a114422e82f72ace557c33a86692ad6133c2a485752ac155ae67a851119f9558651a853d08a2117417b95672abe0b14ab08ce7020a04f457c5561977a082407a85a52ac1557e162845108ba0bdc33a86690ae633e42a3811f2abd55a628d8cfcaacf19d43348ce5008200fc01e85752a7a348428f954f0a42342c68b86690ce6347c520c5ed0b8e30fa29ec53d148234843938d2105220b946874fa1841203f4196828b1a2114f65208a351f4214f469d9555065a55961458db48a7b14f46f6804d2ac70a446ca453d822e14f2ab0c21d1885557e0a38af89f430a447d0554b8f6231127d0d54b00fa551c7d08a40aabb172c61f554b852a29043938117058a0b94aa5453d8a9214f2aa5c29900fa361c30d8da12a96146c4368d910fda367aaa5c45108ba0bdc33a86690ae6050403f854715f148a622d86730c365572520ca35001e0044228845d05ee19d433784570cd2116c339922914820cc4aa58291052a1e1c6cd8e0f1bca1c2c396861b0dee5576a9d87aaaa9728d43c38d251a0200f4aa5554d840e07040ee81c51b0e358c1f381b4948355343c38a409a8f012c6a3553f841254fa520cd9b05062902aacc0fd1a7d553651a80490f0e3494aa5c20b1ab529066dc92d91c1d28d6228845d05ee550451a845108ba0bdc103845704125534aa5953d2aa2290419a8331048a0094aae95590f0e3492aacc5492ab15576a9e84c71a46365c6f780b10a8a267470081312ab70a4467f4a41aa7a081c1048a331482385c1808db721ab091486a4a419466082407e82070412555c1228025098e2902aacc4c70f0e37c2a9ed5592a7a348aaa5d54d146a114422e82f70cea081c22b8669041215d42638025048a0cc4aaa955714665564aa58d22aab3) (ReplayFast.packedGroup 6 0x189c7818299146a1b5c08f8207041237b42a28a530992009401e884e94a734ec10382091bea15f454d8b35011e009236bc6270a7a3c0c690462794a637fc51a80830d9e0914433853d040e08243138711007e098c4a9802527b213248608c2f1a1e151436b8d0a9a1f13246878d0b942e086c5414c2f8cea19a42b7835914f9189e51a80830d9e294c61786750cd20914433856f0a7a117422882f11a16348468c86271be1343e6f4857b1be1342e1038209004a1b84377876e985f0aec6868d0b185d343601f95409a17348416087891b3530be68d82c100fd294e367872d2975256610e8a8c90cf081c10484c700820092367ca350d9e219c04186750cde19a433995450a1a36bc1418d8c8d9f219c51a8a5308ae1174617832f0cea2564228886705e21b3c0418a350cd255242b78d0b0a8a343468782c11a33023cab34d0f823e360491d8d2d0e4a15f404c82ff280d34361038209004a554454b82c10afa34b2685cd8b1a6a36b4160857d05fe3092617c867146a30bcaa2853d08a2117443382f10106340e964851925fd30be22e84572a3d294e68882831a1d2566228845d10ce0bc429e86750cd2131c37086ef185d219e3678083146a14f433a845d040e115c334820904864b1c01f856f12a600944338959065e340c52993f12aad294e5298a570a8a15f469a4d039a22342467ac57d05fe295a4acc6cf0412081c96386750cd215bc1218083007e009451a853d12b24a140498cf50a42348267ac66f0cd2347c36286b5188327a410b8a2a92b308241038243007e0094963871112b236b401f8c4104c631961d8820b1a9d31061448dd892b3047c2a289ad1422024c10b89da90cf1324041845108ae34646f485451422082c10b821b1aa2276c53e81f509651b3e6d88d1b146a0a0c1448dff00fe37747e9820b1aa5045e4f882171395020e51a845d08ae082404181170d9e33e46f9958110ce38144ac83311b6203f418081411a7216045834959946a020c08b8c650e5a219c22e845704fa55f419a48678a7a28d404181171e063192367c6cf10ce290c2c789588daf1b5c68c4a43840e082407392c71a052566433811712b2346451a80832b021b3c29d853d18ca1c14228866914861c6c38e87250e4234946888d270e7e3e84122881d0ed605044d8818a9487016499f828b05220a544818d111a1e34544318fd32562021468581c51a19256651a8083022e3194367854512b214f451a87891e0637c24acc867146a020c367853b022e319429e845d040e114410492c705e24b243c482911b35219e367853b146a020c08b8c650a7a11741038451041233942a28cf5258e0bc496489588d9f14f451a8083022e31943678f0312b11b3e51a80830a7a045c63287050d9e0a2c9f08d108daf15ec69246cf946a0a44ab28029146a020cac0811718ca19d422e820708a219bc334867304121b3c1788d8d00b20a54aa386d72ada0914958861b1206358c3148da110c6182c0428a43188255340128d4725fd1b3e51a80830a7a045c63287050d9e0a2c9f08dae8d9f020c1048207258e55940148a352b02045c63280590d9e23ec47e89032526219448d88632ac202141458295038236f42bd886709aa16ec0b395771ab5219e6f888671a69356e6ad8d49053234a26dec22d0b391b3e0419565146a560408b8c650a7a0a543674867853236b2367c0590412081c96380290d9e219c9f68dbd25ce4cfc9ea8dac9b7b15ec2be8f030cea117433784570cd219cc10483312ab1219e7e9805911ee218c042828b27da07041038d49038a077c6b38db3064206dc6de85f70e4255e2367c0590412081c96380291bb20a2c6d4957b10b6021436788f110ce558469982990f123792367c1c10412081c9638dd9262a135436785bb2af255dc2fb8d4d036e07146b5557ba526219498a95610d9e34cc99f82990af63792ab6c6750cde19a43398d8d1b0e0164aa392b10c36358c2008da0aacb0d4451a4d5b9b3637947e98d5a9bd74a4c421816309a9319667e820704120a446ca92c70a4d045e51a8c6519fa348410482070992045c122802505223654024884e98cb14f438281170e721cea4acc7891a01045e4ac8cef010633e467281170a7a28d433a845d040e115c334867304120a24aa38cf3258e3f4c284856f19ea33a42f68cfb0a8a171c78183311a020c046324959822e020c51a8675040e19a433982092b020a2c14a95471a2236c46d492c71fa614242b78dad0bda35246d985450b8e051c59b46278f1237aa08bca352aca33f2041c0830c4e33f451a866f0ce6140c14582952b0e36d46f0873910c255b2041c62719fa28d4690808308ba081c22b82091bea25641988117258e558a08bce0f1bea1c7467e8117005255ec29455838cde115cabfc61b106155ee02c820705220a54ac38d951bc2384cabd8d5703ae021442c93132af210042fb8d7507ce06faabdc20700920ec40fc818098e70a546f049598c4e020c7078a351a420824abd80fd1a75189e0418a350a7a117422887050c4e0bc44ac873b1a02082410392c708ba115c396872b0e52254c677833100920c0428d8ce91a0a33dc67a866f0cd219cc67d861f0bda171c3008c7292b3020c22b866f12b25556394883092b328d44ac845d0106115c19a850504fa0a2c6888db91b5e55ec697551f8662))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc67a411381d2348c022853d0e2e044c6bc88951642373a089c6d51bf2041c6db80e91a46117422b818d0aee34f403d857d112e373c19781130f324cb244bc04504120b8409a80ca8aef03a469180450412225c6e7812b0aed225e0338cff020e0a2c6db453d81d2348c022858b0cea19a4104856d01a60b846e788950a7a35e244ac1071b6e01a43e9c28b19fd14f60748d23008a162c33486750ada4d5407f8def0daa0144083818d0f3234f40948cff112e149c385853d04c51e6606b808900f51b5670681998e162252083c0e91a4601142c5810700e201ac03c80751a7a33fc6fc857d03320b846e78e0d0e16098c36a8799052a378a3cccd791bf219bc33486731fa60ecc28a8d591c3217bc70586210c06172466b46d581d2348c2c5819905c219d402286690ada05149aa453d805e3f4c1d98d591c3207143cc90048333011433a86690412034c3e9856c820f041c1048207048603a46918045004a19d4264858b1bf234f42be8a170cd24b1c2b680d305c21b844a9826327b2086c8608a82820f03a46918209008a162c3348675040e4b1c2b680d305c2090c01284c91bf21b844a9829904c6385c9ec857b2182342a074c0a901d234f4083853d1b6d041e0838cff051a38346f186d51fa6066236ac6d51c1914f6038853d10d70c6c6de46d581d234f405486d51b6e25ac03880828dab365c083828719fd0f7e1438db6820f03a469e80a90412019c7a9853c81d303a467f81070afa37e42868e0c820f03a467f81070b1619d433480a90ae619bc33983df00da01a46fc8d79080237bc04485170c4250d470544018a8a022459a43df81d233fc2c586750cd202a42b98207041210046f78545152e0f7a200c0a908ba081c228820910ce4b1c54b82f9017228fa1efca9b004a00f40ccc20b1ab103a608380d70b1619d433480a90ae61174228807d1be203a404182f7028201e457d8df881d337c40148053020e02642c586750cd202a42b980e91bc6066470b857f10d64a4c432839b1c1a10046f784bf0a8a2a5498a80bb0e0237ac15d8e1907be3562200c20704124b1c27f851500ea37e47058d7903a63d0a1cdc2931b2d06660748de31be200a40838099063a014c8668d1900ea37e46bc84c10afa0744042885b10b24c4c1cd819881d337c40148107013237cc074831d080234642608df881d337c401481070132385c706818f1bf21304074418fa5621cb4337867300f2186c94f85090c4503a62bf80531bf23d0c9cf887505fa23f46c793990daa03a40c78d79155301d41f38278831f19bc339818d0c16063c3148aa910851006029866f0ce61ccc18e92d11a32363c6bc86291bf21b542be84010c16240c6088aa910c6212c0c780849be7014c47d886b1c2e1ccc18e92d11a32363c6bc8df908021b52435c8fb10d6014c2bf80eb05fa346443a8df89be336dc03e810701ae02a42c5845d08ae38341438d970e1637cc6f8884d067204fc5834df1860a37c26f9c57f1be3213470b4de99bd22fec10b8b8e9bd308ac10d8b5a95f715f457d4dd9801203f26ebc21d17f136f61048ce980e203f251acce9146936e610b8aec9b431a3423a88069ab7375c1458dbe9a9f37441458db89a8f051c07c4d3f99ee349e2bf857d1bf534961038209011e024c0128d1f9a3e27564ea8217140d347e11595229a3301e47c74d0f9156239a57dcafb01722cd2682cd051a1e04040838cf89a1f33940868d1a9a0b339c68481191a7133ee22b866f105d33de33a866f0cd219cc69c8d3f0af634da678c403086533a6119821b15d9319610393c898af36d41458dcc985f0a546d448979b6e0a346f1430181060024678889719ce01c467e845108ba0c0417b80632a8d0c0667e8083112e339c039807119de01bc678845d08ae1c1462b8d0106620c049f78c2e98af3c0c67e4c2f99d633bc67b866f08ae116c3398d05080618a430583cd18ad225e041889719ee01dc6758cf100f233bc17f845701ae11741978c64912f225c67d9569010630bc03a8ceb01ae296467c81410afa512a632c0d714b204f41088adc985f225c67d84ed01ae33c4041845d08ae33bc197807b05fe339452c813d15ba082c10b8ce903da2b2244bc0d719ca33c452c8083001204f4617807519de551c144820b19fa33cc44b8ce8985f18ac276866f0ce633ac31082110c062baa52cc08314b2344c08a810319e2019c6984a598242046c0878ce500ce34224fdc21d13f526a64cc821b135128d6a948b308daf1b8437180248c4f55cc10b822b045a3002082cd1718ca3762041c0830c4e219c08246278c4e28d412182452a8904163138d21023e020c51a853d020a1b5a529d2d11ae90416aa18d3b020a081c22884570412082c6ab803d004a1b84529809506b207d425989a894a700f439f82070cd219cc04981830302168428e85eb0f8a1daa36bc627010628d429e86d714b2189c7078a3508ba115c19a8d3b0606294a52cc11f2a86020a529c6271c1e348408f8083146a1174228953f1f1e09f469d8df512a6160401f82f11b2a0b0461246d79c1e37b422e820708ae19a433982091b6a0cc4180954505121c4401f82631bc2009425e83b11c2217cc6ab85cb14b1189e08f851f0105047e29e8627023e3c0c6ff46cf8b76059cabb8d52823f14f436786750cd2020c12288670ade) (q (ReplayFast.packedGroup 6 0x37d23f4c21715cd189e04788950dae1dbc1b286271a491f7608f853d1aea2534aa58d211c0e19d433786690a0e14042b786c51bfe37b42a286b51816085c5ce47d3840e06d46ba4735840e06dc6ba453d840e115c22d870527de077c0db873b0a7a1cb4201453d886612c46bf4401807e0e6a0efc66f0ce61434290861e823f047c0ef86ed0dba002401d8083007a19bc334853d0276100428e938b0fd212c42b5d3590ad514f6004803b010600f401f84510cde19a422d840127161b1425887dd26711006004803d011e1b540e187e90a1614746a892851aa61f4c69441df823e002401d8083007a19bc33484010a7a1cd401d803d007e010433a845108b64d6451a929903bd1fa60e781c31aa914f6200811f007a00ec004853d010619a4337873589624e2c36a81c31ac11b56366934c8a7b1b6c08f80090076020c020867506da14f43b592990d9a28d229ec11f007a00fc020818d08a219bc22b866908b610d421983c50f8a09dc405840327161cd439487e90ca614f2200c08f023d077e0ef870d2671077e228845b0ed64ce400780112a5e10d208fc6750cd21b540ef811f129610044a6809512a622545418a970ade1b5c3b7836112a62a5c57d88950dae19d4334856f0ed6025410384510cde116c21a8d250d921f34405818307892bee337866909924fc46f4862719ee1b1469385211bfd1b5e10382090dad2a5e33786690a2e219c3628d1e95070d8c1b284b127f22a0c97f88670a024fc46ff8d3b0422349c5094a8388a219a43b8876f0e1a205a44ac20704121bbc378802488030224337811f12961b54036806b031a117422b86690ce628fc78185190a420ce4a1386210d8a0dac13f82e90802346c69c8e0502062252200c6750cd215bc22e845700d60ce403686cd15061f4c67b8d3508023422541cd371bf622561828894947f37fc69d8df50fa715f4a2a411f83be1b543e9811f00ce01ac0368897147e14840c6866f0ce61884a13827f0506000251fcf030e0a01b4035806727de28fa08fc7d303be1b540c6866f0ce6025408f81291506225c28685210c42509c13f8001050655bc6e54a8392a6117410384570412091430d827d004a0cd42648f030cde063433986291bfe37d469d8e130afa03b23e9c1df1506219c12287d2950701ac3e94a3f8cde0634339862908ae11741978dc91a62371c6d38dd11baa349c18289738c1631b244bd5451b991f4e28c95491b99077e36a845d08ae1c44131839b04c20ec41768a590106019c035832f03be146469d87d3265e020a44ad09515ba064c58546cf8e5e1e0a0efc2ed0106019c036845708ba01ac1978a59076212f433486730be6077c44a8f032aae02245848ac9160e34fc36748958106019c22b845d00d60cbc52c8d3b01121f4e987909483bf19d4334856f0106019c0368a591b9234c46898dc51b8e15f4200410583be041236ac5130a3a147c28394270a7b19cc33485ed0cde06343108d571bda37d40ef8e0687370b8ca62427f8ce619a42f6866f031a18846d98daf1b5a35240efc6030b8e07245d440e981d238040ef956b19fd077e0748e010a7a1b546fc805900fa0e6c6f781df1b2e00e431585290fa635e40e9827f010a0a1c1488db71b9e25ac0848d3c84ff01f436a839b0c5614a46fc8def03be365c381803908a219a442d885925264c4c9f484d927ce09fc70c85bb1c361c74383879f1c2e1f2440e88188fa701f436a839b0c5614a40ef8d97050e0a4c6db92b11bc51b5607486d51c01077e0748e0103be37e436ac5051c19077e0748e0103be14f6705851b1c19077e29e803f19fe01640248d59008a348c01381df0daa1e6608a80848dab14f401f84ed073618ac294870b19fe1b5442c453d9c1a03a4700851b1c161e6438582630766378c3f8853c8f3303a47008e0d0a3e33fc2828df9073637bc28d8e0b0e1638649f488ed0dab4c4c9f3853da7de386a1efc71512e50e6e0748e010a2238320c7caf301722c4a083c45d08a2082406680d1008a0bca074c0e90a7a146470640e999fe063c07483df1a7a33fc029810d020e365c016853d1bf215f41cd8de30daa4cfc14389031b6e3834431872d25a214540428d7903a6382a36ac71d0e4a1c8470b8db71c360c746c7439b873633fa074c3df020e03a4691858b08ba11441798145022515de1038209048a01e4012453d820e365c0748d230b1619d422e84510cd215b429e82f31b9e044c2bb955a8a7b162c33486750ada03a469182090a7a00ec09a80cc8a7b33fc706839b1bc614f42c586d50a490e6e083839a8dab0f7c69e810d1bde14f46fc857d020e365c01c8e1d08a219a42588de9038219447a1883b1c2e21b440d453d820e162c33486750ada03a4691853d0aee063c67f457788ba1144104803b026a0bcc069418f820e063c6cb453d8b1619a433a856d020e365c0748d2326aa00ec67f818f850e0a4c6db8e0d031e378a1efc0e91a4614f46e7812b020e365c942806719fe01c41ef453d820e365c0748d230b161174228833b05e6044c094955a822719d4334820901a2032c023856c820f03a4691858b0cea081c3348209008a041c6db8113258e15b49aa80d305c2373c29e81290fa514f60748d23041201142c586690cea081c08992c70ada034c1708dcf048600942648df9020e36dc22e84571a7a) (ReplayFast.packedGroup 6 0x219c004807100ea1f4c1cd84011bc228d469d8d751a42072c1088ac503f2213a433c9a10e6a140c287851b161243344338a83005a37d469d8a571c1d2a0e33a866f0cd219cc6c68d8b1a5a366c0178a5782123d0c2c087e8946b042408a8d0890cf143c103845108ae19a422d871107360b8c024886704be0dbc1e084b726c21b0c32795370daa06dc98549a18e6a143c28d889507360b8c024836f1342002443349a18a362254388825f08a2115c22d83c1096e37849b086c303c2193c36a48959b6a0a1c6ca486785c60dbc388825f073601140248675040e1144334953b084e10b425881b5102e4c2c3b892990da91cd628d8627823e33f227dc28d1b69100667e82931b2908860d78200823f13ec1108401040e19bc3348209023e2bec28f85190a421b143138867050a364403f86b503ca2a0c36a808b01224a1401287351a59219e334866f0d8a36cc6d886b503ca219a313c6750cd204d404980890ade189a433cdb1040e082454186d50116024494280251a5e1cd608889bc823f13ec3378669023e132428585070aee1b1401e808f01221b540f281d91aa9047e11093c300d6091427d811f0e6a219c52b89a1161222524d0c66f0cd204ec67a48958cde19a451a89a10a3e1b12433c11f044213ec39a93c300d60914433889516124fb44d04b0984120c6c07949a1840e082469d8df51c1e381c0f285811362268456848958442047c27d873500d619bc33488950076024436686c50a3e550c584489588a2047c03586d712a6225413e92df29a21db2584cd3b0206348239ad3c300d60914290851d10d61cd44338b21161234ec0888dfe9643147429082070ca219140db87dc9613081c1048b09004a00f404886d50fd2076469f8d529613266410e89bc8e6b01ac39a8a5719ae28d252bc06b048a081c1049359152e268604880248e6b147429086511bd234fc6ff44fb8442047c39a84fa92d7194451a47358e6a3782433c06b08a2531c047895304f91cd69e1806b08a219bc33492d912d634cc28f850d0a42377469386c51bbe044435a8aaf1682531c69244fb823e082427d8d3300ce28fc07a44fb823e08846f08da908ba081c22b820901ae1cd4034886709f60ba468a810314ae0ce46f283051342267c1058025007a353252bc66f0cd2147c290898d0d8a4b7c51a44fb88ba115c27d836a90cf035c6d4867508ba115c334813b026a377468a8a5716120ce46f283050afe29546128867017215bc6314a5782763774103820906c20d944c68de5060a15fc6f48a5714aa02340124735823e08846f0866f0cd235ac108873502762c8458480890a420d9467ac6c519ad2c866ee80d71b52117422b83391bca0c142bf8bd0961304d409d8d028e6b047c6b5821108b6115c1fc80d70442082439a81031a2a00ec4a5c2e901951cd608f8de11b52117422b8ae104d22b7427dcf030671088608f845d08ae088439a806700d60cbc27d8087129635ac6e18d331b52043c10882ff15b9252e39a84fb010e047c22d8457044201ac1fc8067001211442598b2119ea08444a58a590222043c3e98dc892972b8c2078ae089f71cd4036806b00ce115c08f84510966252c6f484fb1a76378458485811c1d13ee28f84fa99eb34bc1448d3092971cfc27d8457023e114425993590e6a019c22e806b065e19a43c186db0112147451a859f288e1daa44bc71105da098227dc457023e1144259866f0e6a01b40338de926b201ac00482070cd2116c0448a350d921b1432585210306225c6ff8d3b0e22098c69384fb07811cd61108457023e1144259845d0cde19a422d808300761cd44a9894b012a28fc09b8cd70d921b14290889727b209f41fe881d0669335e6928b7792b22dda4a5c08300761cd422b811f08a212cc103820919ae009412288970a42252a66bc457023e11442598a97012626a24acc21b12b1088622b811f08a212cc103820900d2020c01d873519ae225c1228e5f10ce0094264822103e2024c3e985228443132403482070cde19cc0db95730c3e19145bb8221043e2a3266bc069010600ec36b89530e752dde50582331455252e103866f0cd2082428f80930d8a28d44a58a83004a2cd610c8a2a9643359c14482851ad210046b14b099b5e0a246e34afb9b2a0a146da4a97843208bc505494b846228d23e9c56326a9047e4a5850d0fa6252c264811f03f6141c7038093040e19bc33482090d8a02440128a830d6a37fa541c9b914a70864513494b8fa6252c9428a3f825204bc041494b8fa6047c4a5809112a64fe24a5c11f03de07ec0fa80930fba144c33986690bda19bc3108d3b1c0e37d46ab8ded1aea171c1088603182d1f7651f8d748fa7022c08f453d88ae077e3378830823f117422b86690ce6047c29e81df00ce01ac0368069065e359c6b48d2b1ade0a0c17f8d751ac63c0c7e984bd1af614646a28d7d0be616046b685cb18d5077e29e811f040e020c01d809512a604dc39a87d30a321484a1387dd036e06d41f581de8fbb19cc33485ed0cde1b146b88d6d1ae6351435a93088fa7294c44b473585da343229ec53d023e117422b806700d601b40348d2b1ace35bc6ba8f031af60ce4182858117a2085c5bb453d823e19d433786690ce6253429e87350fa635d41f587dd0c3e145c28e86450ade37fc3668627250a1b5469d87e90afa))) (q (ReplayFast.packedGroup 6 0x537a427c58d2a611fa620e9506855708fc15540f7827203da1f1c03907c51f7623d94d08daf01a485143a988d2491a176c71105d90d9e1d4836686571c4c1954577899215da313c47b2981186e02693008ae3125c9778ef71059159632686c6837b1ab40de455986964ca229ec3650971140e29886830cc11006198833501364f2a1ebc46925290f563b492e885db01141768264874315642b2867687370f5c21e83d486cf054c7d2432b80963b82193ce311ed60a2c7b343039c5a0a0c715427f9e963d8c1438e2e80f3081c104807882031c349d840bb99fa040429e87290175074e03780fc823f086c65a410b80ce28fa082c0c70ed5040639380ba81d700649a240bba7f203a204cc16f02ce2b2a03cc243008a0092028c0092509009e0748027020a042c62b827f03ce020c03c8105021609fc38881e70106002413082bb023e098c1d983b118ae01c403a80510032296422e866f08ae19cc0e98df51aae34846ba8d3b0056071404c80eb02020cd470786291c260c0c4b94099813237d438884510cd2116c33985811c1e021439f933310b61eac40e8865102e0c9c05d427faac63732085c1050c4d03ae39f810508b619cc62b8733023e4b440e982911bea34ec6ba8d9500b2042c38881e70106348400c800900520264999826307620ecc6ab87ab038a363c17e836701d5074e0828dcc823f31cc6e6410589e6041408f81d303ce0c04041807500ee01bc7818d4f065609fc6e3828b1b5d0cae698828b1a5d09fe041806f08ae01d422e832f14b2160413f955716dd09fe09e8b06820b047c0e981e7060204146b4828b27da359a082c1d303ce020c08f845d08ae4fe4395872d0e4e01ec19881050a36351a082d3f908b6115c39684030cde1c9c0e9870503ce020c0048263023e0c0419583b31fa61014339872b0c521b9403186690bde0e6c200842d0742492c7ac827f0516371c6a581051b9510060ff8432874319bc334857125521daa1cdc1d3023e079c18093f90e5a356a195c32b185e369a195c28b051a370a0f3c045112d074e08f93ed01cd040622e84571b1e50f430d40e7aa8e369caa98d84804f03a4013870527de19bc22b87dc80a701341cd402781d2009c1cd8049008a355c1058d20804f047c67e811f0fa6079c00480711a76009c07f810110ea3482013c0e7004e047c3e980531aea381c0f380791bea01c469d8d95005a074c7a189a11c1d079e0738027023e1f4c0298d751b2a00b470381d300aa19bc339861b1c26188c0f38f5726264f9c94e8df483cf047c3e980ff161234ec080810d1a4237fc07bc2e90ac60342029c2070cde19cc03a8e5f07ce218430f81be804f047c01384011bc1009e08f84fb01ce1c441cd82e300920114013804d04be0e8407b8cfd1a76014c7038de11a4237b46ab81e70202021443188f7065614ec3b8845108b60f044058e14874313ec00490cd004e21ac42740e7823e19d433480e70a061b5c388839b05c60114026856f074213ec43587e889f713ec67e47e981ce1b5c1cd804d008a009c00480490a06047c86687e9109f33f47078dff1a7615fc68286750cd215bc0298de11a4237b46ab80990a8a12fc0ee8a95010a37ac42d47e98e224f8236bc11f0a061b5436b93ed1bc11b5e08f85030daa4fb420046d5909e33b4677828519e5140e073811f0cde115c28186d70c321b523eecf0310611b5e33a84510cd21c441cd82e3008a54ec026856f2852205c3b846d58cde19a43e9886b112a433436b84b10d921f744a58e0f1a7637fc086857f0fd21b524a5ccf91a02339c36a86cd0afe1fa23eec7d310d6225486686d703e610ac5c187dc8daf1b5c0f9894b19f234046738ceb022215fca25494b9a7637fc086896a8daf383c69d86d71bfd22563e9807900ea1f7243ac2091295140e33784570a0618663828f030c2f4fbc41845038c320ba428180090736039c08f86170fa518662818009073603fc08f86190fa601e403880751342383c69d8df51aea160443a88fd273238542588eff06d1186630c850300120e6c073811f0cea117422b86690e0a3c0c39d85150e5a15bc095833906d212c468387359b460a1c6df46198a0600241cd80e7023e08240698617184e1f4a30bc071027d140e073811f040e114422b866908b60824281889507360b8c02292c72a761cd41d0876f0ee21b9440b84b1027e21ac293929f0c92186430b8cf0912b140c073811f0412225439d85150dca254c39a876f06c20ba451ac0fd027d225608f87d3219a560a433c04b18c91b5e2bf8de88a07039c08f86db0e1e1c14388870d0dae1f4c281827c8fa7225467e47358cea19a4062856e8a070d8c29385030e6a192494f473588a2115c22d954b086610d41e2804302fe04fc329886b0fce100a281c645253d039e08f866f08ae1cd4073851b0a06100444a8de1219a55fa281c7d30b42140c28d80e70e6a04cc09c845d08a219bc22b86690e220b8c9fb876f0ee21b94433953b102e12c41b4957f0671219e52180ff08a213ec13e94c710ce078469d8df51e86383a433cddb1bca219c69940e78e6a1f4c09c80090736039c09980ff0a36140c44a80751bea35d40e589a11c1e3d0c69d49a18e660c749f848678b023d0c0e08de889f713ec6f0484f909e0a4c1468d80909f36a41438d868fa7047c28d87351342) (q (ReplayFast.packedGroup 6 0x125c23d8d870e0e1c1440a556582ae558aab0d5612aa1558e3d38384aac31b3424b94ed2a96558410c8c20aac31fa4aa9555b87fa55660c6821481ef03dc03f521588da1a1c90a4c7384d2104c63993e2aaaf09e4673807503f955563a5875725d20864605555384322f12aa8c22f04323002aa6c21917e9552e10c8be6aa8f08645eb5545a1f223349c7861b216a3e92aa1c7b1192153dea7b84b6a7ab11ac15f839107124f52aa0d0f9119a2052a98c7552a610e6623183988e3f1c7c3c7553f84960e52a9dc469100d54c63d98802901311bc404484782be0e621c6c8a7108e0e3416555299a4633543ab8c509a471d4c69143d589020f52a91c69719811e8e3d18b06aa3f120422f55078d2a13742ba54df85e21cfc388876aa9a3007400b80f2a9831f6c31787f6a97f1f6c63c54bb8dba1f2aa41c5af0fd552063db8ce0a8b31d2c17a5225891a48929d7c7e7275d51563d485b50709514e9738814a8971bcc0118384a88f006c00680cca817006c06641698f761a140b4940aa7ef1e8c9fb543d88de25ca943c16f250d50d601d80cca8670e041fe54298e961eb440d54278e9653ba6b8c49b1ae11ebe3d787b50db1501e0b787b707310c3e3d6830ea7d718bc9f553f78d2e1f3a224c8c108914fb63a5875725d2319a914d15324524542425c16102d6212a9eac8dd1316200a914c70d24514f4e388939ea79709d41974a839506261a9e4c38108bd4ec6156926905e6011602293a18e16098a9cfc03f04c50c3e125839686170c3c21f830aa7331c1c39d86e70f954d5638582f4a68b38bc33892f8a67322fc1cb53338e5a3402997c68d02de5162996c03d03014c3e36d87ca8bd353f4a208830809b01342f4530b8e0e1f2a984d3091902105c64d53098812103c6425287a50e0e62980c68d28154b9e17b82f32593011444752c78a0e188294ec66d0add4a1602280430779494621687dca48f11941654b078efe2c1a167c465059d48ee0048182a34711fc692881aa1970f0402483bea14716bc33b5095866a0cc40389350a00b007c00880ca9fe711fc3e28697103505fe274817f25453e9634a85750ce217ca7d0c1e91f1f383401f83bc9eaf3d5c94a4f638e0e1f247adc6e70e753d5e31c87b12639195e32b86109ea71c146c34f438e161c1c1e14eff8afa45a277bc19503223072770c6ed0dca1faa718c6410b5a38be26e92a29c5b1c343b6497991a625e270ed50d10561abc39b87ea866701d41994e1b848e09141984e1984ea520403783329c2f4e144014e138d5e20c2706c3bd1bd60982705c7110ed938162d686410d2a13742f54e018e0a1cec6ffc6e50ed937ee6fa8075065d37e60218045078537d619a832f1be71ccc9ec4df186d612e266fc63919bd25ae133896a9bdf37ac7f983bc9bdb25fc94a4deb877a1c541e04de5a70a20226f1c3bf08be092c14f82ca9a4b0efc3888d249bbf1c4493f4ddd80de06d26edc2a105913756246814c9ba31f6c2d5862f033a18426e7c37b10c1372e39395549b93421ca198e8a9b8b019c035832e9b8706aca404dbf88b20e9c1794dbd884210945ca4db79d2a444414390909b6b004401181829b67104c2128b889b6311f43e187651029211614a828b222d0aae15588449b5f1abc41d950c9b5b0dec1fc4da789f24fca6d1c03b012930be3f5881f185d363623e8d8c9b371f241df4d9780d206d230bc84d0c2d365622c82f09b231f241e2494b8e0a1c1c4a54d8d84b21c1c1df4d8b8e6e01c413e4d878e762134394882a9b0b16e433b4d81874a117a6bfd44129fa20aa6bec06b034935ee19a832f0e6635e603593d89a3f127468f4d639ac632b26b9c469100935c63f388309adf05f41e14d1f8f021dfc68f4d6d8b32334a6b5c7d5290535a63e28c249acf115417c4d6384d231f26b0c6650c41356e033806f03fd3566159845e9aaf06b427c86249aab09246904d538562117a6a8c75505420b2a6a7c77b19793536103837d2491352632482029a8f44c482383cb234535163d8863928a502cea489145016534fe469898a860f110c1834d3d80ea09f269cc69b0ced34de3e483c0950702c44848a8298cb1a5463240b38d121d6c0594d358912122c5eb4d338e7e0bca698cbd70ef6304a697c6db27a534b622f82b10f0534ae2088bf480071164227845d000534a65d7819d16c1349e5c48cab03262fd23d5c37f0f5534961df83c100920982691c755188534861be80249a3f11f4924926d06fe1bda68dc69509ba26842f54a958fca2a52689c3311a020cd2686c2b30671342e3348675022615ca684c0470a59000e936800308bd3416245848717e9340e02280629a0301c49ec4cff88be0e7c1784cf786fe117a67ac6df0db61faa4a5c94b078933ce22f926d05621bda590c47d164133c623e839f1eb533be02384ea99db09a48884ceb8a5a432c2914ce780d609e266bc2ad08fa009c92882f098e7110c1844c6589ba15b2631c0a1057130be32093f2984b13745b7c64f0be12c861798b09873e117a583c7810ded2bee1cf82f8952b1f8437b40b381662a0e2c8948a94af0ac40d14a438efe068a51fc7530b3248e44b949a18ce215b24b9c753297d25ae3ba83089297116417c4897874a0be244ac2f505f20ab41b6487591be22b2435c47527410af623582bc90cb016499f48618936) (ReplayFast.packedGroup 6 0x583e216934892471254491560d898e1334a0e4c41ab7a3102b05c2c11e615826357867684ab00e412a4abd95461d4c5614a9f953e1d4c55e56078d261daab02c9610f1954ce3489532ac07132c26686bb0d8219daa26c68d289a3682b00c363218157fe26584c70d2a16842b755fd8ef657e61a48794aa0f132ca8389b12bf226caafdc7b1252157e631b87b10d424a4235fc6bf0d72495aafbc47512e557d623b84b8abe7132426384cd0be217b43d686630fea1fec3ea86350c3e2aeaaf8c6e90dc21cea54dc5930b2e2a6a8bdc6ad24ad342601d8d089f4f45ec305901e87c30f847d3554f8db6553a43bc05510ed57be3e293ceabdb11cc3aa867f100d57ae34786c495572aac51380e514b554e63499538967f031c0a146318b562cfc3185189a312254226bc04909ad57a613e83faabcf0d6c4da4db993861d4c4d648998d9a44146dc8ad6847b08f43cd83cd0db2226413955e595e25544576821b1661260eac889830df7085c1158c0089a71bec2e2854309a5578e2cf8f58aa7311eca9c4ef985863be2af0c18329da0622aefc7570eaa2cf2aeec3a5201d2ea624c8ba884ab1c0c12a52c987664b22696c47d249234b23ccc2e11d8500a60148798a96f0b84681461390d2184a870c495296d42de85b90fb0b8a4382849d0a12126171484c55dba46e3682751c6950ae93a5e74b85c51d455766126841b20f9575e33886670bd5470e8f391fb0b8a470aaead5d51cca3a7c1428e78abab5754149828d20e5575684e82872231574e14a82932111136e34a85ea84ab095426d406b80d609f2ae8d1b921e60a148a3523b802a48eaae7c47b102954e641c8816a47b1a3c31f923c95f711f422c8afaa5231a3435b929112a11856a9c86150ed54f3e1bd8429279d35ce9918d72ab9b25844a455cb893a20aaae4c24d00fd24b64968976a8f7244ca3d41a38eba068aae3c7630f82206aae2c835253552169d487bb2909570e03892d89f5309ec13c86db1f51570612e825f00121b6c9ec4dd18d4e37426b4c17d1ad156a623395a8aadf123cab74a43856a290aadfc45d004e1d2c22882f6a70f12349c34e1b86925282200ce1b0801545e2349516a8f30bf4a3c54a588d65292acdc06f26d93a76acd8e9cab7b087411689c8ab771ec488e55b7ab6e034aadcc22d16a956de00d818292b31ac44ac55a988e256a2ac9c2332b252c2612b8b08ab6b004c00480d2833f05cc0cf51039d0e0a1c881495992b208cc5054f7b8e2613aa71bc123022238da758ceb102123deaad9c0130012032a677c56919dd1d2672f861e856f0adc3a455b188fe206aad7c45308960efaad6c155030539ce14182911ce50c461348310ab4f090cad355ab8c9e14aaad1c0712b454d2623b9348ab5311d461d540d801a0df40bb8e0c9d1716c4a064845908a3a2aad3c24705e556963a58026833f16d40cf55a3a9d606940a555a18e0e1c2c1df504d8fb64132882c21d0d621b341168ac4982f18cc31b8c169b7f11f46df4f0f88fe54bc40d4e259c4a3c3c08e81271c413a768429105050e3a22422c8451cee0a2474e559f8d3215b2acec1831c1936161be837f1b09566eacd8e7505063982acdc291051641baaccc0c50049565e1bd849b07f150361be940c833f0df40cf557f843a08ccabf559582fa07fa679c47d19e5564e10e8a069baf08cc6eb52f388fa4bcaac8c21d046608b45ab4cef8e1e33baac7c45308960f12ac0c4212b012c260bc804e8c7718ec584558d965a1ec45994ba9952a20c2584c6330c6e2ea21d5c3ab161150b61bd942cab1707fc1d88202aaef55dcac58285052639daac5d117050e3a72abbd09b20e20a347314e8ba20e3a2c146914eaa4f10141014d2180de01c46d64af1846208cca93435786ae2bc2611d26d1a42117a578d57718460d3c582435786ae2bc2ac4c6e70db61f226cdc2430492366aac3c63b0c6e2d721a3c63718350d161a28357068d0d1656e834515c50d1e1a38bcc9b371bd43718d9aab0b0cf45dd4f119e220b1c8425583890e0f42ac0c41317d54f8e24693e2aaff18cc5ff557d8c6e301a6f5c3c10f3e34de6f58d3695e30d141a68af0aaf71a7c49f55798de61ba43f55577868e0cf457b5573802a00240c4556f8d4e067410a556b8de61b843e7453d892e14f26c1c48d04d2360c9c355658f6609a48a54f1b9e36082c7e4453d88f214f232bc65711d5553612683511f3d4f3645888c92799552e76188cd271e0ffaaa1c42b0975509e3349427004d53465e2821716e1520634b92f5102d512e3ab80b905994c063d99300908f1eb4423527f88424552694c45f07b60cba18cc3ef0631349e6948d268f47512c3d14f198e0a49fa77bcef72902325277bc7b32a8503aea6880eb0ded34a677b8d2887e30fc4ab248cf919e5542712cf0f1c4a046c7434e239e3204740918e229e333c6408a8e989a6308bc54448cf81ee125c23c84b7249a12e4202833b2a8e1b3485594ed2a9a552c1b9848d04d234c4ab588cf07a21f543ed882d0d5e55b610c8c1caad7228445b829b02120c2a698c0f7249a08646985561911e098c388881481e7002c00480f481d703ac00f80f2aaab0e1422f555388f249d207bd5512ac211ec24b86cd2aa612e4a7695552a96559caa0824d01ee438aab4c6af2a1903de10c80af18263bec2ca80f6aacf)))) (q (q (ReplayFast.packedGroup 6 0x52541314f7f896a2cd49b18a978ca227624d4c4791efd12d637786e90f063e8400f8011019a12d454b89a8896b0ab424e86ef0dc2004423c835f05ee0bc43a5876b096a335c1314fa18dde1ba43c18fa1135211e41af92f115853ebe41a83d49f431bbc3748783046206ec348917b08a22a5c7bfc35f25e112d623d88350969248e1af89229e6f1bbc37084cb098e40142b783ff1b3b1a643b64b3583aa06ecade91c503aa2b0e0dd8999843a266255dc2312a0e270a559c0230de6125c41a847b249e53b4855838515192abe2348972951b1bbc00f84b908be0d9415c4a77857255524ccc231133129b6054884e8b0f1dd42c34a5f8cfe19f45534a4b8d5e55e250bc6a10d46285a515c6950be527a621384b6937b125c22f46298b1e14c486f41bb8c5206ec5464629893e2dda160c4110945099634387b724a907c62c7948a837718a4160826514be07c44de86e10dd206ec39d83491f7d26f637086e914be008c00c8011030207d4131827d0e7621ae1a48dc8889311241ca4629858212c4255833b04ca297c0f88a6d08da06ec37786e90dc221aa160c2c1158620d437086e90dde18a419d82c1158611ec1328a5f03e229b423681bb10d7008c00888cf155e1e0c4de877b06ca098c525824d054236747d79387030242ac53b462985822b0c41a84ba858307c437086f30ffe1f2c53687b303e229b437486e10e7610748d7426583e229b423681bb0dde1b8400886f30c5220d43e58ac30f664984346898910a6083c5158219137a0d8c43592df149609943b68755230e0b04877486b8c5220d45618c4103e229b40dd840508564c041b98a768c5312540f88a6d0c52493425c8a4b08f61fa4561462986c6233c4de44cd85420d0c43541f193d22cd462084770dd20064216949504fa07c41bd84930da636b455183651f4107c600c86e9292a09f452f842d156611dc3708a77082609a455d81f10fba2b0c46395ba83e3132426684970d5e2a8c30f81f10c512aee53b86e90de62aec3f587db223d27a659a8f3713d211dc0088c41085a4e6c8f184a915453cde0be8c40957b20d497d4aa38dd21b8400c8011298e12cc13e83650e760984abb49e9966a024c620494d9a5a20c20ddd61702be131c5518f7f037617c43d689e9084a0594536960715864624af941bb954627a40b28a6d00322af4b0a8a8d02be3dfcb0386e900461bcc29086411576070c105894d218229dc3f581bb0fb641524a6cac300321bbc370894d06ca1db4aff897d1e6d507ea0f87fa957b2af4b0bc9bd154608a44f44abd954627a40eb95f1154627a40af84c9098e149c2d08abd1efe0594b038a6c957b1bbc370876b157a3aeab0acaa3045627a280dcffd0522406a7c5c4771f15583604981fc95472a8c5bb5607898e13343e286970be5580e3d89460abcf104c134911ea9bb423483b828b1cd12a8e5518b35966a26f28afc835119d2a8e5518ac322be4944536816f29b92a8e0af87ff08ea2a8c6dc8ab302de29b4216949514be11dc55987ff0dc21bcc3e48d37252a0f0c2298987049612cc455833b06ca35445254db98dde1b8426586f3098e133434a85f30f964e6c1b28db9027238b42ba4aa3a2be2a8ca6ec64f15652a8e3ff8abd154611d4379815f0b7605bc536842d08ee525452f89730416261c455949314960d9493884531a6d478e23b842d29da12ec22983651c19471637486e10992131c8e2515f96ee457c515815f0dc21bcc26391e3070e05bc55987cb0be1478e536842d29b9457e0af915f156605bc8f1546188d2518292ec46f24ba4ea28f1ca2b23c65376945821913794a2e0498204a3c729b42168b76a38b024c39d8528a2bf131c26686970bd929963d88a64a17747142a48f2c9f170dec21383c094170dec213849307f124fe2c6893e93b32764505822b13913dfe559816713d129963d98a649da3193c0c44e33878a07e41df4db98dde1b8426584c70ada15bc174876c953b03947c549d98436085c4ec4a938cde1b1a0ead5f103a929f624b95e08207040c0848e28936b38cc08a8ed093630d7c94549ad81d2495a0eac9ad03aa1bbc37084c90022131c00f85230b3e513c3b589a9136229f4549875301d2580c06689b4936308bc4d449ad8992131c2d2852283ab20dc54e8fa70d261b2cb0381d501fe006400f80f5135a086451849ad8022007c07f80cd1efe1d4c10c8a1083ab20dc3658fa72c0e1a4c54e81d509760cec2c584c90032007c2d280f5135a270c4d88db908ea478c4b485811f113e9e41b94dc9b731d2c3138db89eff3d040818f88953b20dc4d9c59f0d9525f63a987551479075626484c70a46132400886f3098e075425884a5136603fc2948a9d12fa10acb0a93bd29ba198c41649b581623d024d9c4c900320044263801f0a52169454e897d03ea5854b0680f5133226d44d9862f1efd2a7626480190022131c29485a5012926ce2d289b283ab132400c8011098e14a42d2859f03aa0252533c373265d0756379842d085607bc0fa960d2ad654e4b0a93bd2ad6006437493d90dc2004413184c9153a299c3178a9f1f4e075485d4fa7850644ca54fcfa722bd299e37786e10ed6299caf38a9f0f6e461ab0ac4c9099a2ade3558620953b1bbc370876b153a26cc55b835b0ea645f2b09c7b71fd558463578620ac0f1bbc37085612c0d) (q (ReplayFast.packedGroup 6 0x4ca271bc707118d38ce39d95769b73062c4164db58fc61f7c37b46ef855a12d41b0832f24d21bbc1784d9d8d5a20dc24b882c9aab1abc4144d1f906611fc40b4cf38d5a1a4c416818b105d0bae2d286ca85b70b6c175845e9883024404580248023026c021801083171cbc40c873f031530ce71b8eb098471aac8694ba98d22168c3644b77834e06ac4ce4b358e660c741f0827a905720ac96e8497085d2c1e2ab93268023004482c4ac380222ea255dc01119e52ace0088f0e954700446aa4a9b8022308a54bc01129012a560088b06951b004468f40038022000a538c01115291006008840094cb0044aba4571802215c252fc011254d293e008952e94970044a344a3d80224d3a518c01125e919660088658831700440c546f780221bda012c011004921de017887694471a14a4241a5834a0ff413c4a1d943a1d543a98c2c943b322c3ab8c32942f1cb46bc4a1183aa53424fdc5ad0c7e17aa4fac01109320ab41bd90a91a9a0824adf9285004a34849e549ef892e384a4ecc459089e0ef2263c4c7254a086c5e249c9849a0b324cec011017e56624ccc5d51c7e070c72546ef80221c44aba4079802201e404146e9801a4e521eec20507ba07fa370c6e10dd23c9c2a18f1c8dd3151c2a491be8dc3479c79885452391047e6eb811f1815131e10e82331775075610e822d169d06ee231946a802300445bb81bb0ca2075225ac2ad06c20cd20ddc01113b10066357861e8023131c3778365092e26640dd84b50dd21b84008899d003249c44fd82630e760d240498dc8896b131c4cc84b513c2006462040238926272200fc4272599006626384b50dd2006424a835f055a1a74689401980460064008801f21a9278624a835f24f5276e21387dc939b20d497744c7898e26724e4c4270295270e4e19089213a0a5473249c393863a7c14891509387574c1478e8c93233afc143914092fb433c4be828f0506445a4bed14f050a441a379d4f70975131e26386ef93322b0a264c8eb0c664ed2263c4c90dde12c425484af098e04ec55146ef8032008c008801f09920d8c86a84c702761b8413084971b0e008c37995770fa610ac2168385132113262649543096a125c4178a4b0d37125c41544c9906a1322265c3511b91132626385a10126132c4be89990376297c37786e10eda004413084c70b161bccaf895710c56193c35b87c9128a132491b869b06a257b4844824d14e11a6e5328a4e8997266450b81ba899311dc2658e32898f267426384c90d36024caf885268d373cdc34d499d9332310234dc6e100221a6c4ce826100fd267637786e10ede1a6c4ce88352be21bbc370876f0d3625f48f8499d8022131c00f91ff01a642ec4ce8f2c935b3acc14391308d37266434d499d858e28f24ccc4b50aa9264625284ab06c62a324acc0c70add223603f8e7322051afe14882831ced1af6833907d0516396a34ec42b25bd132e2299270896b12d459a84cb0b16542434e86bd0d7e45ec34786511b6a162ca999509111a28c450e8a111392059c3a98ff4911b27642c595332a121b8400886f3003e086410b89ef13b626444f0875326c61ec406989cd01721f2479e46bd8cd205c454b469d8dde1b843a5876b0d22009c8bd469b953606ea265c4b50b161ba437084c9098e2b0c4ac8c40896b2cd425a8a9716ed12d625a86ef0dc226744d684cb13861a6c3b6847b102e55ac23d84970fba4dfc1d1942715191a6e4e186bd03761a0426589ad096a2cd431586ef0dd253bc34d89990d3a1adc3c189451566146c1b1924f246e25f44468461100d270e25a89c30dde1b846ce876e938719a433184cb135a267424b869b08f61f749bf95cf151a0e8cab5469b933a1af40dd84cb135a12d434d85a11333270c8ff46bd899626b425a8b350d7a27d437786ad1f7d1af637786e926fe1e0a265c9ad133a12d459a86ef0dc2132c26390050d7a2b0c31392990edd1af637786e10eda401424b80230022132c26395e1133206ec35686bd24ae15d44be80e88d7b1bbc370876d200a1a4435e897d1e56082c7f149f58dde1b843b686910d7a25f48ff49ad896a26744118837106a1a6c4fa84b50dde1b8441a876d133a208c41b869b200a2aec0dd469b8dde1b843b6869b12fa26b24fac837037656f437086e90992131c2d08958938708744fa87551461267624b84b5166a1bbc37084cb098e3dfc86f8837106a1db44ce89c324ae1144074897d0ada15d409c84b3188207e46dc49c38d2a06ec4e1821d1461270e0dd862b1882087432189f5142255ec511499d896a1bbc370876d03761dd48028ea312fa270c118899c9387270caf68aa7ac0a261a4e1c231138525f64be8a4f0eae2a9a86fcb3521be266432581ba9d47132c2638ea2a1bf2cd486f868f0c9e310286fcf7f0dde3efe37492570f0611449274f7f966a193c7bf4fa183f217ca7bfc6ad18812ace00884cb098e007c2b685750b42032a4acc09312b129965329316911b535c52744b59efe2ddc44684b51efe2cd437486e10992131c62092df03f6256639d8526911b1bbc3748782896b12d437786e9111a0d843c1488d896a3dfc7d081bb0dde1ba437085a10f0612744ac8c41111a2acc3b5488d855a1ba43708019002211e417b82f3025a22341974fa18dde1ba4228845d004e1d2c179878303761b8400889591882) (ReplayFast.packedGroup 6 0x26e2203c237132a101c10e89b8880f08dc4ca940f042e263a1ccc40706e60e6211bca0113fa34c407f82372a4928661188a52941b12541af8f969403125c41a847b284e49b2417c6ad105d27f6123824910663dfc24b847b284e117a4fbc9f7140e265411b8a2693ef27dc1138225134d27de54482231371272e0f781fb0c450b061608a60933710b452642c18236272a155c26904de0aaa08dc9c50436287c516868d0582121424d849d140227dc1a5841128c21eb43d8811b1cee2862160ca1f1a96086c16085a5145a1bc437586e30dea0924a8293310cd21a4450c87c915761dac50687b113fa3cac3a9816f1fe10b065168467093e1bc43718247049227c43b6835312761d544c580e911d2117c24182c1035e298a160c99b0582280250fc21b138a35043568a1f1b36194437886e30dea57ac36287c914321a443d8862f0ed628343a9920c9b3716946a54d918b4a357632886ca93030a843bd898112752716115821b13892a4e3348a929a97086c11789949a83086c5164ab58ef6473a555c5a31e6d2936124824314992a9609682f494df1a143d8862f1ae529a604981fe94c709141248243085236b42258a4d877a05f46cd4a3b8c8a1b2a519d027079a46424f5d5eb0d1e48c24f2c6ad2bd5272e1198a6882d30dcc0b4499b8916121c50042ff8fb64092161c2d10ae50afe15f814c826f0a847c84021892e008208dc7b313f9045e4f28a4d0ea628ea07bc5a50f990086122800f048e005c124801d01ee11ec22f802701063efc3a580d30c4e045c7f989cf14c612cc0948427065e005c0418129004e1d2c33a866f0ce600842d0959f0126140428b81b50c42381c31d8aab1a75045e07b800f003a005c123824908f6117c04180d31f7e091412180e7004e11ec334874b10361b8c37a87cf002e020c33a813709ba567a07bc6e30dea046c4cd89dd022e0bfc23b84ad01ee1f2c6ae82c31d323fdc0b28a6e858727ac3aa8217145903de4cd89dd05fe11dc6ae84ad022e046c37186f503f61f2c16189cb0be2146404985131f5a1b2c11880f685871b8c37a87cb001e090c00e8a33058528de3aa821d145928ce04980ca85ff27744cd811b0e96003c12380170492007422f86690cea020c7df80d3026e15b417f80930dc61bd43e5874b0cea3efc00b8083026e19a4007801d01a615b455a8d5d13d6091412185190a2e552470381db1a950bfe371800f00421bd41248243085a13740c18d90822f277417f842d022d0bfe4ee899b0dc609140078247002e1bd41248aa508be020c7df87cb02520cbc5198a371ba636ec17f8d409abb003c01081f503012a9625686e3048a1bd412187cb146e463c8a5828321f527963aa875715490b0e16182c7058a4232161cf0105863c5a4cdc11b13ca266c6ae4d9f9e0a38841438eee933711dc4cd8245048628dc6db82c31cd60a2c83d4d5d93ca12e255ac021001e06041218dd31aba367c1618eb293cb091c12489e508be298e121824501cd291e39d897c93cb12b44eec243048a25f44e7c6eb0dc61cea4e5cab50f66298a08dc02724da046c4e584ad0de21b8c12282430eda57524e5c477133628dc1a88245048636da4cdc6e30dea1f2c122824307235374721910d050e3a421c7c6bf1b91046e013926d023611dc371800f00421bd4121838f095a0e444e787cb0a32148428f80930d9606044cd89cb0be227744f28e4f02ca09347d849dd845a090c4ee824d216d273e013926d08ee046c1c784ad0722273c7e38fe29397291c11689ca9fc72934371800f00421bd43e587b3012606047598fec9f8f09347e2c24321d5273e049899b88ee273c10b89fc87230e444cd4fad93461b8c37a8243049a1f2c4df90e68723268c37186f504861f2c12689bf21f50e3e1c789a3083a0e421c7c38f07231bc4371824504861db484e9119050645421c7c245048625f437886e30dea1db49858093001e00840c0838f0a420e421c7c24303b2273c1c7839321dd0e461218fe9072207944e74f3d8d7a3a0414390fc87233f2c7f883911f59046e013926d08ee1b8c37a87cb001e007407f80cb0de21db408d8f15230e02bc51b411b8de21b8c3b686f50f96046c1aa8a371e792afe55f8755148d3efe0078017003a032c0414f97848e092423c95a72b4a117a727ca690f662afa4dfc9bf0f66268a520d5931481390e14882831cf938fe72181db03c6079471f4e439c9e3a6c0ec8e429c9f07840eb8fc69c7738ec72781cb03ae3e5a727ce3b1c86070c7274e3b83b6078c0e78e3a859f261c4c588ab11d20b3c21f84a29eff03fc787822f140d3cde34893d69e5b086451689b58eaa27c2081c10313693cae00780210d1e062252ac6a914a93c3e10d8219134d2956298892a9427284c4fb80db14a90c161828a5494df1d545374a37946e1ecc52649eb939e1ecc4f54eb3946e05944e54a1381b203745094e998eaa27aa55aca6f0f6e2ad2726c44b07f1298e3d88a629c8329c496e47c58b1e4f722b3c7c50acd2be639588408fdf1fbc8d387ed23691fbe3f787f124190776aef8af90ea62c0a0e3c6372bf507160e28e4d205607747ca41c5838a39040e88fc4838b071c0e28e9894cb0cd4532832e9d6356fc22f40cd802600240664ea3833a10343ed848f248939de0be923c9ce71ff434288d683470ad40d14e5b867e))) (q (ReplayFast.packedGroup 6 0x18346e887d513a606f46ce883313ae27b43fe83d70d0a518a4e8c6870986131473989ed0d26248425f85cd0f5a1edc68f89d094b711dc99d431d87d20c744184a53893a1134227840314a3207419c49418de22502527d1b31d7e0a348a04a4d8986131446b49fd892e11ec34c89fc94973a541469110948f1814300902894830acc0534a3994723a6c143909894730a141468e60946f41bc1499114946301249d04a2d855a0ce250fc49d06c249ea50cd029206618048164a138252368a503c70d0e82090a007c00f1e091bbe00786ee9403003c70e49fd801e287a4fac00f148d27c60078a5293bb003c52d49cf801e298a008c00f002127160078e40937f003c62049b5801e2dda4d6c00f1b69062e007818a933f003c4cf49a7801e27d24cec00f133925060078ac28def003c55946f5801e2a5a378c00f15291bae0078a708ae3003c2b846e3801e297a32cc00f149d101e0078a4a860b003c4a04247801e28c2122c00f0cb1090e00786f6804b003c012423785b6098208dd3e5102d045e594802184362b92007c00f0042101c4e240218042003e00789dc8043273c1218245001e008408b8dc90126352a010c021080e046c21486eb14e608dc528849d001e09141238331103a090c6e49107230607bc1e69020846f003c12293188237101c08d802186a2008208dc6e30dea08dc3e5811b001e09141218a8f0de20e440498304880f1bac00784a7080d08de00782450486273c6e48093046d046e4d3849f0dd6046c41d49a7893e27f437549a3852239fa4cdc28b1cd50c0e181828b05223d224cac289051e395a375c00f0dd61b8c526482f8b42051a378c7b314c10c167878a06822f0d4c010401da2760a1c75d4017849a0e72007c00f0de21bac37182450486005c1b183650f0620bc182801d132a1db44cd81170f0a16844d6807e860b20bc37886eb001e005c1b1878306ca1b8c09d812f14021db44d1824523fe488c7c491470afe0c124d1c00f002e0d9437186f114021db409a813b105e1bac1b18783022e268c2b9866d25dd268e007801706ca280408b8691134520be378800f002e0d9437184b1095e12a4500882f0eda26d409d8135134e49b24dac6e30dd609141218e32934f19d40138573022d00765008017934e26d45038a7f0de21bac3718017003a26fc3c18a5101fa03943bd873b1f01269e4d38a40937f26d40078361147229043568a7f06762a3c4df8775138a258c2c5858f14f21944a3749bf936a003c1b08a39151e1d5437186f10eda12743758245048e090c19c812f0e7626f689d8ebb050e438a2ecc7550bb126e63bd8a9c936b290408d89a7801e20cca84813b134d17662c9867f0bb11dbe40b86990edd269e37586e30486091439d899093472afc4d1821d13e1268e51b8abe93370914121914721e60a1c7624995848a090c8a490f7050e3b1a4c8c99121d520be334926c8e6b19fc9da93a887531084b01409588fa50b2007c095001e08dc10c8a2c812b02547bf800e858312744174105930a262c46088e9291903ae20c846907524c1c21e9342812b08dc37186f1012a11e43b684af0956003c12282431e5a574204ac9bd0dea1b8c37880950dd603ac24b800f020a12c45098d42820b12dc41b8a18812b025411b86f10dc60d7c3b689bd136a03a204ac219001f003c04a89a7094a12ac25882450486265493686690cde1cd4683821d271626e204ac2370209003e11b82c1046e1bac37186f5134612bc00789bd0e761f2c4df8e10801f12bc11b8245001e005c12189bd1336025436a49a393463e4623b92749347268c37586e30e7610748d94f378cd2117a795cec3009217c2782ca5f25551d265c187489e031a6440d4829a88253f44144aa38c8a4e421f9c25715450fb61f983ed08bd3ace3958e9980ee4a7a583c0a9027915863b58561160d39be40581009c9f0e04a7c458781ae161a721c67f0f664c8c47543db87ce0f6c0ae4e1d840e292cadf46ef89320ab4197827509021bbc525820727911bbe2408499055a56fc96786ee9c0f1abc70345678c86159a132c16f04c9381e0d793ae9a630d0c6984c238c7e308a00fc493003d27ee34789fa9ba711fcaf74dbb8d32571a6dcc70726f5000e22a80029b371c2c9cf4a578ec2295a694c49127990e36235838c858f0b1c9ea4c73893234a23d1c48d18e5092612487a29b0b127470e4d5188b636126a0c46b2a6134c62398d5099e71014abb4a8984625542531c6af25c6068c6da4a5b8d5e36d44164a538d5e291e23d8497143f20d46dc89cc941b20ec94d49f78b6217b24eac381034e4dba4cfc83319e5263e24087692755008619d8a1f00410b064d381058236263a010c34900420cec160810514a628341ad899e85830cec37886eb0dc609141238243089611e423e8a5b065e27541608a41138a0bbc3b586910b461ab40a386c503f6291a4eac9f702362752160c24305ea0b0437186f5018e04b4520811b151e29e453f87cb0ea6163c3d991fa94b72944119811b14b5294e4fb8f0f0236281a4dec247049226f24eac35b134d008619d802106b228e2082c6f10dc6091c12182f1020a569a4e2c9c513a9287e37586e3143e293639d82451f8a289e8c282832281287e50089fd9066290235ec6bd05060a4473744079f2e008211bc237080e352c4d3498f8466) (q (ReplayFast.packedGroup 6 0x2bac262847906be174410e8b488ba32c2ca8185551b3a20dc58b872f21562c8c13d92c32ac916ce575856516962bfc2b88aeb043a2d242aa88370eea131419d89630b1635722b8caeb042e2b522b2c21b165d13162628b2f04362baa2a9c93b2466542a262c4c525e209149dd847716962bfc3f48b16898b2d24261c21d15d512e635688370ac907160e2821d142a154c0e2821d0466282424b8231132e08b44e38681098a130c49a866111b222ac4c484b9145e11d49308951252a27fc3d68a1b085a52549388d6f13f20d941258d3113e512e62a981c5043a08cc50484970462265c11689c7106a11eca76937f097242ac4ff89f906ca280c236837313e6123415088dc8aa7071410e82331412125c1188997045a271c3fe8a2f106a11ec9bf90ab1afe27e450182691b810d9e34b824710250716306860f1582071455889c1151611ec24b8835096e154c4f3842d085629ac1b38a748aa7183455944c188060e0c37844bf8d2e205c409844d0ec61d7437589c526a61bc2211c47b29990716306860f1582071455c8aad0d4a2704545847b106a4bec5148a6b084629d4855821713cd108e26284c10fb606749478ea287b3126c3f08830873716cc3d541c58c1a183c56084230c1a0714357882d092e29320e2c60d0fce29d40e28a6b06ce0f620e2c39b03890f6654e8ab0873718343078ac108fe1f7c3f186af08ce11c45458a4913e2125c41a86691b6215c455d88151b7e233c1b289ba838b18343078ac108fe071430e87e307360f644d68659097e2054211c83514990f6630686af0c1e2b0456189170c1a183c56084c109861dd440e873f25d22ab4550858f0b061aa4514439b8c1a183c560847f038a06343f38a750faa234c1cd8b77104e062c3bf87450cd2297422f848d06e209a41ec439b91a623a4306860f158211fc0e2861d031a1f9c53a87e30faa26b432c84bf102a207441a8a8b0846121c2ac822f0736542c52e89bb04ce287c52444bf897e130438787052379071630687e714ea1f7c3f1860f158212fc2618abf15621a1c5bb881d038a26b41b38a6b08fe36c432c818b1492205434c84710e962a8446780b91376154c48688af2926270452e937f15150d9e343846d06e61edc206816f28be17420e2c81d0c1a2ac4343860f15821b7439f81c50f9e573c52641c58c1a233c4dd877f14ba2ab43a2873f104e183c56084bf098611fc0c5881525d219a4550845f0b1e0d9c0e28a4908e202e43ab854d10ea524a0e2c3a70746183417c8dbf026a04e40e281fd13cd2dde30686af0c1e2b04561c9cd1499270630689c0957f183454ec60f15821abc4fa8a4d9516270610d8a288c1f1834514860d0c1e086c54546138ef61244a70460f8d1a1ff43068a9d1572183c4f389c11451183e3068a9d15722afc4dd8ac314ea183c3538a288c1f10ac34687fd098a130c46d897f0c1e063430987d5149a18ac04982028c271a34306802311d629aa307c68d098613143fe88db12fe11d4309860f0fda2012561c60d0fb628a4353819d0c252afe30682191451184e34687fd098a13042618612953b183454e8aac8ba312fc262816f0ba12a763068a9d13ce2ace10b8a28953b125c23a868d0ffa183426284c31452086435489bb11b625fc94a895111d62ac43d68a6b0c8605f421692710be235bc1b28ec2953316849a24a978b5a1374717852502f605d427c8025133a14d497c418b903a062a50ac6a11429108e3068405082210642118a7514d6373c4f3493f8d4224fa54ac6af13f92a462c986b6950b10ac3ee49f58d2e27d2540c2690735293626284c1149929ee348817094e31a4c41c86c68c1f1314260860e94c71b8c01284e90bd924ae05c892a949b29347ae4a2191be2592507c58f0b0526ae3ba946c925312744cf4891869611a42c789d68c1b1ab449485a51356183425f84c5098654243e68a2f14361a1444883d70f6218ac4c2898714f217844848a0f0ba21d4c105855293af1dec4b449298c1a24a44cb49d386f610a44304929845e26aa307ca4d1252183a4d5c9d7135618344cb85a514c628bc35688370f9a1b2c51d8a1b0c5628844e986a51429298e12289d78c1a28224d5c9ab14e2275ca1c8a910d5a29e45318a7a93af26ac53886510452275a538c8370c1a1b2c3288229138d298e25f84c30b3227b24e8c64b0d8d26ae30689ab0b3e1834507858b0c1a12fc261868b016215344848987145e11d4a3e49ab848a2822377c3610ddd18364d5860d289d270626284c30d4e18d446b892913a126ae4e0821b0c1a26ac52fc6ad14f126be3489370935726ac2d289af0c1a1b2c35688370f9a2a1423a8a80935f18342d28a5f0d9526ae5388a63135e163c2ca89aa935f2a642cc89ae94c72a545318a7a94e31aa45384a958ffa12fc26284c30d12236c4829444951f1d4ca8b4a818ffa1314261868514ff236c6f64a798d224aa2539c7e70c49270610d8a91106e183436585a504322702531c68d0ffa1314261893510a2298c538c219135d298e26084c32966160a530c83723f9297e3548837150127b63a9944c912312fc26287b10d0a22441eb49e382be07fa306c62b0c8a192c32882170c19274e34289d293bf126c4cf49d3897e131426187fd0f62497c49b49d1898a13040c9860e8c1b131426084c313c6277c35389d11252) (ReplayFast.packedGroup 6 0xbc4179809f101e19da73ec28b228139d65c1872d0a4d39ce34a84e70bd90e9e23c82e305a60e9ca77881508be096c12b93f6874f0b8c16983a72ac139c651e82f0874f0e9c40a4e6b892e2772699c2b11a6539a624992ce9cc307bc0f5804f13f10cde36783369cbb203c3af90e49caf009c52c81078e96041a727c7b7183539060d78a729c671c149aa4e1d8cc64ee20aec45902ba28f2705c6650cc618826b8c6af1ae137e629585250e1221326f7c70927dd37b621680449b9f0abc0534281850218826e0c2f719061daa66fc1b11c9d06d69cb80cd036931c606c8c7098db117c63695630c4506d6a0581b4947308141958528946f337c51c8a369b7f36fc6e08cdf1b9e0a1473885c51cf9373e73485c51cb93706149828d20ee41bc2e290689b7f424c6df8a39050e3a5a6dfd11d222a17148894db580823dea6d8c07f233a0a1489643a7874e117a6b6c35f055a11e4a0a89b08a831b6c2a04d578ce631b26a8d16b23e2352e3c391f298e3036c6384d07840e4b0267bd0c705e9337e51c8e74991f0a2473f4c8385ee1c441784761a59e1d82636d45508bd31ae32193f2901349f44044c4b90aa253a620c0e51655159e34b856696ef11f49294b4b8d5e1d7c3b28a8d135a4b8a4d0c66513412d260be8e30965f33dc1214b15903a2c52591c7c709b52c5e34c86f6962b295c4d64b0b8f7a2bfe37889ce95d713a406483fe95ab010402581fe9587012c0c4409981322b4c0b28b14958314ac2928abf8e1213aa55cc2ad27e9012617b82f5009228f2559c6db0dbe1b741c293049563036406d8c6a955b2a3420041b3836606c40124aa1a706321c3d88c82953b0e1437393d890e3199443843d795d22b8c1eb8aee951718dc574489788b2225a3b0c7670ec2090a541d3a1009a14a22e7c7b10b9d136e27384da93f306b44fc406d835a188403681fe94f70e04a8f4a6b8c6e2ff250dc21d143528a620993e2943708c435895e508f2226424b8a1b055a0d7c96f89c10d3a255c2028adf15c22bbc573846d24c21ecc1b986a10b2626149979301252223049908ae902be18ac1cb87f50b5a092c3ea8e2f05e2355c5358df4943708c435895e50d5e125c44c8add14362bbc41a89f50fba5714a76882d15d210145708adf0faa18dc4bc4a1b84622b7435895e5113228a42168adf0692286a514c23115ba1ac4af286af092e226423c82bb09660cec50d8adf14522b84209826904aa2936a2094fd13dd286e93087b3083a26144c3932112c2286c35a87fa9493164c57349798f6e0dcc5c5897927c528bea208f7294531f9c0d78022944719fc350877b0d6e57343ca4a1b8f6610743ca87f50eea1f544f7454b8a62544c2a549f9835200924f9c947083a43c249cc649127126a620e931c934728f422f4939804a26fca88465b8d42163433d440b8cb6288a0b4c40b02d11f864d1907a8cc31e643a8924d0d621e6426180cb07aa24e42d386608f331d4441a80ca8cc3130c33080f91ef918ee31d8cdf175d1d46261822f14511d062cf84dd0c9614921e3c381278d094e3a882530599001e1e380068d871dec9c045b98eca1d7c12144b98ef61f12065c0cb06b6130a065c0cb0986086460f40cb943627e424a89f30fc2130c52489a9019649c42dc40cb8d221f8425c84c3019616e610c8bc30fd22f922abc6df268d032e24a87e1098611dc21694ed0aae032c3d68951130a26249908853145e057c10c8def0e820dec3158b8b17e5032e34884c31bf2032c00d8209056614d467b85b90d8629ec2b687990786057c5179279149929ee34886bb0ced1b0e3a581e71b420f0c4c4815f10a628ba2abc5570f5a4d844a8898910a628bc0af87410d860ffc761871327391d061028f8f06f60df43a045578aae29344c48853145e057ca3283c307823b0c1be87410d860ffa3a0c201040a01a40df45578d221d2c6928da11312214c2ab8a2f02be0f0c7618e0b0e8215ba517c4750d1a28ba2abc6910d76155a517c20f043228ba4d4ca1b13f226a44f94a7586be0ab423c89b105e21c4426b804d0be129ae066935094bb431497349f99492286c4fc89f2945f02bc5e149f98fc21a4426186ad106e540c36380f90cc219344fc8a2e949b4a0c49d8c4a9493286c4f984c30aaa1dd423a93bf04323022517c7731f19286e4f987e11436130a514c21917fd286e11786ad1976194450a8a791965285623a868d0ea62a0c4b94a098c9a57aa2abc5571aa1280e208855893ff194453c49f98f661ec464749f389861744ab649e79276271e9c2895493830d7cb0749bb909223624cbc41d0ff5258e1348d87228119863308bd501ba304216fc2d305be117a49cc59b1ad90aae342953a838b0714155423d838a08f23d7c1c50f5d212e0e2884a800f0714003483d838a20f246cc1c512711b660e286d8907f071441f4849838a2122421c1c510851f863f084c304322d7a469c59f14f521d634287bb10111f8611484c28f5714442f5466181b2036c6364655a3ce39bc8f5460f899e1732306c77b01ba19521c6d2370ffa0e3498f45d988e617622e8c231098515c631c87b1263a4a0a2b2c26904ab445c6e5873b0e0a1c1c384870b2232447488990670ea61ecc3d88254898b1ec49ff44c395d6159426285710986503c5a445b3a9921074a6944c595d615942d98b4b0ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127435287db2b06099c50f8587065d2b6632190d2959f02e461c46559b96443439d42418ff618143fa423f847e09040a641a18342195450e8ace95a710c425d4acf95a62b3c10c8b5895a709142aa883716e62b643ba8ad30d121d4c3d88b6b10024d6c4c3833b293d2dce34786ad106e27425b6c6a520012dae3b880d121f63d0256ccad904322d8a569cb5d04322b4a5b4c265284a488250eca1d0caa068441b85a51475287632a81a126c619540d08b6b17362da412284971b3a20dc5cf87d512761a344c285e10b4a05c43658b6d0d1e18ac1058a1d17312db61228b9f106e05c4365868f0c56173c5cc4b6b96e620dc5b585a51b3a1f5441b84970ffe1dc40b886cb0d1e18ac5b6924f08ee1dcc5bc8b811e5a54825bcc7ff14392dae3ff87711e5a2dac2c785a523fd2dae05c8b6a96e709142aa86ad1b3a2ec45b98b63174e1dd43ea8f2d0d1602e435381f1120a243c48987c5042252242d287cd17592db65c68b6d16f23cb4afb847529392e366ce87d5106e125c50ec7b10ee252d49418405131212dc4298477242a1dcc50e92268b9f16ac2e74a7f8b5629fa1a6c34d0842128a32ac65503412a9e3bd875308ea2a9c4034a298d4a54624b3d5f912ce23a421085588cab15ac3568d0f16ae28a45c687530d121ff46d0897f130e24245c785310b1e1aa4a2488db0b4a2e342c787530f9a2e443d885ab0b7a2e4c32286550d95343e5148d0f04362d6c2c785a50d5a1d4c34487cd16ba1ec41ac93fea22b086c5a850fd817207c256bcad72925343e10d8b58973b0d2c1a18b6695af343c72d4a298fbe2e5c4cfc21b16c51f7e2d29508886f11fc4cf4307882609a45408a2904220c1a16dc7a124a906865ce82db15ae06845d9835b086d06864c182db034110de23a8a3e85b7260c0598479173a0d9421b8495055a4b7c202868b174a0c0c5d9875308ea57dc0138985130e230448481f10152082c4d88cff05e22e1412587df05b510de4c180b3173a2dec5d2830317661dec2c783490ea60d944b48793087610dc237895b170a22c4860915e8167260c5ce8b7121fa2b5c4678835016543f65b890fd13060d8c4ab8bb308e62e743ab8973222a261a87ecb7116f62e743ab868b08e202e4a4988ad11be43f28afd4e317113efe2c786a91f7d02ce5d280b3176506f637581bca263229c94b41a1a2be2b5a003c007034144b61b09268a2431bac418511d86f60f1288ac961174a163ca8e51138f1e151cafc510d89021d94383881a8aef0d84500800906c20ab422b8a010aee50ba53dc2ad093229ea881c52d0e56149287ec1f1174943ee05880b9158d390e3ed8e4292d7126c418896b080543c61598024a1cb010cadb4ddb867a376a187c2f3061e206a86fc42703ed41de1599076a1ab118c1a6824d248e110c1ca50cf8046007c03a81b6a18f09dc4f050bba0ce25224e4c35113911d6e1a0875aa12709341a88755211131ce12682ca958b02e44274017883e11ac00b4341ab22087411683410d6231cc50d8ac5169e43548494c73843a08b41a086b118e6424e8678b6298e708741168c73169e1d5c2cb90c698e70d04849821d045a0d045ad847906c62d8c3a98da1004e261c48492df109e31cc05490baa1ab02cc5ad50cf88f620d49278898a18f57b48338986a1774b7c67f843098e72ae4156849d1ae231cc967838101e240b681686f0a16f0d4412690889a031abc971946d143e1f8c6805093906a16e283dc753189141de24c933a969702e456d4aad81de03c401247df86e20e522dcc49d0d5e543441687df0f020ab41b0848110de16e4a29486f890212741b082ad1a9a21bc33480272b7e1d2c061922f1036100412c87bf0de121be24e8361055a2d2c437922f01860964556506f88364e32834c7ad0ff5419e4b0951ca0b3165c819c7572a3940b62038c82a0571ecca3b4fad922a22e2564c77b068617624fad31d11d50d061a0875b845a08745ac4341ab2227d450d875b068208b41188ac88683286c1168fad06823e5a3adc36b12ad0d0633e84730eb6201c1a08987121202e44278ad093eb27d4814c22d262127d635795910d6240a44fa895706ca284410e95871fd311c405c87571fd140a6116821d16c640162cb95f70ea6261c4b08ff186921e5a7f4c5970cba22b4a494fe3891a53927e3c98712c257e27e2c34912d13efe1a182a1092214c43bd94c28cbb19f448a88df0cb92b2e1188aca9f6308745a94fad84622b1a7cbc23115b13e3621887dc9eff08c45774a238692288a7aec59318090c7618e85389e931ccc69e4f2d8ea61d5c5b947478ea61d5c5e3425b880e16e417b82f5056228f412d824285030a0430f431d8e8e117a181c8350a7908f624e831c846f1c4411b406180c208f213fc30304fd352e3c58d4a9b030edc6c0489788fa225a52dc49314b5198650d86609427019c5094f0f86be4d2272bc0ff1cad33fe96f82ad092a0d7cadf847919fd071611f81c493030d0c4c042c78ffa0b1a167c465059d08f6391823c934f11f44d34f058b26165c6574ec7855e0ac429c46a38d421a8c5fd4e5b88ca396a752c4e5009d0ade29b82b69d3719049d64c8f903a344a083c027020e56fa525ca4b22aa44841458ea49497292c14a8c8e93d3124c4f44e978d5e4a6c4144e7f808213aa699cf031029203e6998782813f) (q (ReplayFast.packedGroup 6 0x2fd424f8c1d0fb624f40c680930c9e10bc101406184360a9424f809f16c21a641a9846705462f9c0308419035e35c43f38e070eea3064343816f0f6e532446188c5117e2584429896f0f2a1e3c10787fb0b161d2c054862b05850a8e34c842906f6468c23f849d0f861962030c2a50436307424f809f16c20d4c2338be7083201845cc843f087a062c60c82a301e20b2604985a10c9e1374a9542a3983a2f9c0c58c19049a024c54682a3069a08f445d80a9271e0b247b088a9103e208c44f8a6524dd0a8e5f3824d1826127445d80a9059222a4453889f11824c844ae8297072a10ec133815f054508f6260826707d208f414b92e3028a227c3ba858b12be1e52260c49d09821134529840311160d9a260c49d1b76235c26092e2869b193c101418b84ca51747a44061854a086c5f38c1d16c2127c04f869908ce238c47388e5114e22fc49088a112c24c841328c1900c203bc078818b0dc626d40d38025011a13a402788cd148615d47d2866d0f7a1c544a0406184360a9424f809f183a2f9c471892104ca306460988e71142258445388bf08322d841a9824d053a0a5c03e8a8d00c10a9610d835308ce2d845eb82a1054a0d345fa8c1314061dec47088b11fc50d363578489035e1f9c4e98e0717ce306420c8b7911c2238c45888bf12d60dc47a442a584362f5c5b0849f013e119c60e834d17ea0a9469587db1406239499086f59ad2306431787f8869b086c60e8bd7054212245b0835308ce0a946e98429183216ac3178c130ef61a9418788e106990c3e24d88b112260c2413395971ad64b32152c21b17ce2f5c2448b99043630745eb849f013e238c47388a712422584609877b17ce0a841a9846704ca30642d08b17049a0b220c5c0f101de1b8c20c8a25093a0d4c1268297053a099c03e805703160a8e3a58ad68317093420c83530e3e491ca5290d5054a0a8c3da830e80c3099c17e869900c21bd41b38a531b76062c46b926e86cf290c25f83670f821e044e24061849a10641a9874b11162334923843b294a0a947a28f5f0f6a01821eccff907b12c5e054878f0e9613741ff49cf87fe15cc274853500490e6e4e7875d0ec62bfc4d687bf0735273e34c95b114862c5c3e18781139d2c2e2d686990bde39cc58544db8f82136a5c6c0e50ef655bca5493808cb31efc46b86f1259a068c13b865895af07fc31587f90ff61f543d68403089a3c02546c9b51177168409f46f58832126c0af88bb2992113422787ad0672204c40e8a5303d60fea0c5cdbb0d321dfc3c0818b0de21bd412385af26a6208c78085f308b60e8248bc6a7122d29961338296922f1aa466d48d78d32062c0d186ea81c3038406f8c6e91774354a1494c891171d743b186ea9097119456b4829831620b23e2cdd125da55ba3d7c0931a911e7622986d988b20dfc53245fb8dc607fa2dcc6971899027e04f811e887754742bf878e86eb20a4676430f90961b643d78375072d09ae32181fe829f06b40d48406813f0c3c5c6809f19921a243a98cbd0a62163c0a78c5f18021aa4135426d90fe083a135c02719921ff441d8da112fe26144c388db264225843c6877528da287cab495cb01e2331439b85fb1f0e32120a7ca870b72300401ac3490ef6163c29887530d121ff435484910f8a473c488891708760a9c1548907246e235c44588bb03e25124a1d8215061600d4380879d029e09ac13689ba90df12e4959943c813f0c3c5c68cbd1b8e326c240809f082621bc156836124d202a406186f7190a4b9c1b9881b1e5a548a37bc481055a0bcc934849d1a9a096420087810efe2a3433486f690df163c62f877b04d20d242dc8791861622c4680409f997a163c6e38c9b0e961d94013809f085e1e4462f82ad06c212746a68a8d19ae030c20047918ef609a41a4879112b622c418585b981ca300204fc74b004e326c2098765090240041568361093a2ae46009033198a1abc2dc886f1aae39740059413013d40ce1b8849d06c20ab43ed888501ae51b45328f030f4e46c2800c413197a317c3bd826928f22634540d3e1223523463ed8413033a37444688a809e9311b4a034f2d88da48543db92869b8f096c6008c5f197a163c3bd86a901ca1f14687c90f1a03256cafc4bb1a42a50941324b9baa5a4b525c6cc390eae2b3c3458b9b19790c3e1878b8d0ea62eb610d8c20971b086c6108c1308d225cc1ac858f247129ee043802492cf163ca2445879862314c7df8c8c861f2e344b3825b06c21204210821b061e30744378a7a861f304c2c7853108ce1a2c12d8bf51a0a12741b086a50fb60c3c5f383590946238447188e50b0e4c841b884450ff2492446b85770bf2371a187cc130b1e14c4233868b04b62fd41b082ad09020dcc5d68c190d2e161c45e8905061e1d2c0f880a9041654fc178430f89020c3a5d6c7db27d6521c5b54a7b885e0d648a793b11e0634022c3c90f1192161a377c7db1ba218bca3d425b893a0d8415684810dde03c45008a7b259e096c13b8781143d259e5d684670436304c2c7877b12cd2eb610d8bd696d705bc5b54ba781ca12e25cfc49b259a052c7a48830971b2e34263868b01721d5c5cdc58f0a621544483895d20652e6620c950a971b086c6094b81831a080a5bcc4190ab12dce0b9817900492dae3db83988bf710743d987f50bf61fea2c3c361055a) (ReplayFast.packedGroup 6 0x32f43bd9309193600a4217826928f244344268a80897f00a41ea883509021da4063912d18be1a6465e877b24961eb425f849b1802331448b80e5092215641bd8dd308521efc3e18cc10d0e16ac31783490b1224046a9829f055e1bac18792cd123e49549f08ce904163b3a2c4c49b0cde19545cf881d1c1d156601484810ed2031c89683d5106a317c6008491197a039492584bf122e331424d8c850ab2263c17a84590562092c38a86eb0b72162466045b988da099432f891f080a2204aad4559990a00a42408769018e44b462f8c01092232f40728917198a1dec92587ad067610742ac8cc10b120be414f830d116a22e49908889048208522c4c88f0b422baa2acc2650c5e248498d44e780520c0c04f439d86ca1b4a168c4e7073a00a424080c70ed244b41ea924b0f5a1a64233821b16c22fd46958bd71406239499085a10bfa15cc38984e109ba14d460c94c1183a192458a89f905a1139e01484e7073a492c24f802904b6260c25fcd7113a6381c25f44e7873a00a492587ad0ed2119c24f825b0436260c60e8bd709ce2f9c6e98c190c5e1084a0f855889cf119c5bc88e3124209942d08c1909b713742fe44bfaa5a3cfc3c1439d893e027a1c1cf8f03f90d3607795348537113472641a3870205d4a1b40df81c6037c4dd4031933a273a014c029292e00c2055d38f123a04f2018c031005249440148957006200a414d842b080a0cec0558c31185230d4623837304d21dec5e294af1a52313c45e89f11e9216e2055c02908f60a6c2589541094a00c421584050156314c62c846b049a4fb40d1837317ae2734368866318f2108c75187ad2672232a0d1c1a321c61cfc4778337297e43a20d1c86d1a6502ae014847b053612c4aa084a5067600c421580ab19022f9c6468587091a2e346448a95192502ae6bf824d01561dd43bd882b0da2329c42b90d120e102ae126846b0542360c5fa84910542329c05580e525d2068c9c0429b8fba00a2123c41d0de9068e89888b280c3024c3278204806300a4a4b802912ae018401482470fba11ec25884a525f635fc1a6829b034609a4018869925d227c43b181b91a4e361c80a40318052091c03087dd09624bec018834d943a2d845bd8b8917561a6446889f1175d0a6e10b8bf484ef09dc0f081cd1ca509de75081cb2061091e03089db005102d6213837b2b421cec9f08729003d018650880291f1a00a4030869908f6526c12380b51709091e34c847b092620d421192e90e1a361ca4c41a3842e2f5a030c029292e018205ac21717cd02ce426908a815731646538fbf1941018605980319422085c5eb8c0b18261d5c45d868b017222b446f81f0805300c401486fb013e018460082a30736326c66284130dde35a4660403180c2317c6a780610062326c61c8c5f068600a404f869906d209a47f188b51162227c4ad8413053601f405594eb2216441c4268f030f8656c2055c1450b1657e2018c061015600c460040ab9a9e317a018c06118be124437d809f0052374c660868706f610a461c82a1068611fc238869923461eb44e98cc50d4e16ac317830f114a247c92a815f041653fc0fb402980c230e41a88061190a00c464d83731802123c2c486fb0382027c9848cbd0d5230e454381a301ae221466287bd19823d2479688bd118602d40558881114208540cd8197107a216412680290539068e0308c850062326c1b985890df6027c98481a3198a1ef46608f2d047b02a415241a3990a326c1b993091802027c61c85f7033a062c66081a30126168432784dd2a5601dc29241a3a61210bc1268ffd123a0d32018c0610b121bec04f8c85187211c41a8841d049a0e0c1ce87751ae2331432f8cc1127a1dd40d18093097e09dc1238699069a08f41f4866b0062090c2738fa109b50e0e37d8589013e018424e8c85187211c434c80ef01e21ed466281af1c0e35c43f38cc1065a0c8c20187b7089a0e0ca4d8aff210e1c1c84647b5813e197c66086e30126193c3da439d883a242c6628e07198205bc3db839d11862314450896110a60a743ca921500fa162ca8d490b813e107432f8cc1121612fc49ec9b50549242e1338277052e227c4af878f0e96290c123871e8cbf05bc3db942b04c916260308c5f1802124461c82a10686321437d8471127a326c1b98cbd0d522e343bd80e5198a4e0480686af116622e432f88bf1112242c2c4821509da0634049864904064fcc2028f49198124f60308c5f1802124461c83430df624f47038cc102de1edc65e80e50d8622cc45f94c8927b018462f8c01092230e41a186fb013e33143538cbd0ef603949c088b3117224844448215031a024c2d0893d04ca330249ec64f09ba080c0ff85250a5a179c57c8fd306d209fa470c74b20d23c0246bc77b0f1d22ee23894e891530d0c7ff46fb80c21bec5ca485784d231ba3dec6430b5a136c57f87bd1c091ed62d084dd184a440c29687c10e751c7e2d0864f1a351bd68a790b320f9196621c885689d318d431d44c1802a0024ace44bf898213a41b3c367097e1d743b187bd0de22712274c823103e49ba030c061072b127c263406184560182152c0931175018610d849f013e0a945b080611a0a2fd4695950b11c2238c47288c9117e4c841ca839b183a1f6c37a439597ea2f9c5b58c19072a190c585815f07321eb4702439597ce))) (q (ReplayFast.packedGroup 6 0x10b424b89d30fba00c4526927106ca22a423a8a6294cb49dcaf64a63a4e20d94216819f08ee2734324809302f224e410480bf054a02846c0845f06e2298c5018a3694c71ff415095ed159225fc6ea8bee91532f1c60a8c1b17ee1a843bd8593115219ea44fca1b113e3dfc1188adb15922b9a529c08d14f5235e00882028063125c93894ed0c8605f446b8030910b22d44428916944b08b45b14885a20a289452981d506ca43041168b5516b61dec86084970d5e29341a48269221622148834a53845a2d8c524cac916b5290e3d88b5c944b2a543ad4235969e08d456d49c785420d0c4e395ec8503499c14045b985420cf4a5340318d5e067c2d6869502fa190c951806d0b7200c410483a0943b039406c8b42940718dc5e049e382864edc0a349dd845a2d7a45ac917046622d410e8bfe916b22d44ee821d13c500d6072803493c71ad4ac886b1180629ac23a8b49023e2fec4ebc34913ad277610e8c0317f626ec51148b5ab22159c45a821d14d522d610e86a30d022fec4dd88b486970d2cac249bb8b262fea4b5d0970a55166e2cd8a48922f1acc10e8bc8905f024c41746b3a05226ec4b589b9043a277421686b317a601860be80608d6711cc94a898712c21d5448b86b32a39245e3d88637122e4a424eecbb5139f0d949cd49cd8c924a2a4ddd02912d6494410e8bd8937308741188adc92d708741198bcc92bf109c35787e7173d25060d28a0a913f125c41a889e927b0d4c5b249178b262f42485d4732bed2396373930e91af12c409d82048f531ea41c248cb816202bc61648c592fa247442248bd845a2b2a45ac6b7116725244b095fc91533eb47f148a588261fe244fc4771be122166e593fc90d309a489c47c388221f0a42bc46912d120f64a393210ff120ae2c686b690530abc9d947c38fb629ba01dc03b26f9183e3d6860e858f11ac24882c68caf1ecc3fb896d12de244c91b86568f7f1244a0b444986e6123422445b98d2a298a1c5ce2705163c2a110c64304410e266f282ca803b0e241b18365067600a400e8c951862314c3aa893b130e258446b8c8c861b50846fc401d871604ac09980d707120d8c00e8365067600a42dc8c5118fa3374610846b054209343bd8491061a22cc45388bf1bb60b2c105874b07fe137477b94c88b730e2c09780d707120d8c1b2833b0f7e20a45e28c47257212443bd87b324c210744bf8985110222c49908215061a1fec508818d088618ac4f19300871700a419d838906ca00743e1846d0b72314466e8c21049a12441c5821711662ecc453823d1bb516e619d838906ca00743e1836310522f1462385b90ef620f44dc8d43105604d49c78ba11c723d8414982871eee3da42558b34907b12c43d9841d1eea3dc44368f7290570a94508482988da0a8449d824d0eaa4e4a3e1c38906c60d940148c7d0f7f1fa461445d3a942201a1c4c389190a007419d87bf06c2317c3e180d7026604bc65e802919921a3460084910d521dec414874b0bfa133c4c184dd19824ea43dd816f12fe261444088b10bc2085418685d3031a110c3159527265d20a63bd94a11b411f0e3df801d018e0a944c147bf871232140148cc90fd230e238fc1a728650e261c486c384362f9a1c5c0e50d850e2638f802917590b1e15087550ffa0e2c1c482c711511c7e3df83611a6a0074231833b082e1c7a3dfc7e9098d1c7e251925d11c648dc4c1821b183236844a8874b0f5a1c7a1c5c7fd295a0e2c37d47bd8a5e1ed63428a7e8df7385c165409f813e439a1c6c38d11c5161e0068009037d074674f81d71f95027e89f82871d790076014809f06ca0d8c3b89529003a074448e8135025e04ec37d825f0a32161ca9487711dfa01fc8578545188633543f48c888df724749e18ce71ae2161c000425fa356438c142913a83a3027c1b2825f2166007401487712a520d8caea92d90e5a34f485980292a521dc42c3909d1cca40240e88a1d057307f4101864f2ae5097e00e8029013e0d94a94877106c60ae412f825d0db6002413e8337a35644ec1468eba8573438c8d582931d750076014809f06ca54a43b8849706c612c42c3801d21660ae4097813b0002532c19b86dd1b0d0ae624b8e651b0e1b7c36d86dd0f061a6ca6587eb07d610ac80481cb03410076014809f06ca0d8c2588587095654a43b8801d123a04bc09d800125360ae22c3c23b0b0e093437d8c51188630a42dc8035188d161e644858717cd0ae60498430803b03a424b801d0f6a26f412f825d0db61b74005878305724dcc34d47b59b1e0f8434d8745268100760748d7f003a438c12f825d0dbe1b74005800d14ed1cfe03792cb03a51bee1268bc48deb01dc0db46ef8016002451a46eb978a09345f346d18016376232ac08f011200922dccbc51852039462345899dee46ea2acc151266913a6a758ce7027d136e2d084da8563115415889dc89cf0d641a48c5e860719a4337882919f50b0e0e084e8830300240c0402980520c0c2738c0104560b0a273c217058512fe2d588691ba10b4603a82028587139c168802924961eb434c80c70ed2120489683d5106a2e5465e8c5f097e326c2ac8ff30f8633046008269069212343bd86a901ca23441858cc5116a22e44588b15264222244ad8b8b042a57e4315818d0b160b0a2acc02909021da4063912d07aa20d462f84bf0d32) (q (ReplayFast.packedGroup 6 0x99c5ee87931bae1d5c05c884f03e2293a427cdd701721d5c48688af139113861138681177613846eb8757017224fc483884e8ff3024c2d08a96844f250c3fc8dd70d62131c3ab82670d66238411386b51732419c4734227844e121c6508e072afd1e4e35a8792929f193c54c49438ff2375c11382670d661ac42638a4f0eae19f41a989c7128a253c45388e9049a06ec21f9246909f213c52748e1843a099c35986b1098e250c540816f0d0230b447089209287089c61687f91bae089c5408681044e250c35884c7044e099c3598945149e241c45f88a70b2e1d5ca248417294a172c86a49c78d422a424a1ca4f10571a84415493f928a248635189bb0d6d23864a288bf29e91fe611384e189c21e4e13385a10d661ac4263954b2b911ace119821d17b918b610e8bb48c1f08745f0404f89ca17c487c804e8bb341148f6860323a50e6e20e87f4869718cc1a5438381720dcc2068f2c86971034721430f881a516a151c373081a062a133c68104ce0e0cac842678706087435884c705461acc1338bc91592293a133c387054600c410e8383138e099c2148061150216ac35884c70d660e6c1a58fe91bae168434f82a108fe293c3bd85930d6e250c4a28949061e24844b084410f26236c3a5852f1e02183cacf4267938e024c10e8383070e0a8c359834b194200c41cd86b1098e0a843ed8fe91bae16842ec8061150216ac13345d9870e00c43ed86b3091a1ac4263840506d205143fc80d712da22c42dc4267949e123434f877b0b261adc4a188b112260c243088267079606346a391a1103a467a270c593149d0e6e2fb957e85471ac41c184c7138e0874151839b08522c2c23f8bc913a62ed4214837b1b86024c449820515022dcc527862d150e24fc6eb439b85461ac41c184c7138e0874358839b2afe30b43578567149e2f2441d950d06a21dd42ec439b99421ac42708dd70b42293c35085930d6e47bc4a3883b26420e6c5da95810fb61fe2270c4e1176a1a7c5a444e1949e1a8449f8ac51792159c54042a3843a271c1c188e113a62ed434f842906f6370c31586b1098e2d246eb8a8705462dcc41d84e0994308cc5f548e18d620e0c263821d0c56193c3248a81176a1a7c5628dd7149e164c33d89451292251c91b8961264257b45e4847f2b022384a8e4ac58b2e1d5c33d8945120e2b145274a8184662ff2527c23317f513866e18499150e024c2d081fd034e26d45408025054a138418d83ff07f613cc5274b0b95ae2c2c1024c2d846629aa612c5872b6a4adc0694bc98466300a5dac23317fd2e7e0bc8091040928de29c8d38938f0e0c578476d950e2a021c1cb65070608743588a11144a1d54af6898712c210e42c9951c887308b45ad4383843a0e0c5cf8439085a0e1ca4a8031176a1a7c35984770eaa57b44e38987131202a44558915012634c435b824b0b1604fc24b876d1b1653acae18bc903ed1db63ff8ba12aee28dcaea85150e0a1db25d0c7712ba910e62168387292a00c45da869f0d6611dc21c8bb916d64a440e387ad279e2f025cfc21d11520e0c3aa95ed130e25842cd951c915308c456d4383843a10b45d08387292a00c45da86b3173e2d947f48c0d0706018460d4383843a2d9424b94ed292a1acc23b85bb11520e0c05a8497292a1acc21680930b422f2440e8c150ef6164c8f94bc986f60fec0a58d1903da14aa5dac5f70c56305c0498892974310b410e87dd1efd2e7e216821d0fba2f1a5b5c593177d2cd659a867a87070deca4a842d08ee0e0c7c58deb03565624af44885950e2214078899d28fe00925b2c3870fba20d421684c526fe44125a4c7570b2e42ec35b4b35ab9a1e5a58bc48717ed2c5629091e896170dec2148ad71f1d2bfe05880af177929de5c18a7727b12bae75f91b3052643aa56bc37b1b862b5c5b9433380de0cca56bc20920ed2b2e06880a685f70ee417d4abd85662dca54ac7db16a91b6624e8d4d08fa0d8406386d92b7e2ae236cc47d055a0d840638a870cfe0bdc64186d9004927763ad863313b92a36881852d0e761c1c3828d1a950f0acc0778535017e029a540c5a10caa05140a380f113391b6607886d88edb1cec30b86e50eda387253dcb831af229de39b86248fc71e043f189ee94df38141da8e30944f289c87549e98ea607c24edc35906a22d9a4e7d21f23be182c82b49cd9d7e39f48c24977a2e63bfc7b748b5a1e237d244fd0410c1647422b1c1450ac604f2434c7d5296905fe3208e3102fe05dc012467f86c20ab423e953c82ff16b40bf44c58062131448b45d1833a4132262c21d045a564431985f7220a13145b1843916aa43041b28a49169d10e633f83490c661a7c3ed84130ff225b44b789771162232491b89150f464f8c35b87850872201a262c4970d6220d455e89db1afe194c4348b54868311dc4f44031806222d448b821d0ba208b45af89cf1786494460f8ac9182100c645a89170062087429d8341085a11dc53784c506ca51d2262c89f14de14ec1a0842d092e49c419d84c502fa2732262c67d14ee2f1c5e085970e8e131253bc0b91fd2271c1a34a6f8a760d042168a1b0fba3dfcafb8231130e2b6c531c8ab1175227e29d9251068122160a28143010e2672018c21d116a245c442889f006210b424b89d30fba49c45f68c0d149a0d941348413177a1dc43aa91188063) (ReplayFast.packedGroup 6 0x46c3b282491b0a287a1a3c64f044e00c412d8beb06c20ab44c78bf909020a0435785ad0f3a03bc078812d14023974896428197f620f45ff414182820cbc13a8406829f03c407780930c9e1b8c0d18aad09ca54ac2f8852d035e54dc6dc8870806308740a78917044e024c340803106ca125c41589570b2e49c45ef8be1154e2fa2018c14f0d662724018414f843a089c140882b06ca11e424b84b3080a255c1ce846d01261a042cb84c90c5a053c25c875f138e0d1cabe44b997de30545338c0e868f1dec33f8fc5068d053e11380930b2e11b432785b30d6e1abc0a78c05181a1dec7e39260829f053c8028c14829f089c350877b0a62343c25c858301ae13b409e814f27e51d7e4a28949246e258493095fd18291ade6088c1f13ae3022316c681044e0a041b28957092e024c2cb84c908f212cc202839d17a22f545e58bd90d4219241b99261038e4c044c38bd3041624242d989e9179d132634f863309921adc5ec88b318290a064e4846d070e089c119862d149e26ec5e686a30d5e19243bd89a7194210341b9867b150213842d6875f1bae0a0419d8969085e2f24134869728f2446c886884c8cf719ec6258f488ebf19243578093044e13843af80c3017a27e46d385fa8ebf375c2d682330d46293c113813d2b7e035c25c8911246e49845e484810d2e582476380a305ee1d7c29c49a79c0e30b44d349c98c66269e3408233149e26ec49088b31799165e2c58597028e031c7ae496f903a188a4b1c34904d2251e52691068bf7193c2fd48bf8f5a35ba454c429134d19f633e846f0f6653ec3a98809130e092c4848a6d05e120f631987db107a19fa415c3651053031c41747ef91d206ea3cec3610d5e51b43f7881d018602f44fc86228def0d8424e84c51a9a1bdc556874b0eca1e7401392488ff302f41568361098a067c20389f9010e562c91747ef812604f23e0c42915ad1ea624c922c816b11dc05a45cf8d0a173a075c7b301d519fe33e882a8b7312342dc446388c62de2262c0c30cfd0c0e2288302873b11e41ce440b922e314a12ec387098900c61c3803082b7056c3d440c1818220a2082c4630209089e10e865f044e0974205868104ce2edc5e38bbd177e57dc3a389871312242448a81f1138e082c3d986331786381ca3b8bb8844f0874113840b0d2e09743e089f117851f0612e865f177a2efc20582270d021a5c319882b128e4c8421187dd0f5a10143fd465f84ba0874205865f1151097610e825c8d6b149457c852c8cbf024c32785b38b421374546425d8b66097411384970816099c12687e912f211ec34b88350846526c87587c11b0d19764df9243004911263f7800487a31ecca51425d8d6a197c2d9846b044e102c126835104ba193c3f48bd9083a0a84224842b17ee0dcc134848d052e226c44e88c9029a22fc1e88d930fda24fa224c64f2516057c126846b17b2107432e82a11b1211243198bf71c0e307a12ec40b04ce097235ac5b3044e125c205826708f61a5c41a842329361f046c3860e8cbf099c205822706c609744ab85b3049a193c32f86b500fe16843b890b70eaa1fe212ec25d21f2193c79547f98eae303232fc24d06a2421232ec24d083a4262307c24d250243aa2d9c2270816099c34085b317d21d54af689871312242448a865f0d02235c315863317ca1fe430790fd17bd16ce46b847b0d2e125c41a842326fe42ac3e0891717b635fc4b1440b8b66102c10e8bc0881708742d98267176e05bc501865d178e2dac205465d84ce2edc3db822708f620d43ee90ab080a2ee44cb837312de22fc7a445b38cba16cc10e823115d116ce118821d0cba099c5458adf0f6e05bc2d947358eaa3032205c40b0e6925e610e8f7e858b25e478882c51df125e686c960b22ed2596683818891af08741188ade90ab235c102465d843a215432e8979152d19764b2885508d61974113826708f625e404986af2b8a20d44ab89fd17e24dfcaa08e97067655f41b98bd313221d5c12682a1091a309c6cc94ac92f318dc32e4965843a305c32e48558cba099c31b821d17c5197e4e38be08cbb197413387e9043a0d444e48a648cbb1974113865f04ce259410e8c1b10aa2fdc21581af0f5d21563db885492cb08745f4430f82de0c3a32fc21d0cbd215649f94871715197e32e822704ce1abc24b87dd2b8a20d44fe882d080a4dfc3ea865f12ca21543db87f712ea258482c496597da301c4bc8bce8cbf2f7c7f489168cbb197c05c87570b2e19744b2905890ab3fa45e9465f84ce197c548821d10a92a6620e824d214242cc8d7485590aa2a5e3f48c1a90ab21543f48c1e90ab1edc0b78265124a2154a644a91843a2fa45f28be30d3e071c4e4c59317c1197e10e89c9044e2a14235822704ce197c6038bf10d3220d44ab842326fe0cec607952d1e7e2f4c3bd87830542387c9c3465f88d6089c23d826702de1f7441a840526fe550432f8bf317aa09341508da50891197e235824d0cbd27261138267043a2f7c5f28be30d3e11ec41a895725d20cec5f0874b0b262cd24a1d573040605440df433d85420cf4204493f88d60934a5148eb89122f6243ec87d1731238629691030e75013e327804e9147080c76881fc909f47c48e085491e5110261b9840911451e4e4758bf68347069c0d144e18c861fe2113caf1043a138411386811776)))) (q (q (ReplayFast.packedGroup 6 0x4140c58c391802317c2488029199232f40ddc0e51301062e0188c5f180200c466286a70052332400e8c85197a0394437882919690416018835303760d4c08287df0cc203ac0c54353820a0d4c01880290b0a03ac5d6458580621b0a1a9c1050d5a161434089ff01d6086c3ef8c0d16d2306a075c41906a635043aa80eb04160b3a2c2c6ad13fe1a0415d821b17be2f8c3ab862f0ca2513c3b887730c6648322a8d25b0f1d10f61a984650d16163c05c87570a62154448688e9115e21f20a0c073284104160188141020a06ee10d8c1c820b05042e6865f020a062e10d8c1e820b1ecc930869f083205bc1ac8104828300c432f8141175a05042e6865f0b4a10643568a090436306c132818b124a10f43f741418b9a197c358803108321a34930897f130a262c48785e111d20994231821b178a2f5c60986a50282162c2d08c0b0ea614c4a8b81bb0b0a160c06b89aa8377182430385f90cad05060189261131623a410d846317ae2f1460c81411a0a06ea358c5cd24c226142f082650d3f49844c588e90436118c4c389090d1a1ab434f8bc117a60d842d2809313fe303c0a38c07015227a2351c49b24b1173632f85cd04362fa22e6c5cd0cc3086c5f245cd80621b0c32f85a50cc21ab4504868d08d21ff410d8be30c6616ac317929512fe26142f085cd099e2f84514852f0a622f7c350c69112b11a7e2d28a088d03193433fc68f0cfb16949b8467b955a0512330c21b176d197e01880290ca2513a31bcaa10c6e2c6a32dc5071c810ade40e82b7135918de11186338c662f8c3d88be88c671ecc72746238fce10ba2e7c5cf0c4518b674881091ed9188e90391af0fe2486a2e7d33724121fcc8d845b38fda30ca2c4c0310ee616222cdc0310dd50486357896e821f04840878e348b2f414c1088f808b2700c4467458d8ca226ca264cc3b0eae32da25cc6a708731ff43da4423806211bc626862f13524a5211ac83b04690e9e6fe950e84cf18bc3d085ce81b700c413340d98062036c06c8c6e86971d543a98c36860718bc2e74267849a30d211ac031119e2cc2119c031197908c606389b0845b38c44238e04844f50fc4ad41b38366188a112caef0b662f620eacc710b2d00c6018823300622bc20e3c48b162d053e24588ea8063071c1128031029e075436c8227038e08940a781d5018e08741b195bf08f2125c156845f06e20bc412582f70e963ebc018868108da0d2c25c87b3081a202210ec497043a1e0486341d5844a071c1b1895704ce089401881d5044f08b47d841d5844a00c40ea822500621fa41a54225844e071c11289c12209089611288d6844f089c13388bd044b071c1128835249a089c8824225844a07048824225844a286c065862d12f108961138f97046208943f482348463089c3f48ac6843b0ab41af8479136256fc3b041c7843a071c01884c8838f08740e38b6511ad087611681c7106a0874018814f07aa1a6421181d50fba5574ab3860e843b087411883030cc2089a181c75b0b1a08942614231838e20d424b830308f644143ee89572156089c31983a71afe559c4c881fb241508760e388350d620f5432f8898838f08b411893110b3608c40e394fb130e258410e84390b2657f2316c6330cb5166e1a58231806226e431b80310c5a286c06582310b35196ea7d87b31351166e10e80310c662b9c2cd8a228c6f00c44bc462d844e07541a5821d149240a22d9c0dd01b230522cbca1d161d01a603481b68b1b1d6c5af44e18ec61d744d6433d88d60cf212dc48f04b5132611681c689730874adc434b843a28921a3cba7256a1efa12ec58715a9096e1a18b8c84931da42fe41c7843a071a0a7c21d006208b40a7823306c60d945ac8b51169e27747f4414f806208b43ad823316be1a7c5ac895716c627740a74233806256420e3c25d16a5053e340890a80630874018414189320ab41b080930346053c0a04031844e024c0188361046627042cb882b25be11e4156868112ae29741248bdf17c22fa429886a1038e57dc3a98be3130e193ca338a748493089c01883610466255c049859725be1014415839d08f20ab412d84b904921a841b9867b183619f4603425b844e00c411989c1012620ac23c82ad06c2255c52e859725be1014927839d0d02193c53a80a9018602f412d8347099230341a58c0889930dcc264834b0cfa3042264cc15107a307a1a3c4950d5e1f8c4fc8c8f1d35096e3c98bf717de2fb44c385310ea6436a124cbf117de2fb43db863713e6196a119c22700620ab41b08093049208cc5ee84c5068e300c24e86d90d463c146a681c7155a096c5fe8dfb0c9e56521a3c2270062092411986f717b9096e1b088a884931a041198249180649844c4891504b629ac490425b8c9e089c018823317f6092460192611312245442989871212261446087b308da0d84049868104b62fac206834b2946510c5ff824b02be082c35785ad09c207fc0368bf90352101c2c6853128b21542140c0a90b16051a12dc1a30c9e089c018836101261a043b68bf917f619fcabf81af03fe057c0bd820f155a2c1a124c233070e089c01882ad06c2263c12d8f050d462fac20683730cf62ff434b82490c9e089c018825b17d60d84156898f17f2024c14083470b5a1e740a380ef01e2030c4fc85fa8493096c24e8481055a0c0c40c88171572) (q (ReplayFast.packedGroup 6 0x14407380270e9601c403395b3060222643138a59004e1d2c33a866903ba342c2ba851118ad039e191860700a20d8c18d835f01ce125419181df08a2116c089800921960fe493584fa822716dc08943f98bea3e3a073c32306360d8c22d8209092a039c303926307f1181e2588cfa81cf01441b1831b06be082491a8431159d02ee0738607001201e2028c451092a02ec25980bb040e08244df842b00a22ab4078808300f2011c09680e71cea4f62028c42d0176081c10489bf00a20094038860781ce4e84287cc5719f902ee103820906c60c6c1af8051004a4df403780bb0962143c2c987b5004e509c3aa86ea8a1f19bc33486510d8d02ee1048207004a0d7c1b1845b1b8602ea089c6d500c613ea05dc207041226fc22886f303fa080c451893902fa19443cc80bb0eb622cc4dd89490d52067430340bb822602ec08a8ac8817719d433480bb19f21d2c2d3850f0ae92b3e36a90b309f52b26688828d1a29044e2c5811d0246339405d874b022520064c288c1127d1da698e880083a3074425886f19f82075c746469d8c5e24b22aeceaf0396410a0e8c1d103c2076472243d18dd61d4c4d3421d855a11e41af855d018e0bc412580290cf611d4118874b1b42261446086d9043a233c1e888d68abb49341af8ac911321da433d88cf092a11e42ae869d11ad1576930898511821ecc23682ad06e61034a51932f049624d417882f30d2a42543a5855d0ece208c378802721452b264e088988ed3492c3b48479055a4b9a562c9ad01ca275a55ac02910752a9e2c78232952f163c3b04a918ece17f2533c57d0b390fce23e845f15360fcc0618a66951b19ec10d88a89517030c58445899076286c2c44a8184d225ba53acd4b1aa21e249084a6d8cf657dc4754a6b8ea61b8235fcdc90d7e41c41458e62801f193c2f8800f0bf5151e8fc92171e76151c08f494b88fa252a533c44d1b2929965248a5588d25142043c08704f9293e944863c81c31ab45d4403180620382524c0311a69139e01884e6803b00c400e4029806200a2522c0311a55068601881a0945300c45674a258062349a511c0311ded287e0188d22943b00c4a944a1b80624c22501c0311b6527f60188dbc93e700c468249f18062358a4eec0311955275e0188b60939300c452249c780622dc24dbc031136d26ee0188b24937300c461449b180622f5a4d6c03116f526ae0188c7c8b3b00c42ce49a9806233524d3c031167518f6018863c931f00c462c4979806232024b7c031193525660188cac929300c45a249458062334249ac031183124b60188baa925700c4654492580623302490c03118e9247e0188ce0922f00c4627491580623072488c03119a524360188cc4921700c467148eb8062302a46bc03117e9233e0188be6917b00c460048b380622bb2457c031172922a60188cc890fb00c465a486f806230c2428c0311911211e0188b18907b00c45c2482b80623242414c031192520660188c84901300c464a47f980622eba3f7c03117111f8e0188bb28f6b00c458047af806230d23d0c03118a11e760188bc48f2700c462347818062310a3b2c03118991d860188cdc8ebf00c466c475d8062329a3adc03116811bae0188b4c8dc300c463346c3806231e235bc03118dd1ace0188c5e8d6300c45d2469f8062304a340c031191919ee0188c208cc3469481786032331197e89f90e7050a46ba32bc64b0be1182658d86088c5b00c40d0822b042e37a42c78bf88c1302647fb45f9908214aa2e0c09b025250d22dfc22b0881153615694df24d1140e60184c98882086459941b38fce06ca1a3c6a9068d111e32286ab14f111160538654888309b45cb8217180509b66018031199219442fc868f19861a4465b8679012616943048cc7197e163c298826d0882111428181f10a9a1d2c2678447099214b437085c1018602f48f589f91c6e21c2281c031088a33242d286510bf219e4348868f198618246638cbf04da1aa465b8093120a2434487887f174e48546308c8706c2067c262867a888f00c422284411992169432885f90cf21a443478cc30c12331c65f826d0d5232dc298858f099216f42df854d120a2434487887f174e48541078c61190e11841b087f924d111160188cc90b4a19442fc86790d221a3c6618cbf04da1aa465b80930152051c19d836118c21dec5d3890f12b6444a220c0311992169432885f90cf21a443478cc3197e09b43548cb70a62163c049844708821114054813f028e035c19d8361156a3182222c0311992169432884450bf219e4348868f198618246638cbf04da32dc2c786630cca024c68e80c3017a27e43d7862103fe101427c8b731e5a321a264c0311992169432885f90cf21a443478cc30c12331c65f826d0d5232dc29880930a0624d443f8851174e31841b0814701521fe490a8c8684db32dc2c78c3b2b5213243b880b91c0607c48f38a55121a16fc13646098062332432885f90d1e330c3488cb70cf216942d586a70c5e1824630862d197d0f1e33483c7080d18b65d3858f0a6221446fe89348c1300c466486510bf21a3c66185a50c5e1a9c2d58691196e19e43348cbf0b1e14c46fe84bf1452327448f8265190e42a461d84c91255181e3ed862f291224b445245f9806219f466445cd8e0a43222c2c49d2015043e087862c86a700c4aa3418b8062) (ReplayFast.packedGroup 6 0x3552361d3ef09fe2b622d8c5f122064b54296405387be1a3c00e8429080a04e434a86631006024c1b0836513f2014c40a413987be1a3c34a86970cf2024c1b08365067604e41748205080a20ec54686c3023d0f7e049836106ca0cec1ef80c702720ba410284050b6200a441d8a8d023e1a34361c6c30ea6299455345b18d5a03da1efc67d1036253c401809306c20d9400e806103fe1014214885507be17bc2d88053002606fa029c029107652ac19d81d3027e1444546811f13221a343a9805314ca3e2445e86b301ca08ca1efc02906ca007441d836100c210a4a55809307be228c0e9813f0a222642451c013256d215600e8061012607fc23e8029129e200c2d689f90bde082415783df05f21abc30a481baa6e17b4335881581ee00a41b285f10f5a253c049833b0d6a162c546811f0d1a500235ac6b5027d200e04983610016002406184e5151600742d28a348edf199c9fd4763820a2a823a3c66727a11cd643895048df71a4494e94708dab326462e8cb911a232ea361d1ff0ea6047a29bc2af017a029c29b8dc08d3328f404a4687906e4a6a32cc6ab0c8e29c2303c6931a3d17d61ac8351254916de454822b0fc5169e8c6878b240115d6afa8ad28a1f155447a8d9c89f7145c0a344a98456068222dc167034110063d080290f690eae3d886851ae50b466a2865912d9077e34789d0820f04a442a40c99af20b449ec4003875603241af810700060b2a00bc7e30fd220f2001c00306be0cec0e881de8007005c001836307f211cc3aa84011131114610c88d6880310043d687b11ade086449a44019006261c4b094050b2a0c021fcc2190cf50eae0418106872700944df81ab11450d9e10389d506321c7a19bc219119d0b2e10c879c83a308642cd411b88261eba083c0c906c6041c0e88113084a4d32089c10706c6005c00182cb08f6044c08d41d18192041c1b1835f0f6a005c00186eb03a212bc16587e9084a211c089934c862724ec37542cb882626ea0e8c107002e0d8c870811b883a211a083c36306be1ed400b8003020e211c126811b095e429208dc36306be1ed4083884706260fb2083c017020e0d8c1af87b50dd611cc001801703a20f0c3d6811b08ee07dc4dd833b100626144c3932112c21fd43c782bf8faa1f6c15ac775059507461b181d1269a0d7c001801708ee1ed40af817d0f8225244dd84710d0e0ad41df8371066e1bac49d897f1312214c10787fd11661ec424782bf21410cde23b8313802e1254a6742b586c607449a6847706be000c00b811b004e125417d82b306260ad45b983371c5a202c25b433781165752165c9ef098507461b181c11131046e1b1835f0f6a1d2c03387550dd611eca6a41138f8207da00bc36306be12c425585930f6a005c3a580670eaa4ba4375401786c60d7c25885930f6a12ac19d81d10226164c42384950fd21bac235824d0f5a009c08d89bb08564d340b28017118622aca2582cb134e0a7c97487631cd20d9c480411b8b26211c3f486eb08d609343d68027080a0f2449f843111862284455829d28960b2c03e89a7053e4ba434c87630236117c3e7838500360054166c1570bf507461b1835f0962164c25581d1108e164c3ad87b50fd21bac40a88170d2e1a644a489a7184e169c3db858f23e907461b18113885a2262001c36306be125419d8113096212acaae859303a2009c16688cd0e2253141d58009062a0c5c15a876f00050b363da8ec30496573c16686ea83a31d2c1c9411386be044c0e88593095e0cdc87c90b521660fe43aa8a1f10de55143b287bb02de3fb21fcc8cd21f242cc1fc87a110de206c34b93c10ec90fe646690f9216a42cc9c7875707f2202450e9545015e247c0b78eda87f33c0440d88510d2e25143db8a98866f07441af8113271e233448e90b3066e0c6c08141d186be044c87c88cd06c60e4c0e843ed8fd21baa1c9c7b500ce1d54375847b1e0107460898363108e0d7c87c891d216a42cc46683372b820c4c0e891b91fea0e4c91341d181d20cec25781d107da07f49a64113820e0d8c1fc86eb06be1ed40898ec304960cec166c7551b42261c4558961059a512c05489a707fe162ca8e43f9820e0d7c125833b03bf077c10c879d07cf1d5433d43d3843223aa180c2190d3d044e23b8495096e20d408941df84321e74a47867a82270d7c38883630e96377ca628009004e03cc0014107892a11dca674003892a155c03c80030672296c9ec40c9936203241b289b9005226ac3aa833b1276261c4b0810702171dd43c74107819200a44d583651372042c49d898712c222ac4c293210bc225fc46488810952041c3468755004e11cc00e8477067654743c78113131e0dec6b8942d1bc61b0c14f87ad0df6092c4ec815f24aa085c490817d1359044e3aa802708e611dc247841302261f543fa88a50f5a1ec43158de312420dc41e9818d032249044d6411393de1b0c35b857f2add042e08380c91f220072083c0c9003a10b44d680f5842e26c2073d2391b4103261a98b0c810720d42c940798db637fa038c7470e6a2ef2033c1dd0c4e269c3ab87b480a3039c028820708a212540338aad01e2042c04184b3008626740d0930d1bba109c1f380ba80cf039c013874b00a211741038451092a019c08395bf05e603245098079080201c405d8259109a143a033c20901ea))) (q (ReplayFast.packedGroup 6 0xa14733415382a62aa42d2855c82a7169475781e1233d053e0e986ad28e21694af58f590492014c0c2847d06564cd40a983bf080a1b14349809506ca053c2df42498b4a074c029836106ca09b412483a70d5a146421a804d00821b149ae82d50db6022413e430b8cca3bc216ac62d1b610926124847d04da04d42d281d30e8e04bc6e782d507820df432a42d580824dda124c26d0b4a074c020805306ca0e9c21982d526ee092216ac9e51eb109b61b285a503a6025471f836100a609b44f283a708663d641bf8249027e1b447bd426d886a38fa0e9c09500a60d940e9864b0a2e09b40c28435061509b628b864b03a6169404a82d52a121ab41368425133109b6029804b10ce56b499a84df06560e840a98713118e56241dd80c704da253226fc47d00a60d8499a923b0036054c07e83bf05c204fa16ac5170c961694029836106ca137c43393352476006c07e813f05aa0ef226fc05306ca10cc32585a506c2137c38995090d5a0f643e444df80a60d942198517012a074c986824905a60ef21bfc0c701860b847bd8248861741bc4cc41d380a6074c28b85a506c20d9432586450a2a06e4374830b018e1cfc09f430b9eb23dec27582490db610d469e9576849311f488e41d38bc6156204ac05303421a442d181d305c62a8c06385730cea0b4c1b283bd06ca0d8402981a10b461a4406381d305c615cc6b285fd1556145433a852f009a400c1699509012a192c28b813f01fa48ec78d86292b01074e18580530342168c34880c706c20d9419d81d30df615bc2fe824925fe14bc338866d05ae0ef41bf873b0c2e192c32295892b5e35940c2867e86ff0d9402981a1018e168c0e992ff0bfa0b5c34883bd06fe2a8c6b243bd8866025421a437f86ca014c0d085a30d22031c0e9856f0ede09241b086fb0a6a17f417382d70a5e4bfc19d84df06fe00f41de85e50c9606122f2c36109be56bc0448a9a877b0d941b0805305ae179485f88d52b12025413d83bd0c53086c31443bd96a22a54af38b5486ff06842d186910ade1dbc338852f0df619fc34b83bd06fe25ea34bc64b0ee519fe0d08a2b0cfe086c5a88b6316ba12241d4467f96ae18a62208b910a8f11d425c44df827e33a4abb41d380a606841e381d28807291c8cd43c78a2a0e9a0e9c30b00a606842d180c706c20d941e386ad074e137c1ec849b0a8e04fcabb87d3086a0dec04a8abb055e1f940e984028a8f014c0d084e98a2e0e9a26fc4330a2e55da1e3c0530342168c34880c706c213a41e386cb0ede2ea42b9866f05ae0b9c1f0851715d50f1e1b080530342031c2d184e9078e295c18583a70d72114e24d9120878f0a649e1813e874f168c4d7430d8c02180c82a430b80a606842d1876709be17f2136c44b1acd07b60ac81b68273068425481390b7d053e11581398ae2085c5fe405384da0c3409c830b0b4a024c1b0833b00a611a42299371078e19a433c80a901860b540a7820303fe1014040815f090a128c4718879041d053e0a781ed0a4a1c249ba41ed89fe01dca95414f8a5614b403b93750db64a7a029c139061616944d7862905aa151c33c866903da0d84136814f061a11f409c830b0b4a014c1b2833b08a650b4233821b183e303460d8c152b0216ac352858f0a62128c31783a68c530c3409c830b01260d8422983c68a8f0c2c2d2813926e109b60f683650a8e09b20f6c1ed0615151e186847d02720c2c2d2805301260d841b2845326e219a433c8691078e02a416a942d0a8e17e45fc8c5b1966325c07287c5196117e63a986292bed151e36a8bfa878f169409f86b50da24dd436d87090bf10c36185813900a6024c1b083650a8e0c34217894304090c3609c830b0b4a4dc41b283610126014c09c830b0a8e1694331867f09360f1c0ff83eb03560c3441843c786ca0c2c24d83610126014c09c85470b4a55cc1e3952b027e012c49380fc8a8f169433f8547085d19fe102820302a23e74377818889ef163c4b4445388fa04e418585a50d96014c04983610d5654140cf94710cca19a4349867f035a101c09f86d1147a114c10284f708be225c2a092c527e2149430e883089ef11f4410861f09ee200c17c81012b5d114e0f586970c3e13dc36184530e66200e7ac82591fc11cce23e82f902020f12361c47d19e220c417c8d2f21911a5e410861d19e214ac4a593ee8cff54143348665033e1aac23e86cb03fe4994310873502f213e441089a28a8f06bc3f38734861700a4029836106ca0cec18586b31356151c490430b86ca0d84014805306760c2c45e89350cf6151e52483a886170d9401480530676124418582330ec20ea43af430b86ca0074014813900a6024c19d877b01ca086c454892508ea4a544bf88811162151c18584291501151e5c087be87531a141d443df843619ea0f6d44f0273194409c41878ea6039a09cc649003a00a4029809306c20d9441d8139030e086c49a89150cf61f0c46b41878d66249448688bd11a225ba0a5c69f043608ca09cc47d08520dec24d813919f60b7c6a98aeb1b1a271209cc49b06f610a423e8ff91a6e07b4acb814b0e661b3c69686dd27c23852029c64f00a605f433f801c826703949d187be80a7024c102809303fe0f7c347869706ca007441d842902721a54333866301260d840298dcf0266061c2d884e30d8614ac97285472192) (q (ReplayFast.packedGroup 6 0x25fc4c2932f02be05ac0b08881029a2304990894904420a9c1548397132e0e6c26182510bfe1f643eb860511b20854071884882f72264af2842b0fba1bac346849308f21b4c43084c305be4f1c22f82af02f6211c1c483bf02be05f43d6894905b625420bdc8992bca10ac1c39261130a1784132894903460e4c4df817b1d490f4621587dd0dd6009c1e8845d108e10743d98de12732379a22ec74b08ba081c104842b092602d45bb80251a4206ac69d82111ae90e2623b90de849f093c3dc8759071112d60398b7325e5041e2d2810688d31a244f49145155d118632381fe87e71124262849d1a9a2ab415680530dee1b6423e853707e637142d281448893131424e8d4d155a014c37b86d908fa12d42a680a90892052c546868d0bf2047a224c9c10342112410b869e8893085c33d88eb08371a342fc43f394020fca1feca2910f9037623484732549036e06d897881b303644d880dd0d3d0296052845e877b073c811408d9af602340948d6c87034f844f04361906e0b8a1a6c0050b4e1e1c3c2917085c716946ae82e2832b064c0ca8bee85c712541b180170ae904c60e58e44802f0d8c1718495002e580441b92f10976113c1f4832f277620dc1fe891d0262289c290935e8663085c0d041078ca204e4049810702890b8e1b182e309760b8c00b924d06c6106cb0083e92a8600a41fe891d144e4fbc382838107790b8e00b841b2c02207417183e90856278422442e386c6125400b881d069a207c171841b00521f54b0084b325be11342278e1906620fdc1b08db90c2e1c14230856f22a2178e3aa8a1088c300a42b7809322a617ec5114361802e0d8c40e84950966113c19883f7089a386496f834d05c6106c01487d52c0211842b780930bf61dcc1b0456f86a221bc93087b3236d118696f8363229e0d4450840ab815621ba171c41b092a0d8c2029601083a1a3496f886f0ade233c25984610ffa00a400b87e7015620a449d83510d4e261c073868105c625842c5878f110a15e40d18a7f105515beb00841d084a20f220dc56f2c0200a440485e308f21e8412680170bca0fa433d82170fc6106c20e909a883700a41fb867b07d220246dc841d21423ff4511821103463d34556808d02f6106a2f2c5e3089e00a400b849506c60cc433d82170fc62074aa1456f8bc611e401496011012005c1b190b3216a247433d841b0ade211220dc3f707d207f43f1841b1331178e01483630da61f8c2b9c2170cf5091e38593ee802f367401482470cf6005c2b7c42b042e1f8a2aed17d0f0a45fa2acc62b0ed114d6349802884eb09d410743fd939a42cc1b2c3651b6e0a0c4cd4247802e10acb00836309320ff4256824708930e04211c83d0fd2271a1c0c38108ad0ff600b842b2c020d8c34d924d0ffe0e0443783510eaa535c78c918a87031fa4508427582ca115a123c2ad0776280455c92cf07c20e048168330802f0d8cb0084bb25be531c23d8449048e005c41b87e90f25005e1b184bb106e0d8cb00801709764b7ca63847b0932112412387a904ea0d341fe8d71122e49843d9841d130a108c9908a110ff61c7c371862b14a608121fec3632c02005c96f94c708c211ec24c844d07fa113c91f84490976063406b82470a6a1aa43aa893b12fe261c44088ab042a10fc0a94535897620dc26fc7e90f39091e41b87a1049a0d44123444986c612ec41b8363298e1264226847b25be580440488cf07fa0b8c10b883d136a20ba00bc363002e12ea1dec83d0fc6424c4e340ab8eaa202200bc36309325804a63844d08f611e41fd83fd065a02ac1de8a87106e1124508801708ae0d44aec4457842e233a224c9b50e3e294c09e43bd906e0ef21e0d1ab21c60a3c8be43bd86c6580424c94c7089a0fec1968479015611ec50e877113860ef4436852108910ef60558a1d138646ac049842503410eee24c9430874341b4363438d8ee60614304437f8c7e308c1f893f286fb059c41543658fc244421b0ca2322a50b9e24482a1071a396a171c86f10a209b434042d58b422872136c68d017217e2124c05324e5074e5528a7482a70d44639414f922a4a6c4f94139812616940a340cfa35a46ac3c2919c818315f40678a66812b1a7c3bd89b080a70254029836513050256060809500a60d841b28217045637a43bd8bcc8183053c04a805306c20d9435681531a5e3fe442685a501ee09b4a8487c9027204d49e18089011e074c5d485fd25fe030441282d705c60b9c1de8a9b0cbe18cc10f8aa083a718b412490c9109d04e60298365029e16940a983611a5e213413695090d5a03dc293813f1a32031c1708cf30271060e1158bfc82a7054c0a7805306ca16940c191f3152218b20c1c1530b4a47cc02983650c5a054c356809500a60d9452b8453086610948d641538d5a0254029836502a6185c2d2845508ae0ef4212919f0c5a060c290947082a71c14385814f0b4a17f42d286ad012a014c1b082d500fe054c0e98b1482a716940a98eaf050e44ba16ac05306ca18b213bcd2f109909b609785270a5a1cc432288408493085c12442578b461a82124c22b17f1074e31581db039e57ac7f294232085060e04a82770b16053c029836101ee060c68c807525b2149a0c1c27703a6075c0f08fcd223605440c1818504ae0a1c84f41d384ee39ec75081d91c8e05440c1818504ae) (ReplayFast.packedGroup 6 0xc34824860b24110f462d0859f01c50e8680e8a9f0c0a459a1ced03b23aa18148ee431d863a19da1c9c5290a56167c195438f8d560e821c5cfbf0ec10e165ce893c870329d42ae8d5086fb4d745514353828e038a19fd35904560cf610b8ae2865f1f7c0144327840a38fc0d0425183fe0942189c1d703b63ada184c4071ce10c1e21291b286031bc418087851d0e075c7dd43019d1e075c7e142cd80520b32176c5350d260b3216fc1b9144a408216ec1b9144a408a16dc5e710820cba07ac0f513550b6641a880885a310942108413170d0b3607182bf0107020c97542cb8106038a15fd2512bc9074e31c81d2847b26c419f82a1005219ec524869f112226044f388eb01ae08f215ec5ab16d90aee0e281a0856b4d9400142a9884a3d5a153c5ad0c290a5e90e921f0fda482a13cca332221063e465818e84d72bfc5a58ae484ab02c40578c3e84a338ec0d042398cda1b1a118c221107a05bc496422182ca0df210ec21717fd085641b920e83a710543d882d10fed071634885a302e10586355830b0e91056e185861e82af03d435984190f66292434684e728c103d607a89ad001a1fa44dc411381fe0b2c006889881b3107440440bd883a453a05dc35f08f24ec47818705070101ee71284b11c45003600680e3043201ec19b846d02260d6c05d8353043a0f4c51f88350cf502ee00680e3043201ec19b841d05fa02ec228842b0179030e3d9867a817b03e406c80951ee209dc7b940bb85fa0034071835b04d2036418085950ef61e4203dc00d085a270403d80e306a6114407c80d90602104c134877b145e3d9203dc07b001a270408984790da606ac0018023016a02ea03dc00d1382044c23c807b0da6000c05a80bd003e02ee40e80ba80f7003407189c104f210b4089847906a6114413480c3092e01ec3cc84130fb6445c88f8f651b523b843948cf525fa2cba061c9c1001a036407140bda19a02ee07180f901b20c043bd8f80811b0dec249894080f70034071849724e2000c0898835085a0aec357845104d2104c12a83f8801b014c9cd800d0063125c124400f80a6051c0a280bd19d10036049800d022600a42538405073a014c23c8031017602a405e80c701860514046829f05ba055c9cc851b23c214442828391144617c400781eb00f5055e0ab9441149a056c34681610d6e17e437041618ffa0d248bf80950ef61a043ae84750811056e33d895910121d844d594b11215055e4de886b01fb29ac4d5408d818e00a402982f314ba1d2c2a0802704f64fe422f808d01fa005486140fd817a0b34203408d80520232061c0c7017a00a402980fd002a030c179874b004e4f12061c0bd01fa01cc09694eb018e030c014805305ba055c697815b27321c24292864f14460e420add4eb00a6074c6e441578052055c9cc95ab0ee5055e014815727de21341a6839114461fb43278e9c82af56ac0b040bb8052014c1788147027a0abca7580fd00e602ec2d08cf681770bd4719870d0e1e14a4327808d9446027a018c00d073a00a40298479006204f4368826319061b4415780fd00e600549d0888f1f5202343278a82811b288c0c491811fda082c1c54031801a0e747d4804d022600a4253805301fe11e406180bd018e4b246f682d904c61b7c36d86dd1a5e023433586630cde1abc22f83852bba055c00a85f301fa4a7c511918100620d244d84031864e4604018821120ba08e481e408d90621fac6ab89f9011a0e1405d845e811b081c683826b146d00360898029094e0e740298479055a02340e2800d04620bdc97380c304c61b6c68988232762030c13186dd017a00a410a8207002a2ae40ad81570bf628da10ac053055a098c36d8d1300522acc2bb8a830c9e288c708400d80a611e43a582ed28261c440138147001a002455c8385153a056c376856113c10716156802900a60bc417980bd018e1d2c8628541004e344c55c88230efe43240ad8a3715661c3c0ba8b6e811b0ab41ce8053011905ee0c481fe82c313ac29341138b2614f4071d5e51132038c0b086eb106a1d6c4dd88b3092e255cab38003022609a40728d7f01f23d9a0b0c8b301c626ec44c95e502c205ec2168847038a2c3492687e90f6907161b987fd067a1ed49ad833b24c207144bf417b937605eca80884682f712ec00187fd067a554c3da416188ea1ff445980e31376123c44c95e5092e0584202842d096212b442383730f6649843f4930112fe26143da815f1192053446093211d460a7c1cb89970736130c125862b0faa355c35782f300da20c44e586191be60e3a0b0d5e5092e11d445980e31376123c44c817b09660cec0018161108e123c2098269042a22c446481c5060e110c3ea87db056a0c2210ac4750d1a226c4bf82972506201412588bf129107161348413119234a415f93e282c3125c259800305fa11d43fe89bb06e610343d99261260225fc400815f02d6058446492251d460a9c15484c32aae1abc0e2825482f71ffc3fe847908ee12bc3da884706261d541b9840d0f6626144c588dd11820af491440e391325794215849301c60bf496f80030f6a4304259884708f60fb2071d5e5113222cc0718b0d0f6a10ac0bd87dd0dd505ee1a1893b12fe22c4309875a81c722cc58684912bca226421589b70fba1bac3fe847507a205ec1b8837b108e498420e87b32602))))) (q (q (q (ReplayFast.packedGroup 6 0x24402d81fb03ea1a3c05685ef0bda1c4c2899374815b16a40b1400780b607bc0fd81f5012e001c3479536800f07ec02d8093097e001c05b944f288e17040458091061202b42148ae315c2121c57783a906760d1424e88b4815b024c184805b016e12fc00380d101522b7c2179215015a21fc4c583d6816f12fc00380a9012615dc02d81fb04362cac20d944f0991025e35585130a0202da003c4bf0126024402d81ef03f607d400385130a020c2c55b8751012e086410d816f162210a40cd821908a21d4418484eb0c5e33d42e8416f833636d4184862f02de584a0cdc4e326e9025e04981fb03de016c25f8577000e144c280830b156e1d440cd81f5012e082c1098fdf1f2a180c7ec409786162adc3a8819b012e084e2c78ae6833708bc05880970b222fea04bcf231e4e180c7724007897e024c2bb805b03de07ec0fa8405000e0c2434786572a6e17b43d687510b520c2c283851f012e058c0cbc0b102db3ba479286031e5d058e3458ae315ce14c4352944f151e2bba04bc68b043211243538531061a1f543fa896d11b638246bb86031bed001e25f80930aee1a2c02d81ef03f607d42dd8097000e086410d944f09921ff40b18451085215bc588877302de4ea476f8f9b1fd625fc29f82132a25058e10d81fb289e13243fe86ad043216ec34581ef080a15bc0b18751165614c44a8897f0d52236c2d485bd10d2272a0b1c62f033a0e7429f8ee6815b024404581f519be28f44df820903de07ec34984812a0a4dcc2838624800f025c2dd805b03f607d40b6800702c6065c76c85c5015a3b7a0cbc09315be2b8c2dd84bf0aee1a2c02d81fb03ea15242a2944f15de158443a8985118217841cc8ae10ee649547f3865b0ea1058e003809302da2b8c25f85770d16022c02d81ef03f607d4202842915c2121c0b1854904d62b8c202944f15de580c19d8345093a335a0b1cae115c6119c76c8ed3041e1714317887b0ea24c8453b8ed5079a1fd2003c09302da2b8c4c984bf0aee134402d81fb02c605bc10585c715be10a457080070f8615720b6c4bf012615dc26885bb00b607ec11780b1140a05b40b1816f0b8e172c5ee8f3308522fac00385f70fb63cd4961944f2b11001e21481fb03de3b9c045809303821d440cf8a77137e001c784416d812607d40fd84bf0aee02c402d81ef1db218bc3a886ab1db6143428f80b786161882056d44f0ee5025e05681f503f615c42dd84bf012615dc045809100b607bc3178751012e3b5c058826b016e117456f40b79f2610a40cf847d15c229dc51e8fb3079a3f5c05b8fa304b24fbc78f40b784960be42798f1e812f024c3a880ad03ea07ec2b8808b03de07040b1816d02de082c2e48ee31e4212f4779823b016e08bc5ee8429033e29dc04b8bea816f07bc771808b03f6070456f8429033e2b8453b8097937e3c1c003c09704de001a056c1f503f615c4049808b03de086410d862f0ea202b40b7820b0b922c447718d171e4210a41d7819f042212f41d1845114ee26fc7668ef31e0e0284141826908be3c3418f8b04815b024c0fa81fb0ae207bc25f85770c5e1d4410c821b134a022c7c98ed7017202dc0568af70b0610a42288a770336065c7d9884304e223ec27a8fcf0a1a3c7a2c1c05b0b76024c25f81f5162211763db8fd5097a1dcc349848127be39bc44a430986121174574430984320c222bbc117088708bc22145719fa23c722b7c219043656322b0c22f15be2ba43dd8aee86970d2c22042398cce08e22aed44f15dd12fe0fd8a5f00b50d3e1178bfa861308bc5fe42bf86b60d24582405b80b610ac04995e480b7016c14ec09301c5094e28c85f0846b437489b828322f10746029830880b7016c07f84bf03a2016c21741d181fe05ae15f823480b70d6c02d40db801a4984437405b81fe038c2c984b1085a003448e80db03de07d40e8840500fa3e7c7fd9087053a285c28f88a120ca1464286807f12ea0f3483f90810fea1c0401b805a81b712fc07181f5080a01f44b7800d085a1ebc06d891d12f20d3c2c9860f09620a7450b851f2a9a227483285190a1a01fc0b588a720fe4204057825300b512fe24f95e4873b1a9c25f430d861a0e7216dd2bd05b50236213808c88d7191c39a40678e96019a0a9c46b02a515362d186fa82671aa409941b38d5e06ca1bfc6ab06fd152e34489e88227044c544453d821a299a29bc3430c2514d60e0833e807704a401d44df88822cca15fc029057d136e30382cc886f10dc16642ed85da56c2262c6830a950b1e1a182c688f7192c1858e2e830300540c042258ea2091406541d583aa0892155c8bd103208cc43e86a90b1e14c4a1e92b30b05037606e89f30556262c474941882af055c205436da9521efa155caaf143a0aac4a2413788ea1ff409b893a86d30da4029836c88db1e643a894ef0195117610d8b2c88a3086c58e444984362caa221c21917f1109600689d7059a19ec21284970ae2110c49a844913620d2422888d704d211744a382de88bb478422e91090ea6136c475445d9e0602548854451884e02d48a7444381c649c4366440986a215443fa43ed93ae1e7433d822901c624ec1f688cf08ee261c4558755002e109c1bd89b11a62092c1df80b5004e10948d58a5b0e8638b21f6c4df0cf509d623a89510d1a49e413a43d3953e180c3009024861b) (q (ReplayFast.packedGroup 6 0x23601a8053072900d6011805301fe02344e492a508021e043ce8035000502360118029011a26a433d84410716000a046c053004600a450e801d006605243428473100e26144c385e11156023406e8d312926092c1fe838902be274c45d8303122103760298023005228740a4868508e6201c4c38909000621f41fe854b029502360298023005228740a48771011a000c06f408d80a6008c0148a1d02921a142398807130e22ac00e803306f616ec17e8d312926092c1fe8477084e0e242608e1b011a1dd46b8936c806700cc06e88bd01ba2914029802301ba069419d81490d0a0694014807113e629520d2c0290cf50376011802900a61dc450e8033029203fc06e84df01bf16ec41d87b1244e3d8c90b40dd8066014c0118029143a037c0a4848b01ba26a44ac840f2a16239c4b08a972a3903762dd80290842037206fc033004605242dd802900a603fc95284010f5e103c06e4033804600a40298003006629b4475879d14c6261a019c0530052008c0d28003006627243c08035806a1e4a019c14900a600a40118a1d034a0cec00182a10d0a11cc40389871156255469880330ffa12444bf814d116214dc11f824f1c361ddc3bc875d0b720ddc1bc80de834b000c3d089a9071619ea011c149003a00a4029833b02361e840d284710cf607dc1b18477000610b4150802312b227c424b88d10826242c52686af1b56445c1e7861706e25682011c0290f4211dc8558493005210b433d80b50ec21dec29b88b911121efc0c68a0b0046568c40e859683ef00a408d8a8c834b00a408d87e30052046c2b9414f84ce4a5208dc05303ee06943aa92a50292053c00e85e3085a0bf423a8497252a25fc4c288810bc207f40af8303122e274c357811b0f5e17a42b241fd80a61e743c987bf031a58320d2c14f08ea05243428807130e25840d2805306761e3c3bd8792834b0524342805308ea201c4c388ab03ee053c17e85bb003a00a46989493049602a40d2848d0922235c45e837b084e11dc1df81fd07d906960a781490d0a11d44038e1b003a014c23a814f03ee0524342880712fe22c40d287fd054205341b8820f0ef60aa4358420f88ee1a1440389871156524c0548d3104960bf42dd842d077e07f62168477005203fc24b84b726c203a422f81fd07a20ffa0fec713054a1f243768c62834b069445e41f7893e260c0a7849f00a6131c17e821b0479053e0a486850052014c19d800303ee22f43ce8755127626144c585e111d220ec210950b059e1ec40a7820b24a907de0fb848b0006014c0a486850676131c3aa842114a907de00186b3046605240298475254a24ec4c488531306261c4b089850bc225fc44087550d0a0cec354809303ee279c107843f02be54743d8878f03fa15fcaac41fd83fa07fc202855883ef052401480a904160a94191883b2ad20c0c48641a58a6e08ca0a4c1a500a6052400187650052247c3aa893b1c361dec3af41a5829209bc4924149803a014c19d8149000606944c1817d00b600a441d8a8d098e1d5432781f703fe1dc408f8ec52922261c4b092170f2e4ac42c591470b620a1c76190f283ef193c26e85a10b6106de3aa92a5138e087c3ce41a58292000c4c180610039052600e82fd06d20524216806082930bf41b4801d00a605240d284b103ee28940dc905723c206dc80c41f7805207dc5378a1d0ee2485a0fbc2fd23c229bc0d08a1d0ee2451c134821711ad069617e81490052014c0d2827123c207dc26e8ec30a3228745d0427180a6007417e83690292069423b940d149a280c17e802900a609c41258a11222e13344f84271940655dc0978d971ee240bc88b821104d2235a0fbc5ad00a600741b48477281a052401491e10c82125c35786170f8e56843858b230e0a575c22c8a1d2baa04bc09a8444834b0bf451281b9140606948f09013036f09a446b82170fdd06960dc8a25140640ba0a4c01d06d211dc029837b016a109c249940d029207dc86781a51b5a1ba437a8069036e3834293801304e1069600e836900a611dc213940d029207dc8678493016a0dec68c8d7d1cbe0694293801300123834138c341103e14a401485d725b6177c2d08d25143a03a418e41f786d2257c00e414986f63b0c0a481f684df086c49a426381c620cc137822504e22ca41ea8af704c624a44ef8ae3160a2c7412d8b2a84c709c459480e304de089413188330b761ab4225847f102220b45888f3f2a5a2ec418280a9271109c6071826f044a09c423f848116222da457b427181c609bc112892913be2c1458e8ae318821f12137c0e310661a4c9ef833d1599098e07188330d261ab440984db102e2c442258481105a2bdc13187512536138458e83831651098e07186931066205c2408af70d5a112c41684db1622204c5d882a301722c744458b2884271eb43db87b11622136c26f41fb88f242aa02ec6250a0e11aa02dc05b000e02dc0458091085a10ac0f781fb03ea125c2aa8d9d106e066c6f993bd19ea434402e87a71ff2098c4df82b308be12ac513419ba6be3e9c2838665156d05be43893de82c72b8c5fc8bfb142a300a05bc209040e26fa056c6ab0d964e2c2838d60800f024c25f805b0aee001c117821903f60d3c50a944f1805001e04984bf0aee016c0fd80b7000e1d4405683090b56058a056c093000e1d4405b84bf0aee) (ReplayFast.packedGroup 6 0x14449ba423f824601fa0fbc15b03fa41fc02c807d038208fc83e81f70a22421a0fbd09109da0524842852b0e12093c47f89330c7a1fcc2dd81f72119093e27a871d283508fe848815b03fa41fc02c81c1047e42341278267005245d45114267838201640fe907f02b608fc8468149210a038c13385c91f3e012c0918115021201fc777855f1e95099e0a490850c7a24bc84393130a2213c42ca807e849f052484285bb09c618f4497931309ea1c9484393e120c908fe0a490850e2607dc2dd863d125e4c4c27a871d210e21b484541f78f3e07dc463415b83fa41fc02c81c102924214847860127ce23fc48187f10fda24cc431907d211a421c31e85110b7601fc0ad821f843e08f609180e2843f03fc01480850ee600ac1da8f9e82b707f483f908f029242140e090870a2201fc30093e711fe24cc31e85bb0fda423438388fd12364244276815b0f3203fc09c804709d621b429d908b0af616720adc6ab02b507f6276807d0382052484284cf0a4a07f42d2821f211e18049f388ff0fe24244499907d0f3218f431285c703d63e7a10fc1c1041f0524276807d099e14a4394908524d61cec84685c527d223cc499820e83fb0524276807d099e14a40e0908503fa23b4479931312664f9c84787290e764b5484685c5041f18f43f985f70c0641f467a83eb1ff507f60a484ed00fa133c294908527d242340e081ca83ef0b343e741cb8e0e0524842873b24d61b9c847860127ce23fc499863d0b7654b416687c8837b49ac8474149a10e02cc2908e58816702cc28d807e8167162c03e80b31dde04641a980b31dde046428490810a2a41fc2a28149109a1cec845871b0af621940c1d3250b39052628490810ca202cc77781190a2a41fc2c587051c6642249c481492a120772059c509210206f432586510a2a41fc09180b30396075c7fd8f9f00860352059c02f00b202140d0885b10ba14ec949891b262a02cc2ce4149824600bc2c5805900fa05140a48183010a068442d88590a764a4c9899315267e02ce37c857b016506f628490810a2a41fc017858b00b201f409180e3028a05240c1808510b621649499313267e163c2bd93151232422a0c1c71d0e4a422c14c9064829339640a2814703ae072c7cf80111ff5042e014883b212100ce019810b0eaa007419d85550eea1e3c4ae92371275042e0c1814906c6014c00e810b177a30f407288370aaa09dc6978f85025e1b4414c82611321042e0198753003a0cec23a8973130e25840854033803a07140de818d03ee0524029821f00663114667815386da14da019c03303ee014c10f81bd031a05243ab820e806707f410f81bd031a07dc0a4801d067608f44ad895d110222c446488a70f7e36742aa87d50eea1e8c11f82a10066054c6518341191508fe0fb8053189108f600e833b0217042c2aa421f83ee05240298071178e303434588bb017222b446f81f11829083e1a3907a837b007441b81bc83fb20dc00e41bd803a0d8c0fe86ad0b4a28ec175864b1b221dbc3648665041e04d40978d2f0a1e0d040de81850e8a4f6c222420f803a3644175864b0b4a28ec6ce801d06c61ab45d481a10d5a1b2433482770d9e143c75f8745068206142ea84ab26e507f62aa801c83ef091400e4183838a00720a5d5b5027d052600e88370292052c00e84750aaa1dd40e2836306762f3c27b8bd0829300740e28149042e19440d0414b829200741b180530296189c6158bd9038a31a405c818318f6085c5be95030c9a31545d88c768307191c10b8b7c82970074122801d00a607143b8414985d60072075ca1901d6465c30591a881d7180c20140df8246044471540dd811a0c240468ae901ba08a45ae40dd926a023406e8bc101be03ac5f187e9048a306a075c477085a1bca06fc08d15d20d6c49a883918361d540738595181d037649a8837126a49340fd8bd317e209a43568245092e540c2f486330ee6452a046c0dd178202345f1893501be2f4c1a180eb106620dc60d8bfd0eaa106417340eb926a1ab406e8bc1011a2ea4603875701d62ff412286330ee653ca075c0dd17821d5c06f8bd3011a2f8c20c80b91095037e06e8bc1011a2f8c49a80df106620dc60d80eb17f9037e49a86ad011a2f8c06e8bc105c62ea45fe8c0f087a301a06ec32f126a4d8c5fe86ad18361a34029808d17c6105c1ac80dd14aa18cc3b98485230218648c3408d926a02345e083510d5a037c0a4883308fe24a44ef8bd306d20dd45f8414981be2ff4210808d17820d4460d87550292301ca4880b9059d052606f89350d5a060ca38865116b9037e0468935048a15546ce8837038a1cbc17183410ee201c413d8bd317e209a48a3408d811a0fcc5e9408d926a0cbc60d868d069202345fe84890d5a108452a80dd865e306c02989350e961d4c60385a3018e51c427d85fc811b4d8c49a4035803a1ab424c843706c61a44029833b006a11045b38b570ffa11cc3aa868d12761aa4013897f130e039c4b0878f0eea15e46b888db172616a425c8677172214cc3258b2308a500d600e80530d5a126421b85a304362d8c5a78755084224ec4c28987264225843e68a43081100ce23894e68047484c8d587f32405007601a801d00520f7a00ec01d006602342148035093e008c0148053143a1dc441d84212371023601a81490046068404684650551))) (q (ReplayFast.packedGroup 6 0x186af28061130600a400e8a0d020a10a441d835924fd0186af280291152018440c87b313060074506883b24c224340c589850bc24c84132892501ca4a9415683bb0736265c3ea86012b960b243ba82aa81cb00a43f488a880c300a4454801d093601841f992a510761d541a894d71ea6462a030c98300c208cc45e86b3092200a445480e5043e2604952421f818e00744174061805222a423a898313a6243445e887d046614c425c8925085201820e5c02901c5069601880e282d315441cd408382d200a404180e282d305a43f781cb0fc505a622b823102d2288c48f892b10561a3420a944282d308a410b80e3034a05a446b41fd8dda403c6a941ef8ee608c40c28fea839724b43d8868d107a08c4a3b41538396046e35881ef138e07f43f1811b043e1fbc0fe87e303de271c35887f90342054c3aa823d135a275c11f80e31b4225fc46489131d46374441e892d1d161db211fca250fc6271c3aa87ef0ff20d5416e855700f21fac17f423d84b6275a10fc1fd0fc607bc4e386b1023643040f781fd041f108c3f1411b8342046c001860d01c507f601482ca83df06840f78faf0fc507be44c849708f21ac43fc803313ae07bc3f78a2503fa20f49308d3f1d4507f64eb848f0342031c1f989ad158a1dec3df8883110e48dc45b8da10e960bdc14f831083df00cc23c81ef218220f20f7c017135a275c01987b324c225fc4c2888126421efc25984050481054e0f781530d6107de057815a83df07bc15d8ad104322d6a0f7c1ef106e054e44c818d034200cc2d081b913ae005c39f89ad02a62cfc4e341ef831a06840dc81cb13ae164c07183d10066005c014873f135a2b143f187bf1ede3df4441878b2bb5072e46981a083931e2c90b41bd973a0e145ba415b85420d0c4f3414988961cf2091c351049a000208ec51d258d03d60ac8d968197176444f86050c0240e202bc97103110156023855e807708641a7402b81ea102a000c02b007639640a4908503c60002015c03b1cb2015402b8ffb20ca00ac83e92b1210d00ae01d8e5900ae419402c90810e7201547fd8149210a1fcc3f8908d25ae423a000c03b1cb2052484290870196423c3f887ed20fa42340ad8001005641fc28884ff09ba01fc84093e71206218c10f402ba10e052484280cb211e1fb484687070076133c470815b02924214065908f0fda4234843803b1cb214140e590808003056c843803b1cb2068401590810a0a01fc11e908700763964015908109fe41fc282807f02463fec017815b02924214065908f0fda42343f8907d000203fc014808510be24cc31e811d0b764e947cf415ba10e032c84880010076056c840872b09fe141483f807f037a0684091846b0f3221040a24123807639640178149210a032c84787f120fa00040f58f9f0b8e048c31e92e1010906f684384ff0a0a1cac348814927f21d1c2b6415b82924214065908f0fda423484380010076396401581a10b3e01fc436908b0af6111c5d140cb8196421c6f7908100763964107907e8197421c000803b1cb2052484284ff20fe032c84693e90b8a293a065d26b210d00ee01d8519210d00ee01d850d210d00ee83f8001007601fc0a490852102148c0ad81c9211615ec27788fb2526032c84687ed09a63bd484740cba102052401d852302b6000403f81c9211615ec27788fd12361c1c0de907d0f0a4b5484890890dce1b94405876b26161f2429d8a6f0b3a03fc06541bd829242143f881bc839342040a4803b0a46056c83f800100fe42147819089039242343f987ed09a641f484788ed21064c4c99e9064839300ec0a4886d0a45056e0a490850e421c74392908f21164194841907d0fe621b4846411d8b8e072431e410d8b1e01f62248ae68077147c8434001a10e052484286350bee01f40fb850d0a3e0004840807f0c02423c01d9091103a07f201dc09301c60474af28eef001a00ea03ec149210a17dc086826700fa3fec30190810a1a056c72c407d8e520524842807d1cb207bc83e87f325aa4232086c149210a17dc1278149210a18d40d0859f00fe14ec31785f7047e3fec30190810a1a13fc72c907f00aa00bc26a88f710c602140868af91e9508fe0a490850c6a06842fb823f211a1fcc3be907c847f1ca42cf81490f3e1c1c12194390a6638dc2798c6483ef421c0a490850c6a18bc2fb81f7125a068426e869504ce1ca411f8ffb04de41f43f9926b211908fe84381f70292421431a81a10a7618bc49684dd20fe396401784d511ee218c301805521020214282823e84df4b4c1f594830bd5099e0a490850bee093e84794030c023fec759908083ef421c72c81490bee00ac840872b03ee500c74c8ffa83ef421c0fb8e5883fb421c0d0908b0292146428f807f0af61ac43a384f3282107de015908103ee13fc83f41f780fa3fec02a802b21021cac0e08149210a00bc28292d500fe4234091932a82b701f47fd80550056420427f907f005e141403f872b0382052484292d5211a4fa447b8863010a04347a593f9028242243c2908a80fb00ac9729080805701f40a4908503fa41fc0ad802b0c063fec72f8def1b9100ae843815b03fa41fc02c81c10a2201fc1278e5f20ca0a34392907d09ea07dc4818f9f10c600ac0918084849f01f40a4820303fe07de0fe907f0292421402581eb1ff6180c0fb90870e12) (q (ReplayFast.packedGroup 6 0x3f4c7de42a5803a16840a380c71a050a8e4be93d310890a86732828b20e50a36346821708ae4d2c46b424f800629a407140c38006072c22b8217018507de3578c6a82d743fc1438e82808f00740208046822710c412440038d9a2a24006824f1512003400183870226048c85994da800708bc11480ff066e000c0b588ae80071b3419b828d001a086400181f70f39000e2168003269226c2146c28d059a0fe2146c22f0b260b6440c411d83d20472138c7b11259060e0c1933e84df1c3c73f42678b6a2ada132c35b06a2090212dd1990a32464a127c01d0569093658d86330f622ac205cc0210ea6038c05c80210ea6038c2aa88371b3a540c9268b1b0ee623bc9134215842a0084afb898712c21d4c071855527761dd419d878e842b00843a980e3017309040688771017220dc7a0402195ca085458980211652038ca818330842b2b9410a821b1651085610a81a1042e2b9210ac0e3049a085459b424d81c6093458f94f1167a11bc94a89850bc2099434384c2849b0dcc206824d265e2cf2126c0e30cb20a8c26142438a4226ca023c047028d0906120824315ed090607182410986093c58186590499093e12084c3049e2bf456d80e304b61a1c57a425b8d0a038c10b8ac72a060c3c579424f81c6090453084c28483090c57b80e304822bcca81824d958e085c56d424181c60904563824d160649844c285e104ca085457e424d848a038a120c0e3048209145814241883e18d4126824101c5093607187ad0f6654e4581424384362b6a120c8691b3908ce59e80b9160506460c88ecb1b3e4ccc789419185160a447768ec926663bea099c191026508c61f9821c83df288c32981e503dd0876030842e83cb0b0c34e863a8053079482085a50b4200a42e6904b143a213455a8d2f03e30fcc05d41e5803a407c42687050f16412a0f0c83724e906ee2ee8f50814b029418e41ad8f622bba0d4c83d049a271a0d1c3d3074105ee0bd914d03c63a020bdc1e103ca3a220b0c22f195d052e5088217068626c209fc3bd22ed04d600e8146825f0864038412b8256045e08b875315de086c26f412b845e110c3a9850281ef1ecc20040ef9d123ad43c38eb681c308645e6408d8f6627d2029c65115f21492019c22b0439007600e80f70065013e26e864b0a9900763ef801c806b163c0f88a210f2d00ce00e808d0ca203840198b8f01de007402785a3006a54245cb4035806603840298b67011a18ac027801d0fd21d545bf803505a21a343b487b10c962e42077c03301c22d5c0298b67003a013c2d18b750922542422081bb171d038610d804f00a600745a780e110662d8c077848709122d545a88b5b006a1fa45a940ef81de1f540298b4f003a03844198b630eaa1ab419d893b0aa6261c208896116aa1a8c3c740ef803a03844198b63011a18ac21083ab0c962d72070c01d01c2013a046c01d074e013e00e81a1011a06b40b085a504820074029804f026a14b402380d3003603bc0d7933102f503be0278053048204d4296804701a6027429595b5025608cc24c94210bce0ce2027c03306d200743a3803300a6013c09f805b0486513c241404f8482014c097831b064614b4295804f01de2b542758d71035103be02982410a5a186c295801d035e04140a5954f046226f2027c0f101de04bc02981a30dc6013c5564243893204fc520836714a50906120824300a656d409a812b0066007436583690932093ca9581af1ae22074235424f89fe1c240238df927c234340694243806609041b48093027e03bc19180f11ae254ac1218709004a068c2754243806600741208369012604fc0788315093254ac02583dd289e00cc02984831e6e19f400e41ad8342024c0d0808d085205841018327112606bc0d581ad0482179c0bc852b157e54aa120c5a5003906b600e85a50852007410181ab064e2dcc0bc81a700661b2c1b48499155a0acc52892cc82c305840d0408d834202340b0c65100390236046801d034200cc0d686ab0b4a024ca82866902c208fe1b4842f093a4b8c4b581c789f24b940ff8abd0101058600e85a52a0a1a4c0b080530cf2024c202803306761dd41b48323027e02a40e3844108ea174a0e3c1c72a762954167848709162ee20e3c467038e128ca4f88e6847b1aac5c18749156d08c6a278230835b023400e81a100a6169404981ad0db608f40a58524847b06b436d801d0b4a024c0298709029614aa0d6c033003a169404981ad11c24d749b8801c835b002c004858703fe2dcc21741a98db6052e94f8841029505860298160814b029433b408d8342024c00e81a10ca20684046801d04060c9c0a881bf00de014c61285a5027d0586118813b843601c2046c01d034202342d2803306d2007432386ab266212740498203064e08f40d48f9d0c2e1c2409f852506461874971408d806606841b4801d0c8e067c046812f026a04ec52987471481023600e85a500660da400e8647064e080c0d68b73056608240cf8179155a224c35580530d960c2c0b0849d2a120ce417d8d810ee2207430f85cf09fe36fcaea808d043608c211ec203064e14b40a88ac2846700cc1b4414f999a332c0a78cce81ef00cc2df8475003a1ab407b82a9031508c60198053069504c609881d703863942098c1311f31087e9ac833c8317085c046415780663d52072c1571355) (ReplayFast.packedGroup 6 0xc071801d09ce4612007c02d0052000c071800f23c207c4014872d001e4f64004801500264ccc8f08a170006038c00e876d01a604f2007c003039600a4396873b1e9e00b400780e3003a005c05a95c300d634f4072808f069200042cd81a91a5e35c40778089023d023e014872d005a000c07180171e9e007423c880f005a02d400180e3003a00a40e5800f0e5a1cec00b827d030201acae1870925aa35c40f785f10113146c0a2402d9306003e007802d0006038c00b8060805b03f400780290e5a000c071802d02ae10ac13e8d3d057100b600180e3156a00a47a780fd001e0704396801d1a3234f439d84e7204e1c240858e9522d2456c149887722aa0fa48c8400f801e000c071801d0052003450b872d26664f640a2813d002600242d080d2801f003c0148a170e5a000c071801d039647849998b8327b217d403a802d1b5e09e455a86491bf20b548c5402d8bea000c071801d03960ad401688bd254a25bc4868755033a408c2b18770805b00b410d8a44805b27cc2a984c6801f00a400180e3001e08c48f0400f8006038c0148a170e5a00740e5800f055a12741f9933317064f646fd8009274200b40fb8588805b286c00180e3003a041445e896f121a067480d8e4a801f000c0718029142e1cb49578075001e146c1014029805200b400180e3003a023c6cd803f0e1611f405d800d2182125c12493ef109a1cec30b839f1fa627bc04489530cd606e40ae845e811f039c030802d0006038c01480e7011e11e404481d10036147c00b801d218200344f1800301c6031c0d080a90396030c10b82750cf5039e01480bb001a11e4016800301c6007424b82490a4210c4286808f011210940e880e70d5e16d430c86210c3e4aac93592f2817700b407e8982805302ec01680fd20f2000c07180890a4200a40dc92ad255603d409184970d5e185c3838253010611dc1e240f5817600b407e8029037203d400180e301124aac0c685210a1a072c2fa84970d5e185c30f87070faa094c1a887a10f3a271c3d78765091e074a014c02d0a421464286851f04f202ec07e9079025a00a409f85f50006038c00e8e1d134218842ba8153092a052a014c12d0bea00b4290800301c61464286851f04f202ec07e9079092e04fc70e89a10c2e18843838cf5144a346c41881e5005104fe00181cb143a04fc89a828321b104fe0d08003039628740e7901705064022096c02d0a421464286851f04f202ec07e800301c600740e5812d143a04fc0d0412d8246125c00180e3003a38744d086170c421c1c51281531a360b0c80f41238006038c00e8ab513fa10cc8aa40bb805a03f483c80bb0a1a14844c1800301c600740e58017141603941a480010b3606a408f8a7301dd047e0c98635203d03be00180e3003a245c09188288177000c07180bb156a005c0e5802d01fa41e400e80b50a3214849cc80ef0dae17c451181e5046903be13b8d70817700b407e80ef017503f6001829c81df000c071801d0396550c94d83ed01cf085c0a940bb8006038c55a801d039616dc13c85f5036e462a031c00301c600743aa815b0502039a022c003034900c60188001008a3cf2018c6bd052a2652016c00301c60074016803100c616841528147111a031c3c582791cf20a0c15040638692000c071801d03b6018c7628e79156a0a2414184971d3e39947e9870b1c8a21349f786171c263b0433586630f123ab4288851b041603bc2f68e291bda0792031c1db0006072c50e80630176047c3a98a8c81770ab400180e3003a11e405d89e105e6096442640638006072c07e4031805a000c071801d03960a54148828b0062076c03187870f1628740eb836500fe41d417a8ab5109a04b44918d2e83af000c071870b109a1cec88d912f22921ca47e9851b156a27bc7dc8313001a054a031c1db0006038c8a3911920e62ad47e98fb703ae0684006842d216500c6016828b0522000c071801d0b420a940a3888d018e1e2c13c9072805b000c071801d00620d94000823b00c614ec2d08147111a031c13c81f3050e00b488486ff0f0a442c436881d109a0e4488787090f361fb40b58e9d07c6142447688f72202218c02c8721010a20fc0e0874f142107ce13c800301c600740f98e8c84f3000c0e58e0083e7000c071801d1cda000411d83650dfe1e14747886d103a21341c88e930e121e6c391816b07c623b441f874d0e9e1002031c00301c600740188365156a00040e581db00c6146c74e81f31d1a287400681a1042e19ec3a988ea83e7000c071801d03960a1c0f191090342003450e406383b6000c071801d00620d9455a8001111a09e414391090f0a018c88581f321fd09e60ed800301c62ad400e8e8d0f0a018c7478e8303e713fc28a8df883b7000c0e5817b8a824fe2031c003039628742a1800d066223aa022c285052639b2018c00301c600740e5870b054a213439d85410e521cac031851b028e340c022817b149600c455a417b8006038c00e851b069a3f4c18081a103e619240068429156a09e481391690c162772031c00303961c2c39d80e3054a1504426801d02f6068415d90b300c628745cf918b085a2ad20bdc00301c600740bd82ab1fa603bc0ed8e3c85771c2c39d80030396038c1528541003a003455a811f05761d4c8c542bb801a0ad600181cb15190aae0bd81e303ae)))) (q (q (ReplayFast.packedGroup 6 0x3a1c02c853b01fe1ab4a8483a725c638dc28a916f22ae1c04017955e80d3000c0d084470119018e00181a1088e054c2d1801d005a051c063804913b600748b5404f80060684223801d0b4600b40a28af90006068401685a3088e00740a28141070201cc0a380c700f100b600181a100d2054c031808500ca1a944ed8359065e031c5cb804f0ffa11d45c8802d0a2e1ef494c4085800601240d085a3003a0e9c290916a80d3000c0d085a30d222a8a024c0030342168c3488aa30006068402480690b4600740a380c7028a0214293807302820e0403cd29f2a1201e2042c0030342054c2d1801d00d2051c2b480851752051402483810282019440e808722c237348c1855b0c16408403781ec810f06842b480c7018a1e2c0de802723b20014556855b0c1605648284085800606840248069010a007435c81c92309021600185a3003a051c0a2852b28e214b403986ab0ad250841c0406980060684274800303420e9c001864b0342111c0a9806500d2276c1ac832f04ae2d5c5c88b970a5e151a034c0030342111c031850b00ca012400e806922c202142be881d1ed6460c094860b2042566ca6c4085a2c215ec8bf40698006168c00e876f12ee04a494c40638006068422380688093068402480030342018c1d3406582a63592031c003003a06842d18063028a14ec07f84470a2a14240a9808905fa021c196808f054a0004018816b07c600e421988ed11ee0f2407d886300ca0a1c0428059220101967428e6d00ca1c94139408f8006068422380c7011b054c4ed4087800602240d0806300d6142428a864b018e14ec07f80870f121e2c04782a5011a39ec1418e66811b02348588287224d0236017808d11ee218c042828b00b244aa047c0030342018c0358089010e1e2c00e85a3028a0314556820701e2111c0a985150e5a23e419283291a264fe44e189a107c210d41d683da811b00bc1f1931521ee43b4380936121e9021e001850903420074043857b0f0a45a48b186b90e0a4fbc97140878a12145429d801d01fe4594747915900b200bc042885b25260f8c043408980060684031806b088e054c28a801d0b46051405f80c7037a33a4030877b0106442c7478287010f0a94059408380061a44393898d24561e0a035c0030342168c00181a10d2205c46f4406982a637a2031c003034214841d34061a22a2dd2024c0030b4600740a385210a321532022c1a1018e06f2016c003074e0682015c21f0ad500a6001804302a201a499880d4802f4c2c3d540158b8a0c22007c741000500361608003801e00a400680030396085c22b841f0cf6245434686350119003e007802b1ae21abc00180e3001a07044c180170052072c69783d90f95003e015800301c600340e08983002e35c401687e70d5e005423c8029003a072c00781811c0a3a6c0d88d2f080e4324024400f801a00a402281650186003a022c00d0052115a007c00f1fd900b6014800d0382003c00181cb030a1dcc51182211fd900ae00681c11306125c00681c1002a00a4001811301c500a600681c11306000c0718015001a007410b8424802b00340e0800f0006038c00e81cb005600b40148017042e284433d88d70d3e11c41368da1082a23ac4c3828d150e258400a843b05523dac16f80dd01e205fa00ac351002900b600681c10006072c10b83e7142100ae016802b136100b60068003039615cc00a83430eaa24ec4c38961005602543c7402b842e003200ac00d03822842006c045002a00b400689d70006072c0308063092200aa022c00d002a00b441e89d70006072c3f180e3080a103402287ef138e005c163802a80c7005400181cb092e00343f1802d107a49844c3896102360684071801d00c200ac03587ef1ae21dd40318371010e031c04182af2bf2162c4f140878006072c00a802d001a083a041c01d08f2031c75840638006072c00687e3002a00b441e9261130a23044bf87b308ea1ff40d080e3003a0534031839680d7000c0e5800d0fc60054016883d24c22614460897f0f6611d43fe81a101c600741b992252946018e09b829f0496271c23c80c705e1018600680150236000c0e587e3005a20f49308985118211d40d080e3002e1fbc0418373045900b624b8477001a046c0d0800303961f8c071801d218212cc3578405005a0fcc4e3893b0eaa26144c3932112c210245378270805b1fbc08d800f0006038c00e89631359003600180e3003a00549cd80150006038c006801d039600b400b849500c21e843ce92bb0f5e21bc3fe847501b61ecc2478373081a25fca21814d265e2204464815f053e1d9475189172572190c127818d2a2a37ea030c015005a125400180e3002e0034007801d0396018440480ab1276261c4b083512a3a1e3c8be858b0eea01e44668093028a344c19284ca80c3005400180e3001a003c00e94da805b00540168003039600ac006800f01c600741a480610f5e21bc13480f7220e4604472827a80c3000c0e5802b001a0d24071800f003a024c03194db101100b600181cb002a00ac006842b069200b400181cb005600341a480e3001e00748a780d90eaa018c462917d00f2021a016c00f0006038c00e80bd10dd005600a80298006038c55a800f0006038c00e85f52309005600180e300c2005455a8a1b001e08748d940158006038c55a83f3001e) (q (ReplayFast.packedGroup 6 0x16c0498041040227e430e80150b9e1c5444787d128ae41aa00ac18d01f2025c03f8381004234bc7fc812d0f92043400a409786d60b846e7407f80fe0d6c088916a80ff3de40938f6a808302ac03581ad03d20174020881d02ba0da41c04041815600dc59c8091031a06b40e8803900b6024c0208189123a511c96f807f044a00568f2801523e901fe010810d109d010605580bf00d219a45b983b7074a0acc9fa4037815600dc0d787e700b900de0d680ab0a4606340e8806b0326016c04981ef006e18746d8807f0082097c83890070a860f2c0108595193d01fe40e80ce80830a1412f881d0f0a44f201bc0ab032607bc0d6807f017e01a402d85f7038221c40f480970082171c01b40419f9201047d54037806e136447989330c7a025e8d290d7050a44ca03fc7030dfa438a020c2851f69000e01a80ab0bee0704283851f000607a48de91d51fb6171c01b863d12624a4c26c87030dfa42f48ec81e704163c92001c0ab0a3e141c02d820100062ce48cc804123a9000e28f8507000642f2018c3b91019000e283805b0a3e46640558003137e584433880ad0c4a02dc0498285051e44a48b08a7b1afa0fd41f7831b27860c64257803080831fcc8ed4039817e02ac07185ad023a07b201ac0350a26038a01ac041006a1c5c08281a4806b140428c90bd0a02133c02d825b0a3202fc05585010a26025c0c981af0e920a14894403185662904a048334800305e439582e513a605e427c872b27b202fc055806b01fa018433c8669027e05e428684ff09f21cac07181ad0e764b5437c8001067600741b4836f043a1274156847d05f202740e39351006200e403f80351c923aa42e38308806b0a1c01a407f80fe037c08b90ee806b450c01a811680733ae486e8287226d00c600e813f0062007419d8121006a08e2018c5b30241000605f80ab01fa018409f806b035a17dc0e080311d3a0e4404e92f3027600040b580390b8a293c26c413b846e04ec1324035888600ec08a80350ea608bc264816284733ad47538eab0a860894010423785420a441418e7882f302ac05f81930c3e37bc0558179046e3d0c02d8524846f02fc05581930c3e01ac0cf81ad056e26fc2924179815602fc0bc81930c4207a42928709034908b611680210b2a32ba116c5990b1e2caa0fac0bf03e907e62d681ec831f09543db818e83eb023c15341ad81fa0184027817b01fa038c0fc81ad015601ac29681f503d206c446a8231045908d63f991c6846302ac0ae422d815614b404980fd009e08b41129366845b02ac296809301fa013c01080ab00fa163c9b34227844a043401042258aee164401d421d9b7e0c220fcc1f9015601ac07180fd009e39ba0fcc1f900b602ac10080fd009e038c137806102f6148c30e85ce83f302ac07e804f00c2038c0ff8205035e07e47ac870f043a14ac30e822500d6038c73790c92b1e384a112c0fd0156013c03087710e1e038c6778f5900d610bc258847919ed088610d8aee843b07e438780ab032602fc27f887283f302ac07e804f00c205ec29641ad80964b1204ec1eb017e07e40c9862109f203f40308669036204fc0bc81730762208404e8081147a1dc2090c56f035a0c2204dc1390136051204ec1eb017e07e40c9862109f22dcc21481ef02e605e421680fd00c219a40d8813f03ea0484410823f0102071c51e80a1013a0514712835703ba3a348848287000106760ce81810a0a382a107c01d217104ee09d834a83ef03c4042842e8007099c00141f38486000a0f0c1e1000507c6230800283df08f4001405380a6000a056c0ad0005025e04b800280bb0174001416f82de000a0f6d41d0005066e0cd800283cb3e9c00141df874e000a0edc47b0005075e1c9800283a7111c00141d1a822000a0e7c2390005072e549800283930e3c00141c5838a000a0dec225000506e61bf8002836f0d840014107820e000a0d8c46b000506a632c8002834b0df4001419d9476000a0c9c30b000506363a380028307077c00141398272000a0c0d3df000505fe287800282e3163400141659412000a0aed35f0005056e2c2800282af095c001414da6c6000a0a5c9ff000505065388002827f29e4001413d93d6000a09bce77000504b66ce80028247308c001411f9366000a08dc9fb0005044e9dd8002821748f40014105abc6000a07ed505000503eea84800281ef540c00140f582e2000a078d1fd000503bea27800281cf4dc400140e5a5e2000a071d3310005036e9ae800281b31f3400140d5a716000a062c2450005030e2aa8002817f1aac00140bd8c7e000a05dc64d000502ce32580028157191c00140958c8a000a047c68f000502363288002811320cc00140879072000a042c837000501e62d2800280e7167c001406b8d96000a034c6c500050196360800280c71aec00140618d26000a027c69100050126100805b03fd00fe1978540804f1d2c0138a27139a00fca09837b046d01168c281c923f100be3568002805b15ec38e8182801f000c0d085a3003a01240168147088e054c031800f008a00bc8b6806b0ef60182017c0030b460f1c041400f8006003c3ba801d0342168c016814501ae051c0638063088e054c6f4806900ca1a940249509074e3c6428a94110f2a14bc113400f8006013c0d085a3009200740168147018e003c031806922ba) (ReplayFast.packedGroup 6 0x6c294800b025a33d40f2825d01b5006e00d806b02e213f400f804d01be04b4216800b254200bc0c1957280a31bb4a5d404d885610b4005801703d601dc972929f037e05640f6952d052d007e00d800b0bce0814101815100ee4b940df849307f61134855401b801612c41018077253e4b941028151010e179c0df8017003e23942e740198dbe3d6a00bc12d002e057403c8073014210ac10183f7040a2a1496f80b502f628c402a4017a1a2002e02681a90156002c047800501c616b42828511002e00643cf811a801702ac005807902b9002e02680ab00ae10b400593a100a212c425584a50396067400d80a300da0fc46ac836a80a3013403e8057085a10ac034800b27422e6c0e981a900ce0e4406b805126ae2c6c0c7819106b63882034c72d25624f64ab981f08017013402b842d001601a4859808500db074c055806b033a03442888e6080cf2e6c033814901c901a602680850145019e13f8391049a075202bc04d015a013439d870b015601f410181af019206a40e9817b02ee0156aea812f00cd0136026805b006e013406180910646025a026c1a9015601a4216842b00ae013402a806d003a12c40c080f10cca1dcc58d81ef013d01b602a823100f201a42168057009a10ac0d480ab00da16b40f786be80db1dcc58d90e723020a4475e405580fe01a42168405035202ac05f80ff00da01d402a806b02ca01ec3b980cd26a2043a02ac1a900d210b402b835b00da01d402a8e910ee64de427e812280ab06a4034842d00ae0d6c036807500fe395c07f811509fa02943b9810f00aa3c5a052c0bf011e16b407881b9095a129c05240758f5a01fc0368e5700d210ac2168057035202ec25684a700ea02ac05f810b02ea176c0f5930318d902ee078807480db01a421681a9096203c40368075843218ca036c1a900d210b425880f10ee602ac03580ff00ae3af408a81091e7201547c1405780ae01d403681f100d206a40558529085610b40fb93a5170602ec08990b5072102ee03a806d03e201a40d480ab085601fc21681f7274a14b403c84b1095612940e5816f2972117c07e877100ce489a02bc07500da07c403481a9015614a4215842d03ee4e945c18057096212ac25281cb02de52e422f80bb01fb0b5c16981fd0e3239aa05dd0b5013d015e055852d00f201b4034842b00ea07c40d4842d03ee4e9402b810e80eb01a4055842b085a07dc2968079035218cc10c8b1a80db02ac03640698156080c034806d8a52187409640698156080c102815100d2023c0f240698096021453e401b80d614140e4400581ee02ec047810d00da1d4405d817d0312037c01780ef003617c43e38069011606ac6ad80cd00ee01d4102852902560ecc1d786170e764fbc22a849d0a8200141b4810305ee08dc3ed845104d63c5206fc25100b60802034c0bb02fa006c2f887c703da16bc3398135005e03bc0368189037e04ac24d837b0852083c30b8b9f00d20f0434c826080d3150455d87708037023c05d802f00d203bc036817d0312133c28984fd0a2208140ff842901be03f400d820702b204ac33b86150a7247649018ee10239037e018803b025604dc483895d0f1a1e5c7f8877506760ccc06f41378aee259c106854e81fb10a40df406d82fa062405d808f017e060409b80fd0b5a07e40cf856700da1f1c27284fd004a006410481f5056d061e0c384de832b326464e8a15192d063604780bb01cd062603981da820f00740834179832a329206ec21701b902be11980af046602c4622417788f207820b5c079003a01120b3c6890d062d1a079c2f5058a090202bc0f300ad055e0688043003a026c06940318062162c07d414f8b1e16540104031806205340d0403180621664018858f16860854115822c806300c411680210b2a333c2c5808500d611d40a740318042127c018414f816602540468ccb08b6053a0a6c08d0b1605741134135811e05dc4fb40b98c5e18d40d080b9168d028e92680a184ee030a028c051029a03e2028c0a108f206dc24a805106be0ab484a80a31e064ec2051c2ad06be12547878f031641028605081b701e633fc6b640a188f203e400e807913c638cc09a80a301420bdc0ab803f0e75055e28c815682c30dbc51683688277059c5a34127811a003a08ec08f000a048c300846c82230234100410d80f2039a082d21724321e1c8c24071842e01c2070c08f01cd037e06f8add04362c1206fc35d01c1033e19f856a815b1ca4096409d845e300a04bc09301f2024605f80ab027e016c048809303ca066c0f0866713f2113c23c8aca80fb02ac28f815c807700ec03e407f809e02ac0f24041825e077201bc085097500d609591c3061100c62ca859902c1000e0018035006e01048de807f215a016c8ca80ab017e01a4030806b0072025c30e8201046a472c3b98031013a0a14892409d8156016c1008a7b0f8235f204bc0ab238e016c04b919480ff02ac8e3805b232a01fc30e80978fe2473203fc0ab00b646541008b39046a472a020c0ab0006064c05f80410a1a091c30f40418a1a02ac05f8003032600d402d861f0c42464c8538e5f050a448a01bc0ab017e022c001806900c200d40c9803900b6024c00a850d0c3e188471b81e9048e0f0c0ae83090c6e3f742e391d6802b00dc0558523012202fc03480610cd206340d681d10072))) (q (ReplayFast.packedGroup 6 0x98c59680b301dd007600e8001003e127c046800b004203bc1108117155e1a244c285e10436009456f800506120484013875113a62b842438022804f4954317820b1e6604047984025800200bc10d800b0042127c04680ef04422abc4c588e9130e25844c29321022e1ecc2318add093a0d640b4402388220d6452a401f8002127c054808d00160084077822108d200ea00ec4a9001700bc09f8001011a002c24f80ce8017002c0008ae3000e085c566401b811a390200cc0bd03f1004604785ea8007000c996400f8a62283a000c001001e01e400e801b028e004404280188037006c00cc079005e03640c580fb003211d4154401b800201e400e802f01f602140ae812d0226071406c8771002212ec190807121ca04c200cc0ff09be00042df899e802301e403580790a4247e400880190a42000403c801b0252049c0148079003a03fc7c28fef03b246cc011801f0a7601140f3803f25a2289a011c71b0e4a4b448a0401b803a004404a8521000201e40a1959b1e76082c7f740118a42004400d8127004a05ac00e91850f12070c0e692191fde46cc14c8a270e22135a00dc011003202542908127003600940118f850afa03b490f402580f247e2011c3071f0a01e400e857d02f20f9401380448037148404a81270a160c1c84189cf025a00ca00cc50b0a42477a00ac00902a5004600a904700e6415c00a90470a3e395400a90470a36413c0f18015208e144481b851b209e14140d0800900221ca4935906127d2171447987f31266006439d90350c7a1c2c2fb90110fd60a1c1f49018802340fc00a904700f2418c31280110ea1005600d90370b160054035401f80be030200dc01f1caa415c0118509207e009482f801b099e162c016857d1e8e00c4813878b1e06416a018c323010500b6012905f00b2006c29d9057099e162c041815b005a40441f188ed11e24c4c48d933f0b3a14f439281251e8e406418d9026805b091c82b402580b2006c29d90570af61c740168865024a046447d90271dd64a4ca5b83e32021008e08f801a803f006c0f99056803700c400e90270f16416c82b87891e06417a00ac51520ad00463058601209d003610a8b26801701cc00d400383d2000a000c08d012601e400e8139000214ac2968d090016026c0c98009001a039c0278f591ef6004400a81b30bce1d8c04f4015811a002403c80e7009e004421781068023023400e8139012601e40a280010a5614b4684800b0136034c7bd8f5919de12d2006c08d01dd002e03c818c8003023403c80e1011a002c02480790126007409c800103be055a000c001011a01e4049800b0092007409c8043028a031c57c8ac08003002c03c8107001206c40008622801701e40838009001606bc000842e8017023400580ef002d002e0498079003a051409c800b001a0bb46778052801b0234083800b0852007409c809300f2051400880e7009e05ec2c38c2525e60664560400b812601e400e814500de041c04d8009085e069c012804700a5000e0018007805e052a001c0930012089c00380090126023402d8201001a141c001805d061a1d42001c0930012023402d8201000e00342898003001600e400a841308421f9c0449581032a114200ac009061246948ca85c5235e39bc8d580ef0255002e046805b040200240498007001a141c289800300ca018c2bb80b701161d4440e8015003e002c4df94bd000a00d43d28c2f011204ac011877127a60abc01b93a705de05b4330841d084202c45884037801225f4330825f06760dbc21082e9032e061a01ac0090cc2104c20e84210fca31fa00fc03b0cee17ac95f830926d618bc8ea85812409005640e800900ca018c3cf8b39037619dc95f80150e6e25f41b4849d02c100563cf80090ea2281c044812b20a247643019202801b016c04591f726ce2ce41958db123821cdc00a8cea800f024c004808d0006147c28c850d032658443a8814d01961ca493593f9027a022401a40038012000c0498751000e007c2c5808d00e600ec017815b001a03bc06a81830faa1dd433c8309006e00f41ad8503001215dc3a981630ade4ffa01ec5ab0aee14c43528ae309be045c3fe8475057a24dc46d8211251a24144bf8611026e1714a1d40378aee0d6401b8857044100de111846712d2027200fc08d00d5001e049808d001200dc02780610cce0da400380030ea201ac100803d0082022c283851f01f2007c0828d7d05461dc44be817316e628f40f380a6808300240038201007a01ac01b808f00061d4497b8507003e1cbc3678ff9104e1d143f5829b2b2e259201bc02f01a9007e004836901d6068c25082be800702ac001818109da382a00dc04f01e90026046800902b9005e00c93990e0e00143e4400b82aa056408840098016002402d80c3018a079407b81e12786147c027847901261dc448e804104bd002e004805b006d002600580170036007c025802f028203dc061812d03ca0574089936919ea023c02780790c36036c0de80091be601341ad8dc8809b034405c80f2809710ac00d8036803f021400580170a52006c25d842b092e03940bf844f05b5006e0428017003614ac0398529003e001421694ed1eb228e4ad7401f839e005c00d852b00e614a400e801f085607ec85582050406034430d844f0096069c32e80a701f20c6cabb401f802e) (q (ReplayFast.packedGroup 4 0xa005c22f0005001611480038002001400180c5001608545a14005805e000400580210a62053c001808525de1dd4096872f018a125c00481a1001e004400984772bea0784006800527e234bc0bf836b0562005c3a98aef02662c3a00bc001034203a40408d2d15f603340da8da30261001601780010016000c0628009002611dc0f08497010a57d497781a1249a0c5c0ee877101a203a40028081002e02bc76e4017800204ea009c00100060314042800907190046000800b0042000c062800f02ce14c40968085001206843f3834109861a9458d80990ee606146af863101b9003e01780850305001600080c500160852001c0030002002c00e821f0341000e0178001003a2cac00284c30d4a002c010801f09be1a243a987fd0a6208b404684752bee27b421c897f099e2cb446d808f0b5200440f6817d02ea000c02888e5218a03a433b853900264a7c00b81d6800b00040058021003a007c26f86890ffa2cac298822d2bee27b44bf890f00320014588902b163a35c43ba8ae300561aa400d84ed001d006600084cf00160084298801d02be006459685c311b61aa457140058002007400f84df00160084afb898712122614990897f16561d4c3fe822d00462b3400289d315c62cb458e86a9042613145c54023800214d200fc001003a) (ReplayFast.packedGroup 1 0x280090006002c0038b57011a03bc0004007800a0024001800b000e2d5a004c005001206840e98014800300040b140038432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41625 : (runProg 6 (evenMask 217) (s41625,get4 s41625 0) p41625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h56 h60 h64 h78 h79 h80 h84 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41625 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3179 u64 64),Z7311,(R u1 Z4 1)⟩,⟨(R Z614 u80 80),(R Z4206 u79 79),Z7813,(R Z614 u80 80)⟩,⟨Z1411,(R Z5263 u79 79),Z1411,Z1411⟩,⟨Z2197,Z6610,Z2197,Z2197⟩⟩,⟨⟨(R u20 Z153 20),Z3460,Z7503,(R u20 Z153 20)⟩,⟨Z988,(R Z4523 u103 103),Z988,Z988⟩,⟨(R u93 Z1535 93),Z5593,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6818,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z354,Z3649,Z7569,Z354⟩,⟨Z1155,Z4808,Z1155,Z1155⟩,⟨(R u100 Z1848 100),Z6014,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2530 49),Z6956,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3874,(R Z7675 u52 52),(R Z506 u78 78)⟩,⟨(R u93 Z1292 93),Z4984,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1996,Z6350,Z1996,Z1996⟩,⟨(R u127 Z2831 127),(R Z7159 u52 52),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3244 127),(R Z7337 u52 52),(R u65 Z31 65)⟩,⟨(R u16 Z784 16),(R Z4231 u79 79),Z7844,(R u16 Z784 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5305 u79 79),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2237,Z6719,Z2237,Z2237⟩⟩,⟨⟨(R u65 Z232 65),Z3512,Z7519,(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z4603,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u16 Z1623 16),Z5675,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2384 45),Z6835,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u16 Z370 16),Z3708,(R Z7587 u64 64),(R u16 Z370 16)⟩,⟨Z1183,(R Z4841 u103 103),Z1183,Z1183⟩,⟨(R u100 Z1864 100),(R Z6078 u52 52),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2589 49),Z6998,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z534,Z3996,Z7710,Z534⟩,⟨Z1336,(R Z5029 u103 103),Z1336,Z1336⟩,⟨(R u100 Z2069 100),Z6394,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u113 Z2927 113),Z7204,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z7370,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1476 29),Z5475,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u100 Z2270 100),Z6756,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨Z283,Z3566,Z7535,Z283⟩,⟨Z1107,Z4703,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2475,Z6874,Z2475,Z2475⟩⟩,⟨⟨Z402,Z3756,(R (R Z7622 u52 52) u64 64),Z402⟩,⟨Z1204,(R Z4878 u103 103),Z1204,Z1204⟩,⟨Z1935,Z6158,Z1935,Z1935⟩,⟨(R u113 Z2713 113),(R Z7030 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z4043,(R Z7742 u52 52),Z565⟩,⟨Z1356,(R Z5215 u79 79),Z1356,Z1356⟩,⟨Z2144,(R Z6447 u64 64),Z2144,Z2144⟩,⟨Z2989,Z7233,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,(R Z7396 u64 64),(R u1 Z102 1)⟩,⟨(R Z932 u84 84),Z4426,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1500,Z5540,Z1500,Z1500⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6799,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z315,Z3614,(R Z7551 u64 64),Z315⟩,⟨Z1133,(R Z4772 u79 79),Z1133,Z1133⟩,⟨(R u100 Z1751 100),Z5845,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2509 113),Z6918,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3829,(R Z7654 u52 52),(R u14 Z465 14)⟩,⟨Z1230,(R Z4932 u79 79),Z1230,Z1230⟩,⟨Z1964,(R Z6230 u64 64),Z1964,Z1964⟩,⟨Z2770,(R Z7094 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z582 16),Z4096,Z7789,(R u16 Z582 16)⟩,⟨Z1391,(R (R Z5239 u79 79) u103 103),Z1391,Z1391⟩,⟨Z2176,(R Z6510 u52 52),Z2176,Z2176⟩,⟨(R u127 Z3038 127),(R Z7266 u52 52),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,Z7315,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4211 u79 79),(R Z7821 u52 52),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1415 20),(R Z5279 u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2204,(R Z6631 u52 52),Z2204,Z2204⟩⟩,⟨⟨(R u100 Z174 100),Z3465,Z7507,(R u100 Z174 100)⟩,⟨(R u20 Z994 20),Z4534,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1555 29),Z5620,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z6822,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u16 Z358 16),Z3675,Z7573,(R u16 Z358 16)⟩,⟨Z1170,Z4819,Z1170,Z1170⟩,⟨(R u100 Z1852 100),Z6030,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2551 113),Z6964,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3878,Z7680,(R Z510 u78 78)⟩,⟨Z1309,Z4997,Z1309,Z1309⟩,⟨Z2003,Z6359,Z2003,Z2003⟩,⟨(R u56 Z2850 56),(R Z7166 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R Z3258 u125 125) 127),Z7344,(R u1 Z36 1)⟩,⟨(R u16 (R u14 Z788 14) 16),(R Z4235 u79 79),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1442,Z5426,Z1442,Z1442⟩,⟨Z2241,Z6726,Z2241,Z2241⟩⟩,⟨⟨Z247,Z3530,Z7523,Z247⟩,⟨(R u29 Z1057 29),(R Z4625 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1641,Z5688,Z1641,Z1641⟩,⟨(R u45 Z2397 45),Z6845,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z380,Z3718,(R Z7599 u52 52),Z380⟩,⟨Z1191,Z4850,Z1191,Z1191⟩,⟨(R u100 Z1868 100),Z6102,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2603 113),(R Z7010 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z542,Z4008,Z7716,Z542⟩,⟨Z1343,Z5036,Z1343,Z1343⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z7208,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R Z7377 u52 52),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4351,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5486 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u100 Z2277 100),Z6761,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨Z292,Z3572,Z7539,Z292⟩,⟨Z1116,Z4737,Z1116,Z1116⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5745,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2485 u80 80),Z6887,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z406,Z3761,(R Z7629 u64 64),Z406⟩,⟨(R u56 (R u20 Z1208 20) 56),Z4889,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1943,Z6182,Z1943,Z1943⟩,⟨(R Z2731 u125 125),Z7082,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z569,(R Z4056 u79 79),Z7749,Z569⟩,⟨Z1360,(R Z5222 u79 79),Z1360,Z1360⟩,⟨Z2152,Z6462,Z2152,Z2152⟩,⟨(R Z2993 u124 124),(R Z7242 u52 52),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,Z7491,(R u65 Z116 65)⟩,⟨(R u20 Z941 20),Z4450,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1504 29),Z5557,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6803,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z322,Z3619,(R Z7555 u52 52),Z322⟩,⟨Z1137,(R Z4777 u79 79),Z1137,Z1137⟩,⟨Z1756,Z5962,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z6926 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z475,Z3854,(R Z7659 u64 64),Z475⟩,⟨(R (R Z1249 u84 84) u120 120),Z4957,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1969,Z6246,Z1969,Z1969⟩,⟨Z2780,(R Z7106 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z593,Z4104,Z7799,Z593⟩,⟨Z1395,(R Z5245 u79 79),Z1395,Z1395⟩,⟨Z2182,Z6534,Z2182,Z2182⟩,⟨Z3045,Z7273,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3202,(R Z7319 u64 64),(R u65 Z23 65)⟩,⟨(R u16 Z729 16),(R Z4220 u79 79),(R Z7833 u52 52),(R u16 Z729 16)⟩,⟨(R u60 Z1420 60),(R (R Z5286 u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,(R Z6662 u52 52),Z2212,Z2212⟩⟩,⟨⟨(R u100 Z182 100),Z3495,(R Z7511 u64 64),(R u100 Z182 100)⟩,⟨(R u20 Z1001 20),Z4547,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u29 Z1567 29),Z5633,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z6826,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3682,(R Z7577 u64 64),(R u16 Z362 16)⟩,⟨Z1174,Z4827,Z1174,Z1174⟩,⟨(R u100 Z1856 100),Z6050,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2555 113),Z6975,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z518,Z3976,(R Z7687 u64 64),Z518⟩,⟨Z1322,Z5005,Z1322,Z1322⟩,⟨Z2034,Z6374,Z2034,Z2034⟩,⟨(R u56 (R Z2863 u52 52) 56),Z7177,(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R Z3263 u125 125) 127),Z7349,(R u1 Z40 1)⟩,⟨(R u16 (R u14 Z792 14) 16),(R Z4248 u79 79),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5438,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2246,(R Z6742 u52 52),Z2246,Z2246⟩⟩,⟨⟨(R u14 Z262 14),Z3536,Z7527,(R u14 Z262 14)⟩,⟨(R u93 Z1077 93),Z4655,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1650,Z5718,Z1650,Z1650⟩,⟨Z2435,Z6861,Z2435,Z2435⟩⟩,⟨⟨Z386,Z3726,(R Z7611 u64 64),Z386⟩,⟨Z1196,Z4854,Z1196,Z1196⟩,⟨(R u45 Z1873 45),Z6122,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),Z7017,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z554,(R Z4020 u103 103),(R Z7721 u52 52),Z554⟩,⟨Z1347,Z5045,Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6418,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),Z7212,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨Z88,Z3335,(R Z7383 u52 52),Z88⟩,⟨(R u20 Z898 20),Z4378,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1487 93),Z5501,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u100 Z2286 100),Z6774,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R Z297 u78 78),Z3578,Z7543,(R Z297 u78 78)⟩,⟨Z1121,(R Z4743 u103 103),Z1121,Z1121⟩,⟨Z1730,Z5797,Z1730,Z1730⟩,⟨(R u49 Z2492 49),Z6896,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,Z7638,(R u65 Z434 65)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z4923 u79 79),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1948,Z6198,Z1948,Z1948⟩,⟨(R u56 Z2747 56),Z7086,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z573,Z4071,Z7769,Z573⟩,⟨Z1382,(R (R Z5227 u79 79) u103 103),Z1382,Z1382⟩,⟨Z2161,Z6478,Z2161,Z2161⟩,⟨Z2997,Z7250,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,(R Z7495 u52 52),(R u65 Z126 65)⟩,⟨(R u20 Z945 20),Z4464,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5564 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2322 109),Z6808,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z332,Z3635,Z7559,Z332⟩,⟨Z1142,Z4799,Z1142,Z1142⟩,⟨(R Z1787 u36 36),Z5982,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2517 113),Z6948,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z483,Z3860,Z7665,Z483⟩,⟨Z1254,Z4961,Z1254,Z1254⟩,⟨Z1973,Z6262,Z1973,Z1973⟩,⟨(R Z2784 u120 120),(R Z7122 u52 52),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z600,(R Z4194 u79 79),(R Z7803 u52 52),Z600⟩,⟨Z1402,(R Z5251 u79 79),Z1402,Z1402⟩,⟨Z2186,Z6554,Z2186,Z2186⟩,⟨(R u60 Z3062 60),Z7284,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u125 125),(R Z7331 u64 64),(R u65 Z27 65)⟩,⟨(R u16 (R u14 Z779 14) 16),(R Z4226 u79 79),(R (R Z7839 u52 52) u64 64),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u60 Z1426 60),(R Z5293 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2224,Z6678,Z2224,Z2224⟩⟩,⟨⟨(R u1 Z195 1),Z3506,Z7515,(R u1 Z195 1)⟩,⟨(R (R u20 Z1013 20) u52 52),(R Z4591 u103 103),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R u93 Z1590 93),(R Z5655 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z6831,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z366,Z3689,Z7583,Z366⟩,⟨Z1179,Z4833,Z1179,Z1179⟩,⟨(R u100 Z1860 100),Z6066,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2574,Z6984,Z2574,Z2574⟩⟩,⟨⟨Z525,(R Z3984 u79 79),(R Z7699 u52 52),Z525⟩,⟨Z1330,Z5022,Z1330,Z1330⟩,⟨(R u56 Z2046 56),Z6383,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2893,Z7183,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3306,Z7362,(R u1 Z45 1)⟩,⟨(R u16 Z802 16),Z4326,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1469 29),Z5459,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2258 60),(R Z6747 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u14 Z267 14),Z3542,Z7531,(R u14 Z267 14)⟩,⟨Z1091,Z4675,Z1091,Z1091⟩,⟨(R Z1656 u80 80),(R Z5725 u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2467,Z6866,Z2467,Z2467⟩⟩,⟨⟨Z395,Z3737,(R Z7617 u64 64),Z395⟩,⟨Z1200,Z4870,Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z6138,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),(R Z7024 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z561 u79 79),Z4030,(R Z7726 u64 64),(R Z561 u79 79)⟩,⟨Z1352,(R Z5210 u79 79),Z1352,Z1352⟩,⟨Z2133,Z6434,Z2133,Z2133⟩,⟨Z2963,Z7223,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,Z7390,(R u1 Z92 1)⟩,⟨Z927,Z4396,Z927,Z927⟩,⟨(R u93 Z1493 93),Z5527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z6794,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z308,Z3593,Z7547,Z308⟩,⟨Z1127,Z4749,Z1127,Z1127⟩,⟨(R Z1736 u36 36),(R Z5818 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2505 49),Z6910,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,Z7648,(R u65 Z447 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z4928 u79 79),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1956,Z6214,Z1956,Z1956⟩,⟨Z2752,Z7090,Z2752,Z2752⟩⟩,⟨⟨(R u16 Z577 16),Z4080,(R Z7782 u52 52),(R u16 Z577 16)⟩,⟨Z1386,(R Z5233 u79 79),Z1386,Z1386⟩,⟨Z2170,Z6494,Z2170,Z2170⟩,⟨(R u60 Z3007 60),Z7257,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,Z7499,(R u65 Z130 65)⟩,⟨(R Z983 u84 84),Z4518,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1528 93),Z5572,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6813,Z2329,Z2329⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3642,Z7564,(R (R Z350 u79 79) u103 103)⟩,⟨Z1146,Z4804,Z1146,Z1146⟩,⟨(R u100 Z1800 100),Z5998,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2522,Z6952,Z2522,Z2522⟩⟩,⟨⟨Z499,Z3864,Z7670,Z499⟩,⟨(R u29 Z1267 29),Z4972,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1980,Z6274,Z1980,Z1980⟩,⟨(R u56 Z2794 56),(R Z7146 u52 52),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z607,(R Z4199 u79 79),(R (R Z7807 u52 52) u64 64),Z607⟩,⟨Z1407,(R Z5259 u79 79),Z1407,Z1407⟩,⟨Z2191,Z6582,Z2191,Z2191⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7307,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3180 u64 64),Z7312,(R u1 Z5 1)⟩,⟨(R Z616 u80 80),(R Z4207 u79 79),(R Z7818 u52 52),(R Z616 u80 80)⟩,⟨Z1412,(R Z5266 u79 79),Z1412,Z1412⟩,⟨Z2198,Z6611,Z2198,Z2198⟩⟩,⟨⟨(R u20 Z155 20),Z3462,Z7504,(R u20 Z155 20)⟩,⟨(R u20 Z990 20),(R Z4524 u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1552 u78 78),Z5601,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2334 45),Z6819,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3651,Z7570,(R u16 Z355 16)⟩,⟨Z1158,Z4811,Z1158,Z1158⟩,⟨(R u100 Z1849 100),Z6018,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2532 49),Z6957,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3875,(R Z7676 u52 52),(R Z507 u78 78)⟩,⟨(R u93 Z1293 93),Z4985,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1998,Z6351,Z1998,Z1998⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7160 u52 52),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3245 127),Z7338,(R u65 Z32 65)⟩,⟨(R u16 Z785 16),(R Z4232 u79 79),(R Z7845 u64 64),(R u16 Z785 16)⟩,⟨(R u60 Z1432 60),Z5420,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2238,Z6720,Z2238,Z2238⟩⟩,⟨⟨(R u65 Z233 65),Z3521,Z7520,(R u65 Z233 65)⟩,⟨(R u29 Z1050 29),Z4604,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1628 u64 64),Z5678,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2386 45),Z6836,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 Z371 16),Z3710,Z7588,(R u16 Z371 16)⟩,⟨Z1184,Z4843,Z1184,Z1184⟩,⟨(R u100 Z1865 100),Z6082,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2590 49),Z7001,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z536,Z3998,(R Z7711 u64 64),Z536⟩,⟨Z1337,(R Z5030 u103 103),Z1337,Z1337⟩,⟨Z2071,(R Z6398 u64 64),Z2071,Z2071⟩,⟨(R u113 Z2928 113),Z7205,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z7373,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4348,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2272,Z6757,Z2272,Z2272⟩⟩,⟨⟨Z285,Z3568,Z7536,Z285⟩,⟨Z1108,Z4704,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5736,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,Z6876,Z2478,Z2478⟩⟩,⟨⟨(R Z403 u80 80),Z3758,Z7624,(R Z403 u80 80)⟩,⟨(R u56 Z1205 56),(R Z4881 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1936,(R Z6166 u64 64),Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z7039,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4044,Z7743,(R u16 Z566 16)⟩,⟨Z1357,(R Z5216 u79 79),Z1357,Z1357⟩,⟨Z2145,Z6450,Z2145,Z2145⟩,⟨Z2990,Z7234,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,(R Z7397 u64 64),(R u1 Z103 1)⟩,⟨(R Z933 u84 84),Z4442,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1501 29),(R Z5551 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R Z6800 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z317,Z3615,(R Z7552 u52 52),Z317⟩,⟨Z1134,(R Z4773 u79 79),Z1134,Z1134⟩,⟨(R u100 Z1752 100),Z5855,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2510 113),Z6922,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3830,Z7655,(R u14 Z466 14)⟩,⟨Z1235,(R Z4935 u79 79),Z1235,Z1235⟩,⟨Z1966,Z6238,Z1966,Z1966⟩,⟨Z2777,Z7095,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z583 16),Z4099,(R Z7790 u64 64),(R u16 Z583 16)⟩,⟨Z1392,(R Z5240 u79 79),Z1392,Z1392⟩,⟨Z2177,Z6514,Z2177,Z2177⟩,⟨(R u127 Z3042 127),Z7267,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3195,Z7316,(R u65 Z20 65)⟩,⟨(R u16 (R u14 Z682 14) 16),(R Z4212 u79 79),(R (R Z7822 u52 52) u64 64),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1416,(R Z5280 u79 79),Z1416,Z1416⟩,⟨Z2209,Z6634,Z2209,Z2209⟩⟩,⟨⟨(R u100 Z176 100),Z3467,Z7508,(R u100 Z176 100)⟩,⟨(R u20 Z995 20),Z4535,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1556 29),Z5623,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6823 u52 52),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z359,Z3677,Z7574,Z359⟩,⟨Z1171,Z4820,Z1171,Z1171⟩,⟨(R u100 Z1853 100),Z6034,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2552 113),(R Z6965 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3879,(R Z7681 u64 64),(R Z511 u78 78)⟩,⟨Z1311,Z5000,Z1311,Z1311⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,⟨(R u56 Z2856 56),(R Z7169 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R Z3259 u125 125) 127),Z7345,(R u1 Z37 1)⟩,⟨(R u16 (R u14 Z789 14) 16),(R Z4236 u79 79),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1445,Z5429,Z1445,Z1445⟩,⟨Z2242,Z6734,Z2242,Z2242⟩⟩,⟨⟨(R u14 Z255 14),Z3531,Z7524,(R u14 Z255 14)⟩,⟨Z1065,(R Z4630 u103 103),Z1065,Z1065⟩,⟨Z1643,Z5693,Z1643,Z1643⟩,⟨(R u109 Z2409 109),Z6856,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z382,Z3719,Z7601,Z382⟩,⟨Z1192,(R Z4851 u103 103),Z1192,Z1192⟩,⟨(R u100 Z1869 100),Z6106,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2604 113),Z7011,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z546,Z4015,(R Z7718 u52 52),Z546⟩,⟨Z1344,Z5037,Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z6407,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2942 u125 125),(R Z7209 u52 52),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,Z7378,(R u65 Z70 65)⟩,⟨Z883,Z4352,Z883,Z883⟩,⟨(R u93 Z1484 93),Z5488,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u100 Z2279 100),Z6768,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R Z294 u78 78),Z3574,(R Z7540 u52 52),(R Z294 u78 78)⟩,⟨Z1117,Z4738,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5789 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2486 u80 80),Z6889,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R Z7631 u64 64),(R u1 Z408 1)⟩,⟨(R u56 Z1210 56),Z4892,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1945,Z6186,Z1945,Z1945⟩,⟨Z2734,Z7083,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z570 16),Z4062,(R Z7756 u52 52),(R u16 Z570 16)⟩,⟨Z1368,(R Z5223 u79 79),Z1368,Z1368⟩,⟨Z2156,Z6466,Z2156,Z2156⟩,⟨(R Z2994 u124 124),Z7243,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3384,Z7492,(R u65 Z117 65)⟩,⟨(R u20 Z942 20),Z4451,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u29 Z1505 29),(R Z5559 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z6805 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z323,Z3620,(R (R Z7556 u52 52) u64 64),Z323⟩,⟨Z1139,(R Z4778 u79 79),Z1139,Z1139⟩,⟨Z1763,Z5966,Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R Z6931 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3856,(R Z7661 u52 52),(R u14 Z476 14)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4958 u103 103),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1970,Z6250,Z1970,Z1970⟩,⟨(R Z2781 u120 120),(R Z7112 u52 52),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z594,Z4114,Z7800,Z594⟩,⟨Z1396,(R Z5247 u79 79),Z1396,Z1396⟩,⟨Z2183,Z6538,Z2183,Z2183⟩,⟨(R Z3049 u124 124),Z7275,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3205 u125 125),Z7321,(R u65 Z24 65)⟩,⟨(R u16 Z731 16),(R (R Z4222 u79 79) u103 103),(R Z7834 u52 52),(R u16 Z731 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5287 u79 79) u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2215,(R Z6666 u52 52),Z2215,Z2215⟩⟩,⟨⟨(R u100 Z185 100),Z3498,Z7512,(R u100 Z185 100)⟩,⟨(R u20 Z1003 20),Z4548,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1580 93),Z5638,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6827,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z363,Z3684,Z7578,Z363⟩,⟨Z1175,Z4829,Z1175,Z1175⟩,⟨(R u100 Z1857 100),Z6054,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2556 113),(R Z6976 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z519,(R Z3981 u79 79),Z7688,Z519⟩,⟨Z1323,Z5006,Z1323,Z1323⟩,⟨(R u56 Z2038 56),Z6375,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7178,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3293 127),Z7351,(R u1 Z41 1)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4314,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5441,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2248 60),Z6743,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z263,Z3538,Z7528,Z263⟩,⟨(R u93 Z1082 93),Z4656,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1653 u80 80),Z5719,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2444 16),(R Z6862 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z389,Z3729,(R Z7612 u52 52),Z389⟩,⟨Z1197,Z4857,Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z6126,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z7019,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z558,Z4024,(R (R Z7722 u52 52) u64 64),Z558⟩,⟨Z1348,Z5049,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6422,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),Z7217,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,(R Z7384 u52 52),(R u1 Z89 1)⟩,⟨Z901,Z4388,Z901,Z901⟩,⟨(R u93 Z1489 93),Z5516,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u124 124),Z6775,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3579,Z7544,(R Z298 u78 78)⟩,⟨Z1122,Z4744,Z1122,Z1122⟩,⟨(R Z1733 u36 36),Z5802,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2494 49),Z6901,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,Z7640,(R u65 Z440 65)⟩,⟨(R u56 Z1216 56),(R Z4924 u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1949,Z6202,Z1949,Z1949⟩,⟨(R u56 Z2748 56),Z7087,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z574,Z4075,Z7774,Z574⟩,⟨Z1383,(R Z5228 u79 79),Z1383,Z1383⟩,⟨Z2162,Z6482,Z2162,Z2162⟩,⟨(R Z2998 u124 124),(R Z7251 u52 52),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,Z7496,(R u65 Z127 65)⟩,⟨Z962,Z4470,Z962,Z962⟩,⟨(R u29 Z1509 29),Z5566,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z6810,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z347 u79 79),Z3637,(R Z7560 u64 64),(R Z347 u79 79)⟩,⟨Z1143,Z4800,Z1143,Z1143⟩,⟨(R Z1788 u36 36),Z5986,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2518 113),Z6949,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z488,Z3861,(R Z7666 u64 64),Z488⟩,⟨(R u29 Z1255 29),Z4964,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z6266,Z1974,Z1974⟩,⟨(R Z2786 u120 120),Z7124,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z601,(R Z4195 u79 79),(R Z7804 u52 52),Z601⟩,⟨Z1403,(R Z5252 u79 79),Z1403,Z1403⟩,⟨Z2187,Z6570,Z2187,Z2187⟩,⟨(R u60 Z3068 60),Z7285,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3209 u125 125),Z7332,(R u65 Z28 65)⟩,⟨(R u16 (R u14 Z780 14) 16),(R Z4227 u79 79),(R Z7840 u52 52),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u20 Z1427 20),(R Z5296 u79 79),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2225,Z6682,Z2225,Z2225⟩⟩,⟨⟨(R u65 Z221 65),Z3508,(R Z7516 u52 52),(R u65 Z221 65)⟩,⟨(R (R u20 Z1014 20) u52 52),(R Z4592 u103 103),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5658,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2381 u78 78),Z6832,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u16 Z367 16),Z3691,Z7584,(R u16 Z367 16)⟩,⟨Z1180,Z4836,Z1180,Z1180⟩,⟨(R u100 Z1861 100),Z6070,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2575,(R Z6986 u52 52),Z2575,Z2575⟩⟩,⟨⟨Z529,Z3990,Z7703,Z529⟩,⟨Z1331,Z5023,Z1331,Z1331⟩,⟨(R u56 Z2050 56),Z6386,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u49 Z2895 49),Z7185,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3316 u120 120) u124 124),(R Z7364 u52 52),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4334,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1470 29),Z5462,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2261 60),Z6748,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z270,Z3543,Z7532,Z270⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R Z1657 u80 80),(R Z5726 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2469,(R Z6869 u52 52),Z2469,Z2469⟩⟩,⟨⟨Z398,Z3738,(R Z7618 u52 52),Z398⟩,⟨Z1201,Z4871,Z1201,Z1201⟩,⟨Z1924,(R Z6146 u52 52),Z1924,Z1924⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7026 u52 52) u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z562,Z4031,(R Z7731 u64 64),Z562⟩,⟨Z1353,(R Z5211 u79 79),Z1353,Z1353⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,⟨Z2965,Z7230,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,(R Z7391 u64 64),(R u1 Z99 1)⟩,⟨Z928,Z4402,Z928,Z928⟩,⟨(R u93 Z1494 93),Z5533,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),Z6795,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z309,Z3594,Z7548,Z309⟩,⟨Z1128,(R Z4769 u79 79),Z1128,Z1128⟩,⟨Z1737,(R Z5823 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z6911 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R Z7651 u64 64),(R u65 Z452 65)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z4929 u79 79) u103 103),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z1957,Z6218,Z1957,Z1957⟩,⟨Z2754,Z7091,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z578 16),Z4088,(R Z7784 u52 52),(R u16 Z578 16)⟩,⟨Z1388,(R Z5235 u79 79),Z1388,Z1388⟩,⟨Z2171,Z6498,Z2171,Z2171⟩,⟨(R u60 Z3009 60),(R Z7259 u52 52),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z139,Z3454,(R Z7500 u64 64),Z139⟩,⟨(R Z984 u84 84),Z4519,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1530 93),Z5575,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),Z6814,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3644,(R Z7565 u64 64),(R (R Z351 u79 79) u103 103)⟩,⟨Z1147,(R Z4805 u103 103),Z1147,Z1147⟩,⟨(R Z1817 u103 103),Z6002,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),(R Z6953 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z500,Z3866,Z7671,Z500⟩,⟨(R u93 Z1281 93),Z4974,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1983,Z6278,Z1983,Z1983⟩,⟨(R u56 Z2797 56),Z7150,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z611,(R Z4200 u79 79),Z7809,Z611⟩,⟨Z1408,(R (R Z5260 u79 79) u103 103),Z1408,Z1408⟩,⟨Z2192,Z6586,Z2192,Z2192⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7308,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3181 u64 64),Z7313,(R u1 Z12 1)⟩,⟨(R Z617 u80 80),(R Z4209 u79 79),(R Z7819 u52 52),(R Z617 u80 80)⟩,⟨Z1413,(R (R Z5277 u79 79) u103 103),Z1413,Z1413⟩,⟨Z2199,Z6614,Z2199,Z2199⟩⟩,⟨⟨(R Z163 u36 36),Z3463,Z7505,(R Z163 u36 36)⟩,⟨(R u20 Z991 20),Z4527,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z6820,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z356,Z3671,Z7571,Z356⟩,⟨Z1167,Z4815,Z1167,Z1167⟩,⟨(R u100 Z1850 100),Z6022,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2549 113),Z6959,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3876,(R (R Z7677 u52 52) u64 64),(R Z508 u78 78)⟩,⟨Z1304,Z4986,Z1304,Z1304⟩,⟨Z1999,Z6354,Z1999,Z1999⟩,⟨(R u56 Z2843 56),(R (R Z7162 u52 52) u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3246 127),Z7341,(R u65 Z34 65)⟩,⟨(R u16 Z786 16),(R Z4233 u79 79),Z7846,(R u16 Z786 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5423 u103 103),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2239,Z6723,Z2239,Z2239⟩⟩,⟨⟨(R u65 Z239 65),Z3527,(R Z7521 u64 64),(R u65 Z239 65)⟩,⟨(R u29 Z1051 29),Z4614,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1637,(R Z5681 u103 103),Z1637,Z1637⟩,⟨(R u45 Z2393 45),(R Z6838 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z372,Z3715,(R Z7591 u52 52),Z372⟩,⟨Z1186,Z4844,Z1186,Z1186⟩,⟨(R u100 Z1866 100),Z6086,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2591 49),(R Z7003 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z537,Z4005,(R Z7712 u52 52),Z537⟩,⟨Z1341,(R Z5031 u103 103),Z1341,Z1341⟩,⟨(R u100 Z2074 100),(R Z6399 u64 64),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u113 Z2933 113),Z7206,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,Z7375,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4349,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1479 29),Z5479,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u100 Z2273 100),Z6759,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z286,Z3569,Z7537,Z286⟩,⟨Z1111,(R Z4734 u79 79),Z1111,Z1111⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2483 u80 80),(R Z6877 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z404 u80 80),Z3759,Z7625,(R Z404 u80 80)⟩,⟨(R u20 Z1206 20),Z4884,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1937,Z6170,Z1937,Z1937⟩,⟨(R u113 Z2720 113),Z7054,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,(R Z4054 u79 79),(R Z7747 u64 64),Z567⟩,⟨Z1358,(R Z5217 u79 79),Z1358,Z1358⟩,⟨Z2150,Z6454,Z2150,Z2150⟩,⟨Z2991,Z7240,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3373,Z7489,(R u1 Z104 1)⟩,⟨Z934,Z4444,Z934,Z934⟩,⟨(R u29 Z1502 29),Z5552,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6801,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z320,Z3616,(R Z7553 u52 52),Z320⟩,⟨Z1135,(R Z4775 u79 79),Z1135,Z1135⟩,⟨(R u100 Z1753 100),Z5954,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2511 113),Z6924,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3831,Z7656,(R u14 Z471 14)⟩,⟨Z1241,Z4952,Z1241,Z1241⟩,⟨Z1967,Z6239,Z1967,Z1967⟩,⟨Z2778,Z7096,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z584 16),Z4102,(R Z7797 u52 52),(R u16 Z584 16)⟩,⟨Z1393,(R Z5241 u79 79),Z1393,Z1393⟩,⟨Z2178,Z6518,Z2178,Z2178⟩,⟨(R u127 Z3043 127),Z7268,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3197,Z7317,(R u65 Z21 65)⟩,⟨(R u16 (R u14 Z686 14) 16),(R Z4218 u79 79),Z7824,(R u16 (R u14 Z686 14) 16)⟩,⟨(R u60 Z1417 60),(R Z5283 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2210,(R Z6654 u52 52),Z2210,Z2210⟩⟩,⟨⟨Z178,Z3471,Z7509,Z178⟩,⟨(R u20 Z997 20),Z4536,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u29 Z1564 29),(R Z5627 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6824,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z360,Z3679,Z7575,Z360⟩,⟨Z1172,Z4821,Z1172,Z1172⟩,⟨(R u100 Z1854 100),Z6038,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2553 113),Z6972,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z3881,Z7683,Z512⟩,⟨Z1316,Z5003,Z1316,Z1316⟩,⟨Z2032,Z6366,Z2032,Z2032⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7171 u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R Z3260 u125 125) 127),Z7346,(R u1 Z38 1)⟩,⟨(R u16 (R u14 Z790 14) 16),(R Z4246 u79 79),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1451,Z5434,Z1451,Z1451⟩,⟨Z2243,Z6735,Z2243,Z2243⟩⟩,⟨⟨(R u14 Z256 14),Z3533,(R Z7525 u52 52),(R u14 Z256 14)⟩,⟨(R u93 Z1070 93),(R Z4631 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1645,Z5700,Z1645,Z1645⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6858,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z383,Z3722,(R Z7606 u52 52),Z383⟩,⟨Z1193,Z4852,Z1193,Z1193⟩,⟨(R u100 Z1870 100),Z6114,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2605 113),(R Z7015 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z547,Z4016,(R Z7719 u52 52),Z547⟩,⟨Z1345,Z5040,Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z6410,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z7210,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3331,Z7381,(R u65 Z71 65)⟩,⟨(R u20 Z894 20),Z4362,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1485 93),Z5489,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2281,Z6771,Z2281,Z2281⟩⟩,⟨⟨(R Z295 u78 78),Z3575,Z7541,(R Z295 u78 78)⟩,⟨Z1118,Z4740,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5790 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2487 u80 80),Z6891,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u1 Z420 1),Z3763,Z7636,(R u1 Z420 1)⟩,⟨(R u20 Z1212 20),Z4896,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1946,Z6190,Z1946,Z1946⟩,⟨(R u56 Z2736 56),Z7084,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u16 Z571 16),Z4064,(R Z7757 u52 52),(R u16 Z571 16)⟩,⟨Z1380,(R Z5224 u79 79),Z1380,Z1380⟩,⟨Z2157,(R Z6470 u52 52),Z2157,Z2157⟩,⟨(R Z2995 u124 124),Z7244,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,Z7493,(R u65 Z118 65)⟩,⟨(R u20 Z943 20),Z4452,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5560 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2319 109),Z6806,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z325,Z3632,Z7557,Z325⟩,⟨Z1140,(R Z4779 u79 79),Z1140,Z1140⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6946,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3858,Z7663,(R u14 Z477 14)⟩,⟨(R (R Z1252 u84 84) u120 120),Z4959,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1971,Z6254,Z1971,Z1971⟩,⟨(R Z2782 u120 120),Z7115,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z595,Z4115,Z7801,Z595⟩,⟨Z1400,(R Z5249 u79 79),Z1400,Z1400⟩,⟨Z2184,(R Z6546 u52 52),Z2184,Z2184⟩,⟨(R u60 Z3055 60),(R Z7280 u52 52),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3206 u125 125),(R Z7326 u52 52),(R u65 Z25 65)⟩,⟨(R Z750 u13 13),(R (R Z4223 u79 79) u103 103),(R Z7835 u52 52),(R Z750 u13 13)⟩,⟨(R u60 Z1423 60),(R (R Z5290 u79 79) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2219,(R (R Z6670 u52 52) u64 64),Z2219,Z2219⟩⟩,⟨⟨(R Z188 u84 84),Z3500,Z7513,(R Z188 u84 84)⟩,⟨(R u20 Z1006 20),(R Z4589 u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u93 Z1581 93),Z5645,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),(R Z6828 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3686,Z7581,(R u16 Z364 16)⟩,⟨Z1177,Z4831,Z1177,Z1177⟩,⟨(R u100 Z1858 100),Z6058,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2557 113),Z6977,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,(R Z3982 u79 79),(R Z7691 u52 52),Z522⟩,⟨Z1328,Z5007,Z1328,Z1328⟩,⟨(R u56 Z2040 56),(R Z6378 u52 52),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),Z7180,(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3294 127),(R Z7352 u64 64),(R u1 Z42 1)⟩,⟨(R u16 Z795 16),Z4316,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5449,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),Z6745,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u14 Z264 14),Z3539,Z7529,(R u14 Z264 14)⟩,⟨(R u93 Z1083 93),Z4666,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1654,Z5720,Z1654,Z1654⟩,⟨(R u16 Z2453 16),Z6864,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z391,Z3733,Z7613,Z391⟩,⟨Z1198,(R Z4868 u103 103),Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z6130,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z7020,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4028,Z7724,(R Z559 u79 79)⟩,⟨Z1349,(R Z5208 u79 79),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R Z6426 u52 52),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2961 60),(R Z7221 u52 52),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3339,(R Z7386 u52 52),(R u1 Z90 1)⟩,⟨Z908,(R Z4390 u103 103),Z908,Z908⟩,⟨(R u93 Z1490 93),Z5519,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),(R Z6778 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3589,(R Z7545 u64 64),(R Z299 u78 78)⟩,⟨Z1124,Z4745,Z1124,Z1124⟩,⟨(R Z1734 u36 36),Z5809,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2498 49),Z6904,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,(R Z7642 u64 64),(R u65 Z441 65)⟩,⟨(R u56 Z1217 56),(R Z4925 u79 79),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1950,Z6206,Z1950,Z1950⟩,⟨(R u56 Z2749 56),Z7088,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z575,Z4078,(R Z7776 u52 52),Z575⟩,⟨Z1384,(R Z5229 u79 79),Z1384,Z1384⟩,⟨Z2165,Z6486,Z2165,Z2165⟩,⟨Z2999,Z7254,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3422,Z7497,(R u65 Z128 65)⟩,⟨Z979,Z4495,Z979,Z979⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5567,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2326 109),Z6811,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3639,Z7561,(R (R Z348 u79 79) u103 103)⟩,⟨Z1144,Z4801,Z1144,Z1144⟩,⟨(R Z1789 u36 36),Z5990,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2519 113),Z6950,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z3862,(R Z7667 u52 52),Z489⟩,⟨(R u29 Z1261 29),Z4968,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1975,(R Z6270 u52 52),Z1975,Z1975⟩,⟨Z2787,Z7125,Z2787,Z2787⟩⟩,⟨⟨Z605,(R Z4196 u79 79),(R Z7805 u52 52),Z605⟩,⟨Z1404,(R Z5253 u79 79),Z1404,Z1404⟩,⟨Z2188,(R Z6578 u52 52),Z2188,Z2188⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7286 u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3242 127),Z7334,(R u65 Z29 65)⟩,⟨(R u16 (R u14 Z781 14) 16),(R Z4228 u79 79),(R (R Z7841 u52 52) u64 64),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5298 u79 79),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2235,(R Z6686 u64 64),Z2235,Z2235⟩⟩,⟨⟨(R u65 Z226 65),Z3509,Z7517,(R u65 Z226 65)⟩,⟨(R (R u20 Z1015 20) u52 52),Z4596,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5661,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2382,(R Z6833 u52 52),Z2382,Z2382⟩⟩,⟨⟨(R u16 Z368 16),Z3696,Z7585,(R u16 Z368 16)⟩,⟨Z1181,Z4838,Z1181,Z1181⟩,⟨(R u100 Z1862 100),Z6071,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2587 49),Z6994,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z531,Z3992,(R Z7706 u52 52),Z531⟩,⟨Z1333,Z5024,Z1333,Z1333⟩,⟨(R Z2052 u36 36),Z6387,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u49 Z2901 49),Z7202,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z7367,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4336,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1473 29),(R Z5473 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2264 u36 36),Z6752,(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨Z276,Z3563,(R Z7533 u52 52),Z276⟩,⟨Z1096,Z4688,Z1096,Z1096⟩,⟨(R Z1658 u80 80),(R Z5727 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2472,(R Z6871 u52 52),Z2472,Z2472⟩⟩,⟨⟨(R Z400 u80 80),Z3739,(R Z7619 u52 52),(R Z400 u80 80)⟩,⟨(R u20 Z1202 20),Z4874,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨(R u49 Z2682 49),Z7028,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z563 u79 79),Z4032,(R Z7735 u52 52),(R Z563 u79 79)⟩,⟨Z1354,(R Z5213 u79 79),Z1354,Z1354⟩,⟨Z2138,Z6442,Z2138,Z2138⟩,⟨Z2978,Z7231,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,Z7392,(R u1 Z100 1)⟩,⟨(R Z930 u84 84),Z4403,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1496 93),(R Z5534 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),Z6796,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z310,Z3596,Z7549,Z310⟩,⟨Z1131,(R Z4770 u79 79),Z1131,Z1131⟩,⟨(R u100 Z1749 100),(R Z5830 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2507 113),Z6912,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z455,Z3827,Z7652,Z455⟩,⟨(R u56 Z1221 56),(R Z4930 u79 79),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1960,Z6222,Z1960,Z1960⟩,⟨Z2768,Z7092,Z2768,Z2768⟩⟩,⟨⟨Z579,Z4094,(R Z7785 u52 52),Z579⟩,⟨Z1389,(R Z5236 u79 79),Z1389,Z1389⟩,⟨Z2172,Z6502,Z2172,Z2172⟩,⟨(R Z3025 u63 63),Z7262,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7501,Z141⟩,⟨(R Z985 u84 84),Z4520,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1531 93),Z5579,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6815,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3645,Z7567,(R (R Z352 u79 79) u103 103)⟩,⟨Z1148,Z4806,Z1148,Z1148⟩,⟨(R u100 Z1845 100),(R Z6006 u52 52),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2528 49),Z6954,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z501,Z3868,(R Z7673 u52 52),Z501⟩,⟨(R u93 Z1286 93),Z4977,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1984,Z6282,Z1984,Z1984⟩,⟨Z2803,(R Z7151 u64 64),Z2803,Z2803⟩⟩,⟨⟨(R Z612 u80 80),(R Z4202 u79 79),Z7810,(R Z612 u80 80)⟩,⟨Z1409,(R Z5261 u79 79),Z1409,Z1409⟩,⟨Z2194,Z6603,Z2194,Z2194⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7309,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3182 u64 64),(R Z7314 u52 52),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4210 u79 79),(R Z7820 u52 52),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,(R Z5278 u79 79),Z1414,Z1414⟩,⟨Z2203,(R Z6630 u52 52),Z2203,Z2203⟩⟩,⟨⟨Z172,Z3464,(R Z7506 u52 52),Z172⟩,⟨(R u20 Z992 20),Z4533,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1554 29),Z5606,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6821,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z357,Z3672,(R Z7572 u52 52),Z357⟩,⟨Z1169,(R Z4818 u103 103),Z1169,Z1169⟩,⟨(R u100 Z1851 100),(R Z6026 u64 64),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2550 113),Z6961,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z509,Z3877,Z7679,Z509⟩,⟨Z1307,Z4991,Z1307,Z1307⟩,⟨Z2001,Z6358,Z2001,Z2001⟩,⟨(R u56 Z2844 56),Z7165,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3255 127),(R Z7342 u64 64),Z35⟩,⟨(R u16 Z787 16),(R Z4234 u79 79),(R Z7847 u64 64),(R u16 Z787 16)⟩,⟨Z1440,Z5424,Z1440,Z1440⟩,⟨Z2240,(R Z6725 u52 52),Z2240,Z2240⟩⟩,⟨⟨Z244,Z3528,Z7522,Z244⟩,⟨(R u29 Z1056 29),Z4616,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1639,(R Z5682 u103 103),Z1639,Z1639⟩,⟨(R u45 Z2395 45),Z6841,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u16 Z373 16),Z3716,Z7593,(R u16 Z373 16)⟩,⟨Z1187,Z4847,Z1187,Z1187⟩,⟨(R u100 Z1867 100),Z6094,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2602 113),Z7009,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z541,Z4006,Z7713,Z541⟩,⟨Z1342,(R Z5034 u103 103),Z1342,Z1342⟩,⟨(R (R Z2080 u103 103) u120 120),Z6402,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z7207,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3323,(R Z7376 u64 64),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4350,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1481 29),(R Z5483 u103 103),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2275,Z6760,Z2275,Z2275⟩⟩,⟨⟨Z289,Z3570,(R Z7538 u64 64),Z289⟩,⟨Z1114,Z4736,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2484 u80 80),(R Z6880 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z405 u80 80),Z3760,(R Z7626 u64 64),(R Z405 u80 80)⟩,⟨(R u20 Z1207 20),Z4887,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1940,Z6178,Z1940,Z1940⟩,⟨(R u113 Z2726 113),(R Z7067 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z568,(R Z4055 u79 79),(R Z7748 u52 52),Z568⟩,⟨Z1359,(R Z5220 u79 79),Z1359,Z1359⟩,⟨Z2151,Z6458,Z2151,Z2151⟩,⟨Z2992,Z7241,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,Z7490,(R u65 Z115 65)⟩,⟨Z936,Z4448,Z936,Z936⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5554,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2315 109),Z6802,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z321,Z3617,(R Z7554 u52 52),Z321⟩,⟨Z1136,(R (R Z4776 u79 79) u103 103),Z1136,Z1136⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6925,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3832,Z7658,(R u14 Z472 14)⟩,⟨(R Z1248 u84 84),Z4955,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1968,Z6242,Z1968,Z1968⟩,⟨Z2779,(R Z7101 u52 52),Z2779,Z2779⟩⟩,⟨⟨Z585,Z4103,Z7798,Z585⟩,⟨Z1394,(R Z5242 u79 79),Z1394,Z1394⟩,⟨Z2180,Z6522,Z2180,Z2180⟩,⟨(R u127 Z3044 127),Z7269,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3198,Z7318,(R u65 Z22 65)⟩,⟨(R u14 (R Z696 u13 13) 14),(R Z4219 u79 79),Z7825,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u20 Z1418 20),(R (R Z5285 u79 79) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2211,(R Z6658 u52 52),Z2211,Z2211⟩⟩,⟨⟨(R u100 Z180 100),Z3472,Z7510,(R u100 Z180 100)⟩,⟨(R u20 Z1000 20),Z4546,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u29 Z1565 29),Z5632,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6825,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3680,Z7576,(R u16 Z361 16)⟩,⟨Z1173,Z4824,Z1173,Z1173⟩,⟨(R u100 Z1855 100),Z6046,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2554 113),Z6974,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z513,Z3974,(R Z7686 u64 64),Z513⟩,⟨Z1321,(R Z5004 u103 103),Z1321,Z1321⟩,⟨(R u56 Z2033 56),Z6370,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),Z7174,(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R Z3261 u125 125) 127),(R Z7347 u52 52),(R u1 Z39 1)⟩,⟨(R u16 (R u14 Z791 14) 16),(R Z4247 u79 79),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5437,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2245 60),Z6736,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u14 Z261 14),Z3534,Z7526,(R u14 Z261 14)⟩,⟨(R u93 Z1076 93),(R Z4632 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1647,(R Z5717 u103 103),Z1647,Z1647⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6859,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z385,Z3725,Z7608,Z385⟩,⟨Z1195,Z4853,Z1195,Z1195⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R Z7016 u52 52),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z548,(R Z4019 u103 103),(R Z7720 u52 52),Z548⟩,⟨Z1346,Z5042,Z1346,Z1346⟩,⟨(R u109 Z2115 109),Z6414,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2950 60),Z7211,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z87,Z3333,(R Z7382 u64 64),Z87⟩,⟨(R u20 Z896 20),Z4364,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1486 93),Z5494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u100 Z2283 100),Z6772,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z296,Z3577,Z7542,Z296⟩,⟨Z1119,Z4742,Z1119,Z1119⟩,⟨Z1712,(R Z5794 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R Z6895 u52 52),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3764,(R Z7637 u52 52),(R u1 Z421 1)⟩,⟨(R u20 Z1213 20),(R Z4922 u79 79),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1947,Z6194,Z1947,Z1947⟩,⟨(R u56 Z2738 56),Z7085,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u16 Z572 16),Z4070,Z7761,(R u16 Z572 16)⟩,⟨Z1381,(R Z5226 u79 79),Z1381,Z1381⟩,⟨Z2159,Z6474,Z2159,Z2159⟩,⟨(R Z2996 u124 124),Z7248,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3386,Z7494,(R u65 Z125 65)⟩,⟨(R u20 Z944 20),Z4462,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u29 Z1507 29),(R Z5561 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z6807,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z329,Z3633,Z7558,Z329⟩,⟨Z1141,(R Z4782 u79 79),Z1141,Z1141⟩,⟨(R Z1786 u36 36),Z5978,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2516 113),Z6947,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3859,Z7664,(R u14 Z478 14)⟩,⟨(R (R Z1253 u84 84) u120 120),Z4960,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1972,Z6258,Z1972,Z1972⟩,⟨(R Z2783 u120 120),(R Z7117 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z599,Z4116,(R Z7802 u64 64),Z599⟩,⟨Z1401,(R (R Z5250 u79 79) u103 103),Z1401,Z1401⟩,⟨Z2185,Z6550,Z2185,Z2185⟩,⟨(R u60 Z3056 60),(R (R Z7282 u52 52) u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3207 u125 125),Z7327,(R u65 Z26 65)⟩,⟨(R u16 (R u14 Z778 14) 16),(R (R Z4224 u79 79) u103 103),(R (R Z7836 u52 52) u64 64),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u20 Z1424 20),(R Z5292 u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2223,Z6674,Z2223,Z2223⟩⟩,⟨⟨Z194,Z3505,Z7514,Z194⟩,⟨(R (R u20 Z1011 20) u52 52),(R Z4590 u103 103),(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5654,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2361 109),Z6829,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z365,Z3688,(R Z7582 u52 52),Z365⟩,⟨Z1178,Z4832,Z1178,Z1178⟩,⟨(R u100 Z1859 100),Z6062,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2558 113),Z6979,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z524,(R Z3983 u79 79),Z7698,Z524⟩,⟨Z1329,Z5010,Z1329,Z1329⟩,⟨(R u56 Z2044 56),Z6382,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),Z7181,(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3300 127),(R Z7361 u64 64),(R u1 Z44 1)⟩,⟨(R u16 Z797 16),Z4318,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2254 60),Z6746,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u14 Z265 14),Z3540,(R Z7530 u64 64),(R u14 Z265 14)⟩,⟨(R u93 Z1088 93),Z4668,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1655 u80 80),Z5723,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2456 u64 64),Z6865,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z392,Z3735,Z7615,Z392⟩,⟨Z1199,Z4869,Z1199,Z1199⟩,⟨(R u109 Z1917 109),Z6134,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),(R Z7022 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z560 u79 79),Z4029,Z7725,(R Z560 u79 79)⟩,⟨Z1350,(R Z5209 u79 79),Z1350,Z1350⟩,⟨(R u109 Z2128 109),Z6430,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2962 60),Z7222,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3341,(R (R Z7387 u52 52) u64 64),(R u1 Z91 1)⟩,⟨Z926,(R Z4392 u103 103),Z926,Z926⟩,⟨(R u93 Z1491 93),Z5526,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z6793,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z300,Z3591,(R Z7546 u52 52),Z300⟩,⟨Z1125,Z4746,Z1125,Z1125⟩,⟨(R Z1735 u36 36),(R Z5817 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2503 49),Z6907,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,Z7644,(R u65 Z446 65)⟩,⟨(R u20 Z1218 20),(R Z4926 u79 79),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1953,(R Z6210 u52 52),Z1953,Z1953⟩,⟨(R u56 Z2750 56),(R Z7089 u52 52),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4079,Z7779,(R u16 Z576 16)⟩,⟨Z1385,(R Z5230 u79 79),Z1385,Z1385⟩,⟨Z2166,(R Z6490 u64 64),Z2166,Z2166⟩,⟨(R u60 Z3002 60),Z7255,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3427,Z7498,(R u65 Z129 65)⟩,⟨Z980,Z4496,Z980,Z980⟩,⟨(R u93 Z1527 93),Z5570,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6812 u52 52),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z349 u103 103),Z3641,(R Z7563 u64 64),(R Z349 u103 103)⟩,⟨Z1145,Z4802,Z1145,Z1145⟩,⟨(R u100 Z1799 100),Z5994,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2521 113),Z6951,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z495,Z3863,Z7668,Z495⟩,⟨(R u29 Z1266 29),(R Z4971 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1976,(R Z6271 u52 52),Z1976,Z1976⟩,⟨(R u56 Z2791 56),(R Z7127 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z606,(R Z4198 u79 79),(R Z7806 u52 52),Z606⟩,⟨Z1406,(R Z5256 u79 79),Z1406,Z1406⟩,⟨Z2189,(R Z6579 u52 52),Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 Z3243 127),Z7336,(R u65 Z30 65)⟩,⟨(R u16 Z783 16),(R Z4230 u79 79),(R (R Z7842 u52 52) u64 64),(R u16 Z783 16)⟩,⟨(R u60 Z1429 60),(R Z5301 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2236,(R Z6699 u64 64),Z2236,Z2236⟩⟩,⟨⟨(R u65 Z227 65),Z3510,Z7518,(R u65 Z227 65)⟩,⟨Z1042,Z4600,Z1042,Z1042⟩,⟨Z1606,(R Z5672 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6834,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z369,Z3707,Z7586,Z369⟩,⟨Z1182,Z4840,Z1182,Z1182⟩,⟨(R u100 Z1863 100),Z6074,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2588 49),(R Z6995 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z533,Z3994,Z7708,Z533⟩,⟨Z1335,Z5027,Z1335,Z1335⟩,⟨(R u100 Z2067 100),Z6390,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u113 Z2921 113),Z7203,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R Z7369 u64 64),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1474 29),Z5474,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,Z6753,Z2269,Z2269⟩⟩,⟨⟨Z277,Z3564,Z7534,Z277⟩,⟨Z1101,Z4702,Z1101,Z1101⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5730 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2473,(R (R Z6873 u52 52) u64 64),Z2473,Z2473⟩⟩,⟨⟨(R Z401 u80 80),Z3741,(R Z7620 u52 52),(R Z401 u80 80)⟩,⟨Z1203,(R Z4877 u103 103),Z1203,Z1203⟩,⟨Z1931,Z6154,Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z7029,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z564 u79 79),Z4042,Z7741,(R Z564 u79 79)⟩,⟨Z1355,(R (R Z5214 u79 79) u103 103),Z1355,Z1355⟩,⟨Z2140,(R Z6446 u64 64),Z2140,Z2140⟩,⟨Z2979,(R Z7232 u52 52),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3355,(R Z7394 u64 64),(R u1 Z101 1)⟩,⟨(R Z931 u84 84),Z4404,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5537,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2309 45),Z6798,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z314,Z3613,Z7550,Z314⟩,⟨Z1132,(R Z4771 u79 79),Z1132,Z1132⟩,⟨(R u100 Z1750 100),Z5838,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2508 113),Z6914,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z459,Z3828,Z7653,Z459⟩,⟨Z1229,(R Z4931 u79 79),Z1229,Z1229⟩,⟨Z1963,Z6223,Z1963,Z1963⟩,⟨Z2769,Z7093,Z2769,Z2769⟩⟩,⟨⟨Z580,Z4095,(R (R Z7786 u52 52) u64 64),Z580⟩,⟨Z1390,(R Z5238 u79 79),Z1390,Z1390⟩,⟨Z2175,Z6506,Z2175,Z2175⟩,⟨(R u127 Z3037 127),Z7265,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3458,Z7502,(R u20 Z147 20)⟩,⟨(R Z986 u84 84),(R Z4522 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1533 93),Z5587,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),(R Z6817 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z353,Z3647,Z7568,Z353⟩,⟨Z1154,Z4807,Z1154,Z1154⟩,⟨(R u100 Z1847 100),Z6010,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2529 49),Z6955,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z505,Z3873,(R Z7674 u52 52),Z505⟩,⟨(R u93 Z1287 93),Z4980,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1987,(R Z6290 u64 64),Z1987,Z1987⟩,⟨(R u127 Z2828 127),(R Z7152 u52 52),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4203 u79 79),(R Z7811 u64 64),(R Z613 u80 80)⟩,⟨Z1410,(R Z5262 u79 79),Z1410,Z1410⟩,⟨Z2195,(R Z6606 u52 52),Z2195,Z2195⟩,⟨Z3158,Z7310,Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41625 ok41625)
