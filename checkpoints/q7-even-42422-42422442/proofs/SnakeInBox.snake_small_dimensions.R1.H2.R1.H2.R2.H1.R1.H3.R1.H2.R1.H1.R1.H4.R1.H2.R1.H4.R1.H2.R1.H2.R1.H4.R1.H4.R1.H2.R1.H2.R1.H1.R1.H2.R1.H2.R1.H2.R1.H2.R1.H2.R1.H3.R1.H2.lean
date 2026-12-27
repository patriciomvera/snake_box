import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s30320 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 972878684850667656) (lf 11677581358) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17181376688) (lf 130857454231662) (lf 17181376688) (lf 17181376688)) (node (lf 1990885) (lf 1071984265669754916) (lf 1990885) (lf 1990885))) (node (node (lf 1677860873) (lf 11543273516) (lf 1677860873) (lf 1677860873)) (node (lf 3825606665) (lf 7527082324569524437036) (lf 3825606665) (lf 3825606665)) (node (lf 51132727140421) (lf 9076861008551869251592) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127393965) (lf 1153035866970128452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187857) (lf 963886874261880899) (lf 1187857) (lf 1187857)) (node (lf 1071953480082833550) (lf 972862740790706184) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311307530389) (lf 140753058775054) (lf 119311307530389) (lf 119311307530389)) (lf 206716105818168)) (node (node (lf 954862087250813060) (lf 86871619387416) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957911) (lf 747687706351681572) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007699) (lf 1153052356557783062) (lf 1007699) (lf 1007699)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 6509764625) (lf 123157516910646) (lf 6509764625) (lf 6509764625)) (node (lf 13758931077) (lf 1044913188002447368) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 8781442903887011250214) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 14227767363) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 7896017207143898185774) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 8707601870102859120652) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315529777) (lf 9076870055333542608976) (lf 7315529777) (lf 7315529777))) (node (node (lf 44533509398541) (lf 86871082516496) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686289) (lf 936833944040112140) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 6494001592850987663380) (lf 48934106587207) (lf 48934106587207)) (lf 17249001711)) (node (node (lf 100615985504407) (lf 8264852997332330070040) (lf 100615985504407) (lf 100615985504407)) (node (lf 466999) (lf 882796796832153638) (lf 466999) (lf 466999)) (node (lf 8389402717) (lf 7674638258362913259556) (lf 8389402717) (lf 8389402717)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 138553498501216) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277897) (lf 7969732104954111623176) (lf 13356277897) (lf 13356277897)) (node (lf 7986798663) (lf 140753058971686) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 1008895937332641822) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812916909) (lf 8265060178308352278580) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 140753058758668) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 9076897092324469669996) (lf 8389566549) (lf 8389566549))) (node (node (lf 936828446616682632) (lf 8264852992934283558928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 1071941932995690510) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 6125057705276382412822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293443)) (node (node (lf 1253401) (lf 918817892102406168) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 1062946279485440048) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 9076626836764408348708) (lf 6376054815) (lf 6376054815)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 918813493921603600) (lf 4764852231) (lf 4764852231)) (node (lf 100617059360903) (lf 9297969747952281223198) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143113) (lf 8707655911099364409352) (lf 15638143113) (lf 15638143113)) (node (lf 16040943787) (lf 1099005864239333424) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370651179753903570950) (lf 954870335466537012) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91276186993368266130636814) (lf 963886874261880910) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839167571) (lf 8781388847497343172622) (lf 5839167571) (lf 5839167571)) (lf 1135041811574325428)) (node (node (lf 46732801122323) (lf 9297969740255699828752) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322458773) (lf 738675561106538518) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 1153012774138593302) (lf 123709622509781) (lf 123709622509781)) (lf 3162383)) (node (node (lf 5972893705) (lf 116558836432926) (lf 5972893705) (lf 5972893705)) (node (lf 1548461) (lf 972886377069330459) (lf 1548461) (lf 1548461)) (node (lf 141302345474265) (lf 9076689887159191650340) (lf 141302345474265) (lf 141302345474265)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 138550143057966) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 1071986464089030764) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 8781713118765142343716) (lf 1990887) (lf 1990887))) (node (node (lf 10268778631) (lf 13087653934) (lf 10268778631) (lf 10268778631)) (node (lf 1333096279248764936) (lf 8264961094718503436332) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 59928551661581) (lf 6493893502061884063756) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 1153040265150922822) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44531361898509) (lf 1135024766928781398) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365777) (lf 1098963530357309448) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510599237781) (lf 6051207677487115059220) (lf 121510599237781) (lf 121510599237781)) (lf 1024123)) (node (node (lf 47830836387863) (lf 100065759117336) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 891802896575283236) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 7305658340891777351716) (lf 1810635) (lf 1810635)) (lf 3408169))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 117661435084876) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 6493920521460625080328) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 7674674288259443916838) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 8264961095818015064110) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 6789194529629104635916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522141232) (lf 9003074076237361938520) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 5436219409) (lf 100065222246416) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 1071941932861472780) (lf 3691405331) (lf 3691405331)) (node (lf 65426915254295) (lf 7969822183543728963604) (lf 65426915254295) (lf 65426915254295)) (lf 140753999085790)) (node (node (lf 118209782161559) (lf 9297933715856727310360) (lf 118209782161559) (lf 118209782161559)) (node (lf 466969) (lf 127554490163238) (lf 466969) (lf 466969)) (node (lf 15101305045) (lf 8781442902787499622436) (lf 15101305045) (lf 15101305045)) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 7895981169550786134046) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638143175) (lf 1153011673687425032) (lf 15638143175) (lf 15638143175)) (node (lf 15638257863) (lf 7674674293757002055728) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401546) (lf 918828892922937388) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304812884109) (lf 8265096207105371308084) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223439) (lf 6051198666989325418510) (lf 6510223439) (lf 6510223439)) (lf 68727329169461)) (node (node (lf 936845489248239752) (lf 774698305979777040) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973740197) (lf 747682760227078164) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 7305649325995941199894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023)) (node (node (lf 1677910025) (lf 963853888912998424) (lf 1677910025) (lf 1677910025)) (node (lf 1548467) (lf 936849887965347896) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 1044942876695887908) (lf 15101321375) (lf 15101321375)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 7822338308443889827870) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874094915720) (lf 7969822176946659196936) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68726792478797) (lf 1153051258790969392) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96216999387275) (lf 112155421147203) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122137102) (lf 9298167936022699835476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 6494001589552452780046) (lf 14430134419) (lf 14430134419)) (lf 13798700558169410289718)) (node (node (lf 10182981059645284720644) (lf 9297978747454954586128) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002839869819446395028) (lf 828747553654112278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 1153018271696814102) (lf 123709622509721) (lf 123709622509721)) (lf 3326223)) (node (node (lf 101715094462613) (lf 95669054717996) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 1071965573368102982) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 8707800041680603316260) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 116560312827956) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 6493884492663606050824) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1153052357497307172) (lf 1925315) (lf 1925315))) (node (node (lf 10268844169) (lf 12214362166) (lf 10268844169) (lf 10268844169)) (node (lf 7181033515) (lf 8265060173910305767468) (lf 7181033515) (lf 7181033515)) (node (lf 130305886871749) (lf 1153003977374351372) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 1153040265822011472) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 6420151563962208682000) (lf 3288473615) (lf 3288473615)) (node (lf 3288719377) (lf 698139315498287116) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 6493992585651732906004) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050675216444)) (node (node (lf 84022336846697872777953286) (lf 117657945423896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 828762948696850582) (lf 1062939682415673380) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1826971) (lf 8707610890496253411364) (lf 1826971) (lf 1826971)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 14362001486) (lf 1351843) (lf 1351843)) (node (lf 12027736550504854511682) (lf 8707529810309797806088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906676933) (lf 9002839861568947552294) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 16912769148) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 963865983540903982) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 8707655913298387664908) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 1108015266275442796) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015049) (lf 117657408552976) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308936883) (lf 747682759824424974) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 8707836061681529323540) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16510730462)) (node (node (lf 118208171532423) (lf 7527082313574408159256) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 140748629696550) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 7231952429390097743908) (lf 16980353237) (lf 16980353237)) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 7895990176750040891422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077637) (lf 7969741112153366380552) (lf 15638077637) (lf 15638077637)) (node (lf 16040911015) (lf 7969885249331675054128) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 963877534184423468) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 963870381587415094) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448785) (lf 6493992582353198022670) (lf 5436448785) (lf 5436448785)) (lf 139104664461493)) (node (node (lf 5570224147) (lf 7527055287578597376016) (lf 5570224147) (lf 5570224147)) (node (lf 134702322573477) (lf 936833944576983060) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603545) (lf 8707601875600417259542) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)) (node (node (lf 48929945346057) (lf 8265096191712208519192) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 1071957876786708536) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 9076680879959936892964) (lf 1843297) (lf 1843297)) (lf 3260743))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (node (lf 3825524773) (lf 1134993975838097438) (lf 3825524773) (lf 3825524773)) (node (lf 5302231115) (lf 1044942874816839688) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429613) (lf 1044953873154506808) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911371) (lf 963882483530252364) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 698140414741495816) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327403610181) (lf 9002803819577788989454) (lf 64327403610181) (lf 64327403610181)) (lf 16577781943)) (node (node (lf 99516071190661) (lf 8265060158517142978576) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 972862741730230294) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368537) (lf 1153030366324899862) (lf 14564368537) (lf 14564368537)) (lf 3277079)) (node (node (lf 119309428007063) (lf 11543363628) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685090993) (lf 127557308735568) (lf 12685090993) (lf 12685090993)) (node (lf 1153045214430691536) (lf 1153035864822644772) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 999886538786652302) (lf 112162400469046) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940561512599404548) (lf 8707493781512778776584) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 7674638259462424887334) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 1335374) (lf 2885787659) (lf 2885787659)) (node (lf 11745452171) (lf 9298167914032467279916) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 7305649320498383061004) (lf 130306960662733) (lf 130306960662733)) (node (lf 131407344877742) (lf 140753059315792) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175837705) (lf 7822104113566684741648) (lf 26939175837705) (lf 26939175837705)) (node (lf 401425) (lf 792718755963994124) (lf 401425) (lf 401425)) (node (lf 9002984002601856041108) (lf 7674584206371291693076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153060609204256956)) (node (node (lf 87421443301523) (lf 6641539518842936737816) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107986125593821334) (lf 140748495478820) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999920077649821850) (lf 1153012775078117412) (lf 999920077649821850) (lf 999920077649821850)) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 8707538817509052563464) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 9002983976757023670310) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 878296495940796446) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 8265105211006091182126) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 8707800028486463782924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 140753864818804) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697043081) (lf 6420178585559972954128) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 891797947900542990) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 9003074038853966594068) (lf 135804250415255) (lf 135804250415255)) (lf 17249050849)) (node (node (lf 7896026205551489900690) (lf 819738700300075032) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 891809493645049904) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1044936279626022948) (lf 6510338135) (lf 6510338135)) (lf 3473723))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 6912598055) (lf 810734799580200990) (lf 6912598055) (lf 6912598055)) (node (lf 15637979273) (lf 1153012773199069192) (lf 15637979273) (lf 15637979273)) (node (lf 15638249700) (lf 8707836077074692112432) (lf 15638249700) (lf 15638249700))) (node (node (lf 43432789794827) (lf 95668451000366) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941189316623) (lf 1008918473160114252) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 7674584203072756809742) (lf 14027432081) (lf 14027432081)) (lf 1135041812513980596)) (node (node (lf 14161207443) (lf 9297942718657935556624) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1098959680723705876) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 1153011674626949142) (lf 6510288981) (lf 6510288981)) (lf 3195149)) (node (node (lf 5972893717) (lf 98966650126366) (lf 5972893717) (lf 5972893717)) (node (lf 4094074925) (lf 1062957274601717828) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 1044943976207532068) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375437))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 13355901063) (lf 13355901063)) (node (lf 3825524745) (lf 9298167906335885885470) (lf 3825524745) (lf 3825524745)) (node (lf 15772246155) (lf 1153040260990173192) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1108013064030961720) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783705509597364358) (lf 117653516173347) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384938639) (lf 828747552714588168) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 1153035863346249742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986913337)) (node (node (lf 810731505810817156) (lf 1134986279256702992) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 1098963531296833558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 140753058840598) (lf 761939) (lf 761939)) (lf 3490079)) (node (node (lf 119309428007049) (lf 138550008840236) (lf 119309428007049) (lf 119309428007049)) (node (lf 12617973936) (lf 127557845606488) (lf 12617973936) (lf 12617973936)) (node (lf 942115) (lf 9002983975657512042532) (lf 942115) (lf 942115)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 972878684850651272) (lf 116559910174766) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 565315) (lf 134155989114996) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1099005863434027044) (lf 1876163) (lf 1876163))) (node (node (lf 9739988966106397196292) (lf 13087637548) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1333096279248781348) (lf 7896017206044386557996) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 59928820162629) (lf 1153051256106614792) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 140753059217476) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9346855575561) (lf 1135023662652096579) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071952929991475342) (lf 127553751810056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319301) (lf 9076861011850404134926) (lf 134704470319301) (lf 134704470319301)) (lf 1693418338862694456)) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 792723704772952100) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608356753915930) (lf 6494001601647080685604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 158331687862288) (lf 138550679928886) (lf 158331687862288) (lf 158331687862288)) (node (lf 15369674949) (lf 8707502788712033533960) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 9002803832771928522790) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 14228676692) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 8264952088618760306734) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 6494001588452941152268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522370640) (lf 1099005866923688024) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 3288473609) (lf 94567664025616) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 972862741059141644) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 1044931880505704468) (lf 52232775721031) (lf 52232775721031)) (lf 17249001695)) (node (node (lf 118208171548823) (lf 9297870665461944008728) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 891803996086911014) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 7969786163542802956324) (lf 6241820749) (lf 6241820749)) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 7527046288075924013086) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335815) (lf 1044925282630533128) (lf 14564335815) (lf 14564335815)) (node (lf 6912794663) (lf 9076861025044543668262) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 783720904101576748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577741) (lf 9298077846437966217268) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 9003074034455920082956) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 1153055660864077932) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638247921714299016) (lf 9297870661063897497616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593337380) (lf 140747891392526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 6493992586751244533782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326211)) (node (node (lf 1677910037) (lf 7896125281440327368728) (lf 1677910037) (lf 1677910037)) (node (lf 417819) (lf 1071953478740197424) (lf 417819) (lf 417819)) (node (lf 6375989279) (lf 7305793448880598712356) (lf 6375989279) (lf 6375989279)) (lf 3227973))) (node (node (node (lf 2617434119) (lf 79170072240144) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 7527091324072197799966) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874766020804) (lf 9002803816279254106120) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15772246187) (lf 140753059053616) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723237347941498886) (lf 963877534721294388) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1008923970718318670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 9002749776382260445198) (lf 14430150867) (lf 14430150867)) (lf 2023543)) (node (node (lf 46732801155093) (lf 819734302253563920) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 738672810515529750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384981) (lf 7969786155846221561878) (lf 14564384981) (lf 14564384981)) (lf 3211535)) (node (node (lf 5973155865) (lf 117658348077086) (lf 5973155865) (lf 5973155865)) (node (lf 2072765) (lf 972886379418288198) (lf 2072765) (lf 2072765)) (node (lf 141302345474257) (lf 1153030367264423972) (lf 141302345474257) (lf 141302345474257)) (lf 3408207)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 1269899) (lf 100067638165556) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 1099008061853302892) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 9003074047650059616292) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 12080930868) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 918828887218683948) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 8707502790911056789516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413527748780) (lf 140753059233862) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1140973577) (lf 83572547584016) (lf 1140973577) (lf 1140973577)) (node (lf 3288719405) (lf 1107970729612066824) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 7969669061156398088212) (lf 134704738771141) (lf 134704738771141)) (lf 2072701)) (node (node (lf 47832447000599) (lf 112160387203096) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 936838892849070116) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 7674593222366639472676) (lf 1810587) (lf 1810587)) (lf 3424553))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 123158993305676) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 6789068426640514777096) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 7969822193439333613606) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 15033720928) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 7822338317239982850094) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 7674638245168773726220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317387923504) (lf 9076861052532334362712) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 79724190736521) (lf 112159850332176) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717969971) (lf 1107970729880502284) (lf 7717969971) (lf 7717969971)) (node (lf 65426780905495) (lf 8707691946493453205524) (lf 65426780905495) (lf 65426780905495)) (lf 17181884654)) (node (node (lf 100615985488019) (lf 7527055291976643887128) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 1062940781927301158) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 9002803831672416895012) (lf 15101305037) (lf 15101305037)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682631049378) (lf 8264916051025648255006) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564253833) (lf 6494001586253917896712) (lf 14564253833) (lf 14564253833)) (node (lf 15638257831) (lf 1044936280431329328) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 918841537910636588) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 8265105214304626065460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412305) (lf 6051207674188580175886) (lf 53331750412305) (lf 53331750412305)) (lf 139104664576213)) (node (node (lf 1204243) (lf 7895981161854204739600) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 792718756500865044) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 7674584207470803320854) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 3825410071) (lf 1008889885857792024) (lf 3825410071) (lf 3825410071)) (node (lf 1548459) (lf 972878684984377400) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 8707745998485074772004) (lf 1827031) (lf 1827031)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 9298077834343338311710) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874766020744) (lf 1044936277746974728) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8389501005) (lf 9076870037741356564528) (lf 8389501005) (lf 8389501005))) (node (node (lf 87420906365063) (lf 112163272900684) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524510375) (lf 698134917183275016) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309182611) (lf 6789149494732342476814) (lf 16309182611) (lf 16309182611)) (lf 16577880279)) (node (node (lf 99516071190675) (lf 918813494055895056) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 882790749182656534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 1044936278686498838) (lf 14564384921) (lf 14564384921)) (lf 3195157)) (node (node (lf 119307280507029) (lf 98967589650476) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309039) (lf 140750776918086) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 8781587017975575740452) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3539279)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 87421510402190) (lf 117659824472116) (lf 87421510402190) (lf 87421510402190)) (node (lf 1613893) (lf 6789032397843495747592) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 9076897052742051069988) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 13087719478) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468587) (lf 1008900880974069804) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 6125057699778824273932) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449731119) (lf 1062977069367787600) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 6715299469142098378768) (lf 5435957263) (lf 5435957263)) (node (lf 3288702993) (lf 698140415009931276) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406084) (lf 6789140490831622602772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020088513050138345532)) (node (node (lf 84023517438318590189256710) (lf 123155503644696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986675685277862) (lf 1071946881670430756) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1728715) (lf 8781397866791225835556) (lf 1728715) (lf 1728715)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3309943) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 15033172046) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 9002677715489687502856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676901) (lf 9076626837863919976486) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304007577771) (lf 1008901980485697582) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028331806735) (lf 9002803818478277361676) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662547) (lf 140753327947884) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 123154966773776) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 792718756098211854) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 9002983966861419020308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17249050849)) (node (node (lf 118209782210711) (lf 810731501045317656) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717040857240) (lf 140748629434406) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353229) (lf 7305739405685070168100) (lf 16980353229) (lf 16980353229)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 8264925058224903012382) (lf 1368103) (lf 1368103)) (node (lf 14027366537) (lf 1044926382142177288) (lf 14027366537) (lf 14027366537)) (node (lf 16577781959) (lf 1044949474571059248) (lf 16577781959) (lf 16577781959))) (node (node (lf 43432789811215) (lf 1008900880973791267) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 1008906378532208694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 6789140487533087719438) (lf 6510223377) (lf 6510223377)) (lf 139104664330421)) (node (node (lf 10134659219) (lf 783705505234534416) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 972862741596012564) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288983) (lf 8781388851895389683734) (lf 6510288983) (lf 6510288983)) (lf 3227913)) (node (node (lf 48932092846103) (lf 8265105198911463276568) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 936856485035114564) (lf 1400987) (lf 1400987)) (node (lf 6510321753) (lf 1153029267752779812) (lf 6510321753) (lf 6510321753)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 810737553325326360) (lf 11208351879) (lf 11208351879)) (node (lf 2617548809) (lf 7896161313535881281566) (lf 2617548809) (lf 2617548809)) (node (lf 99740291179273090748661770) (lf 8707800026287440527368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 1062977067757174840) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911367) (lf 1135019267223158860) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 738675560167014408) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 1044936278149627918) (lf 48933972254741) (lf 48933972254741)) (lf 16577650871)) (node (node (lf 117108257235077) (lf 9298077826646756917264) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 127553751924758) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272217) (lf 1153035863883120662) (lf 15101272217) (lf 15101272217)) (lf 3359007)) (node (node (lf 101715094446217) (lf 116559775957036) (lf 101715094446217) (lf 101715094446217)) (node (lf 17248526521) (lf 1062963871671484496) (lf 17248526521) (lf 17248526521)) (node (lf 843877) (lf 1044953871812329508) (lf 843877) (lf 843877)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 2080579601) (lf 12214452278) (lf 2080579601) (lf 2080579601)) (node (lf 11953940565910645915652) (lf 6051171642093026263048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 7969786164642314584102) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 639043) (lf 5033271307) (lf 5033271307)) (node (lf 15772016811) (lf 6715425586424339398702) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 7674584201973245181964) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 9003074071839315427408) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361882121) (lf 7895891089861657165840) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702701) (lf 828747552983023628) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 7969732111551181389844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153060609204125884)) (node (node (lf 100615582834835) (lf 7526983234382605828120) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 140748495216676) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 6789194542823244169252) (lf 1810525) (lf 1810525)) (lf 3506479))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 3557138469) (lf 138552693194836) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575395639430) (lf 1153003977105915912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 1153040263003439142) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95117487743109) (lf 783715955963707422) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511141) (lf 9298167915131978907694) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364581849158054887438) (lf 1153035863212032012) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16309182643) (lf 140753999036534) (lf 16309182643) (lf 16309182643))) (node (node (lf 114910844559501) (lf 6641539514444890226704) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412517) (lf 936833944174329870) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 9076861015148939018260) (lf 135804116164759) (lf 135804116164759)) (lf 3162371)) (node (node (lf 7896026202252887867526) (lf 7896026202248525037592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 936845489918836784) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 8707691955289546227748) (lf 6510338127) (lf 6510338127)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 878288798419763216) (lf 4764803079) (lf 4764803079)) (node (lf 30239724199943) (lf 7822230222052832739358) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638143185) (lf 7674638242969750470664) (lf 15638143185) (lf 15638143185)) (node (lf 16040960235) (lf 9076770958549554233392) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750407) (lf 107214061289518) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060967) (lf 8265096220299510841420) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085556881) (lf 7969732108252646506510) (lf 123709085556881) (lf 123709085556881)) (lf 1135041812513849524)) (node (node (lf 14161436819) (lf 810727102998806544) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 1098959681194197012) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385241) (lf 6494001593950499291158) (lf 5973385241) (lf 5973385241)) (lf 3244301)) (node (node (lf 31337759285257) (lf 100066161770526) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107765) (lf 1071964473856475204) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 8707755005684329529380) (lf 141302345490649) (lf 141302345490649)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (node (lf 3825606693) (lf 7527055302971760164908) (lf 3825606693) (lf 3825606693)) (node (lf 1053954476615417994) (lf 1062977064535949320) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 140753059119160) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206245908618) (lf 117653516173379) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 792729753094504590) (lf 882790748243132424) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 102762089264516544363790356) (lf 1044953870335934478) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986683961)) (node (node (lf 954846693886673028) (lf 8265096187314162008080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104703966975552176150) (lf 140747891458070) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761931) (lf 9076861016248450646038) (lf 761931) (lf 761931)) (lf 3522847)) (node (node (lf 828746454143238280) (lf 98967723868206) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750106329264) (lf 1062968269717995608) (lf 140750106329264) (lf 140750106329264)) (node (lf 106994141370981130044981282) (lf 9076770951952484466724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408215))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 90119) (lf 90119)) (node (lf 253979) (lf 117659421818926) (lf 253979) (lf 253979)) (node (lf 581699) (lf 135255500742774) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1108013062688784420) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 11678277678) (lf 84122371432583) (lf 84122371432583)) (node (lf 1333096278577676296) (lf 8264952087519248678956) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 44535388872717) (lf 1153052355618258952) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 9076861041537218084932) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973581) (lf 1135023667417153620) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 1062934733338279944) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1153051256509267982) (lf 117112149942421) (lf 117112149942421)) (lf 206716105588792)) (node (node (lf 17044108140563) (lf 95667712540696) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 828752501791981604) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 6789149506826970382372) (lf 1827037) (lf 1827037)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 1297089471254298640) (lf 13690847308) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 14295801989) (lf 9002650693891923230728) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 1153018272770555942) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 9297969756748374245422) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 6789149493632830849036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370608) (lf 1108013066178445400) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 5435957257) (lf 95667175669776) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 127553751842828) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 8707655917696434176020) (lf 65426915254343) (lf 65426915254343)) (lf 17248936159)) (node (node (lf 100615582834823) (lf 7527046284777389129752) (lf 100615582834823) (lf 100615582834823)) (node (lf 466997) (lf 936839992360697894) (lf 466997) (lf 466997)) (node (lf 8389369941) (lf 1044931881579446308) (lf 8389369941) (lf 8389369941)) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 774706002561171486) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077639) (lf 8707601867903835865096) (lf 15638077639) (lf 15638077639)) (node (lf 16040927463) (lf 1153051258119880742) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 878297596391964716) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884133) (lf 1008905279020580916) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465229) (lf 9076861010750892507148) (lf 5436465229) (lf 5436465229)) (lf 7852433461)) (node (node (lf 936845489248256140) (lf 6715389541134645952528) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337364) (lf 698140415546802196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 6789140491931134230550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3416479)) (node (node (lf 13745439023113) (lf 9298077831044803428376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007659) (lf 1107982275759226928) (lf 1007659) (lf 1007659)) (node (lf 15101321431) (lf 7674728330355460833316) (lf 15101321431) (lf 15101321431)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 107212048023568) (lf 4764917767) (lf 4764917767)) (node (lf 819750800901554310) (lf 819741998834958366) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882010476680) (lf 1153018270757289992) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1071986469458493610) (lf 9003074054247129382960) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81605370723245044590043142) (lf 1135014320561684532) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957880799342247591950) (lf 1135030259721961550) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309199059) (lf 9076536752677232869390) (lf 16309199059) (lf 16309199059)) (lf 7986798679)) (node (node (lf 46732801122309) (lf 7896026197850478526480) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424759972) (lf 747682760361295894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764505) (lf 1044931880639922198) (lf 119311441764505) (lf 119311441764505)) (lf 3244303)) (node (node (lf 48932092846089) (lf 123155906297886) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 127556637646918) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 7969930278730879074340) (lf 141302345441489) (lf 141302345441489)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 112162266251316) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 1108015261108060268) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 9076861023945032040484) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 12080144436) (lf 9731907717) (lf 9731907717)) (node (lf 3154485291) (lf 7822338316140471222316) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 9002677717688710758412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 9076861042636729712710) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 5829855753602429288464) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 140747891343368) (lf 3288719377) (lf 3288719377)) (node (lf 134704738771093) (lf 8707538824106122330132) (lf 134704738771093) (lf 134704738771093)) (lf 14020088513050675347548)) (node (node (lf 47830836371475) (lf 10201186328) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418967) (lf 972867689868099620) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 7969741127546529169444) (lf 1827027) (lf 1827027)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 138552156323916) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 7969660047360073564168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1044936279760240678) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652990688889487364) (lf 15033172035) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238059478307651596) (lf 8265060175009817395246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 7969786150348663422988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 1153051261475323992) (lf 1990771) (lf 1990771))) (node (node (lf 97316511015053) (lf 9664315408) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282405043) (lf 698140415144149006) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 9002839851673342902292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17181884638)) (node (node (lf 118208171532435) (lf 7895990173451506008088) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 1071947981182058534) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 9076590807967389319204) (lf 16980386013) (lf 16980386013)) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 9297933719155262193694) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995657) (lf 6789149491433807593480) (lf 15637995657) (lf 15637995657)) (node (lf 16577847527) (lf 8707691961886615994416) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401540) (lf 94568939372588) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 9298167918430513791028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465169) (lf 1153003977508569102) (lf 5436465169) (lf 5436465169)) (lf 139104664576181)) (node (node (lf 1543675923) (lf 8264916043329066860560) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 828747553519894548) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348821) (lf 7969732112650693017622) (lf 53332287348821) (lf 53332287348821)) (lf 3383707)) (node (node (lf 5972893719) (lf 1134990677303214104) (lf 5972893719) (lf 5972893719)) (node (lf 1548443) (lf 127555698122808) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 8781532974780047196196) (lf 14967038111) (lf 14967038111)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 1134996725959720976) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 963857187447881758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874766004360) (lf 8707691939896383438856) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 8389500973) (lf 1153055656837546032) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387271) (lf 954875276826345539) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524510351) (lf 698136016694919176) (lf 97318524510351) (lf 97318524510351)) (node (lf 8929188018558074372242) (lf 1044926382544830478) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880247)) (node (node (lf 117108257235091) (lf 7822338300747308433424) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 891797948437413910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272277) (lf 1153029266813255702) (lf 15101272277) (lf 15101272277)) (lf 3277077)) (node (node (lf 101715094462601) (lf 100067101294636) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 972891874627551259) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 9002947946860493013028) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 122056462254230) (lf 123157382692916) (lf 122056462254230) (lf 122056462254230)) (node (lf 11953940565911115702338) (lf 7674476113383164837896) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990851) (lf 1153055656032239652) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 13690830915) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 8265096202707324796972) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 6493992581253686394892) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 1071984268622544976) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 7526956208386795044880) (lf 44533509398543) (lf 44533509398543)) (node (lf 401453) (lf 738675560435449868) (lf 401453) (lf 401453)) (node (lf 8117540287063797563540) (lf 7231862348601457147924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 114852565098911132447113276)) (node (node (lf 84023517546404981246148614) (lf 138548666662936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107986675685277846) (lf 1098968479434702884) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1728667) (lf 9002758795676143108132) (lf 1728667) (lf 1728667)) (lf 3408175))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 16912449614) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 1153002877594271752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547845) (lf 1153035864956862502) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 16913031292) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 1135002771931119662) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 7674674273965792755724) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 140753462165614) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559503) (lf 138548129792016) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308953267) (lf 828747553117241358) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 1153040261795479572) (lf 135804250415303) (lf 135804250415303)) (lf 2105597)) (node (node (lf 6715326495144419672198) (lf 7896017195049270280216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 828759098861748272) (lf 516157) (lf 516157)) (node (lf 1135030266232471756) (lf 7674674287159932289060) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (node (lf 3691372583) (lf 9297942726354516951070) (lf 3691372583) (lf 3691372583)) (node (lf 15638143173) (lf 8707610875103090622472) (lf 15638143173) (lf 15638143173)) (node (lf 16577781927) (lf 9076734929752535203888) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863553039) (lf 1135001675037114412) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 8265105215404137693238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 7231862345302922264590) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 134705544077493)) (node (node (lf 12013707411) (lf 7822203192758487072784) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 127553751908372) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 9002749780780306956310) (lf 53332287348761) (lf 53332287348761)) (lf 3260681)) (node (node (lf 1677893641) (lf 94568603549726) (lf 1677893641) (lf 1677893641)) (node (lf 103366039781530) (lf 972885282054144068) (lf 103366039781530) (lf 103366039781530)) (node (lf 6510321745) (lf 7674737337554715590692) (lf 6510321745) (lf 6510321745)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 954852741401444376) (lf 13355835527) (lf 13355835527)) (node (lf 3825606695) (lf 9298113863140357341214) (lf 3825606695) (lf 3825606695)) (node (lf 15772262603) (lf 1153035862943596552) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 1071984267011932216) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6420178585566483398790) (lf 1135019264605519939) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971431) (lf 747682759421771784) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 8781478919489890746382) (lf 64327403610133) (lf 64327403610133)) (lf 1112522164304265398)) (node (node (lf 117110136316053) (lf 963849490866487312) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 1062934734277804054) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008925627905638552) (lf 1044953870872805398) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3440927)) (node (node (lf 119307280490633) (lf 117659287601196) (lf 119307280490633) (lf 119307280490633)) (node (lf 17248526513) (lf 1071971070926241872) (lf 17248526513) (lf 17248526513)) (node (lf 827427) (lf 8707836070477622345764) (lf 827427) (lf 827427)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 6509813785) (lf 116560447045686) (lf 6509813785) (lf 6509813785)) (node (lf 97926681115943859833552900) (lf 6124958618387998687240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1044931881713664038) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 1597518) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 810743595673223214) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 7969732107153134878732) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976881) (lf 9076861048134287851600) (lf 7449976881) (lf 7449976881))) (node (node (lf 3288473613) (lf 8264825971336519286800) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 882790748511567884) (lf 97318524526737) (lf 97318524526737)) (node (lf 9003002018649834291348) (lf 1044925283435839508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1153060608667254972)) (node (node (lf 118207768879251) (lf 711652309242986520) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 792724804284579878) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 7231916400593078714404) (lf 6510321749) (lf 6510321749)) (lf 3522863))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 6778363941) (lf 123159664394326) (lf 6778363941) (lf 6778363941)) (node (lf 14027382981) (lf 6493992579054663139336) (lf 14027382981) (lf 14027382981)) (node (lf 1892455) (lf 1062977066549215270) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 89620801503262) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 8264961099116549947444) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 8707836057283482812428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1108019665060905138) (lf 9076870070726705397868) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 114910844559497) (lf 711647911196475408) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638464533) (lf 127553751859214) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1153051256911921172) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 7896026205551489900678) (lf 8264961083723387158552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 972874286937866288) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 8781478931584518651940) (lf 6510338079) (lf 6510338079)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 774708755769425936) (lf 1543626759) (lf 1543626759)) (node (lf 56628540203047) (lf 7896017198347805163550) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335753) (lf 7969786148149640167432) (lf 14564335753) (lf 14564335753)) (node (lf 15906726059) (lf 1062977067220303920) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 954870335063883822) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060943) (lf 8265105227498765598796) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206673) (lf 1044925283033186318) (lf 15101206673) (lf 15101206673)) (lf 1103514964915290292)) (node (node (lf 7748434236364146507923) (lf 7822230214356251344912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 140747891441684) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288921) (lf 6789149499130388987926) (lf 6510288921) (lf 6510288921)) (lf 3260685)) (node (node (lf 48929945329673) (lf 112160789856286) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107757) (lf 1098986071620747332) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490641) (lf 8781541981979301953572) (lf 141302345490641) (lf 141302345490641)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288637449) (lf 783720898397323308) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 1099005861554978824) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 9076861034940148318264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206245908614) (lf 117660831105102) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071953480082866342) (lf 891797947497889800) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 102762974726248130400632852) (lf 1071984264193359886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852466233)) (node (node (lf 954862087250813074) (lf 9298113855443775946768) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 140747555692566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761883) (lf 1153051257046138902) (lf 761883) (lf 761883)) (lf 3244321)) (node (node (lf 972861642219094152) (lf 100067235512366) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17181409464) (lf 140751984877656) (lf 17181409464) (lf 17181409464)) (node (lf 1892581) (lf 1153040262869221412) (lf 1892581) (lf 1892581)) (lf 3424599))))) (node (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 1302683) (lf 123156980039726) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 17181769883) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 140753058955300) (lf 1925351) (lf 1925351))) (node (node (lf 9731907719) (lf 11677491246) (lf 9731907719) (lf 9731907719)) (node (lf 1333096279248781320) (lf 9297969755648862617644) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 59928820162573) (lf 6051171644292049518604) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 1153051260133146692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854093) (lf 1135024762163740739) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719405) (lf 1071941932593037320) (lf 3288719405) (lf 3288719405)) (node (lf 134705007239381) (lf 1153055654555844622) (lf 134705007239381) (lf 134705007239381)) (lf 206715971371064)) (node (node (lf 30238650343447) (lf 98966247473176) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 882795697320525860) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 7231871364596804927524) (lf 1810643) (lf 1810643)) (lf 3375401))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 158336117047312) (lf 116561923440716) (lf 158336117047312) (lf 158336117047312)) (node (lf 15369543813) (lf 5534689829625983565832) (lf 15369543813) (lf 15369543813)) (node (lf 15906709733) (lf 7231952430489609371686) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 14362894422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 7896026214343152943150) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1044926382410612748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260282928) (lf 140753059381336) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 44533509398537) (lf 98965710602256) (lf 44533509398537) (lf 44533509398537)) (node (lf 3691421747) (lf 1062934733606715404) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 9002803822876323872788) (lf 48934106488855) (lf 48934106488855)) (lf 16577847519)) (node (node (lf 118207768879239) (lf 7895981166252251250712) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 972868789379727398) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 8707655926492527198244) (lf 8389369933) (lf 8389369933)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 7822194193255813709854) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027382921) (lf 9002749773083725561864) (lf 14027382921) (lf 14027382921)) (node (lf 16577798375) (lf 1153052357631524902) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 810742501865848876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 7896161325630509187124) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523155985) (lf 1153051256375050252) (lf 44535523155985) (lf 44535523155985)) (lf 68727329300565)) (node (node (lf 936845489248256136) (lf 7527046280379342618640) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568007182266614972436) (lf 738675560972320788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 7231862349700968775702) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3449251)) (node (node (lf 48929945346069) (lf 954846689524039704) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124558540946620442) (lf 882806692436803640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 7969876235535350530084) (lf 1843423) (lf 1843423)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 954870333050617872) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 8264961087021922041886) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044949476048404616) (lf 7674674271766769500168) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1941613) (lf 9076861030542101807152) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 112161125417036) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169870) (lf 8265105231896812109908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 1153011674090078222) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 10182981044251920580612) (lf 8264961079325340647440) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 792718756635082774) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 9076590800270807924758) (lf 15101272279) (lf 15101272279)) (lf 3260687)) (node (node (lf 84122774184073) (lf 138549069316126) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091061) (lf 1062958374113345606) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005191888) (lf 1044949473765752868) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 2080563215) (lf 12080234548) (lf 2080563215) (lf 2080563215)) (node (lf 1663171) (lf 140753327317100) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1153051257985663012) (lf 1990891) (lf 1990891))) (node (node (lf 10268778629) (lf 13087703092) (lf 10268778629) (lf 10268778629)) (node (lf 3154468875) (lf 7896125292435443646508) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323595) (lf 6051207673089068548108) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 1044953874765119568) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361898505) (lf 6346364587667236257808) (lf 44531361898505) (lf 44531361898505)) (node (lf 401455) (lf 698136016963354636) (lf 401455) (lf 401455)) (node (lf 121510330671253) (lf 1153003977911222292) (lf 121510330671253) (lf 121510330671253)) (lf 14020088513050675347516)) (node (node (lf 47832447049751) (lf 116558433779736) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 127554355945508) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 1044926384021225508) (lf 1827019) (lf 1827019)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 14227767374) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1044916486537379848) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8707691956389057855526) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797105876965343236) (lf 15033983072) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90673421238059478307602444) (lf 954858784151945262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028331806791) (lf 1044931879968833548) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679251) (lf 1071986469256413292) (lf 7852679251) (lf 7852679251))) (node (node (lf 114908697059469) (lf 116557896908816) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170899) (lf 738675560569667598) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 9002947938064399990804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17181819102)) (node (node (lf 100615985488007) (lf 9297942723055982067736) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 1107976778201088038) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 1153018272636338212) (lf 14832804045) (lf 14832804045)) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682161262724) (lf 7527055295275178770462) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564335813) (lf 7674593206973476683784) (lf 14564335813) (lf 14564335813)) (node (lf 16040911047) (lf 9002839867066505691184) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 107213927071788) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 8265060179407863906358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223437) (lf 6125057700878335901710) (lf 6510223437) (lf 6510223437)) (lf 139104664461525)) (node (node (lf 3422740499) (lf 9297933711458680799248) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 882790749048438804) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401685) (lf 1044925283570057238) (lf 5973401685) (lf 5973401685)) (lf 3178761)) (node (node (lf 31337759301641) (lf 7896161310237346398232) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 1062950677531951160) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 9002893903664964468772) (lf 1826975) (lf 1826975)) (lf 3227975))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (node (lf 3288653861) (lf 1008893184392675358) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 9002839845076273135624) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1044949475107930168) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 954875284275494988) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 698139315229851656) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 1044931880103051278) (lf 1744981) (lf 1744981)) (lf 16577781975)) (node (node (lf 117110136283283) (lf 7896125277042280857616) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 936833944711200790) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 9002902903167637831702) (lf 123709622493337) (lf 123709622493337)) (lf 3162391)) (node (node (lf 119307280507017) (lf 112161729380396) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228243487) (lf 972891876976427088) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564909264) (lf 9076734923155465437220) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 122056462254222) (lf 138550545711156) (lf 122056462254222) (lf 122056462254222)) (node (lf 11953868503918561476612) (lf 1044912088490803208) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990819) (lf 6789194543922755797030) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 13691805772) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 8265105209906579554348) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 7231862344203410636812) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 1108013065641574480) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 684626313432203280) (lf 1140957193) (lf 1140957193)) (node (lf 3288702993) (lf 747682759690207244) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406036) (lf 7305649324896429572116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304224719085)) (node (node (lf 84023517546408279848181766) (lf 6346391613663047041048) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107986675685179542) (lf 1107975678689460260) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1663131) (lf 9076545771971115532324) (lf 1663131) (lf 1663131)) (lf 3440943))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 117661971955796) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 7969669054559328321544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1044953871946547238) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 774708756708950046) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 7896161322331974303790) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 1044936278015410188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 1108019664321953908) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316510998665) (lf 6346391609265000529936) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 882790748645785614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 140753058824212) (lf 119311441649815) (lf 119311441649815)) (lf 2105569)) (node (node (lf 7895918115861830975622) (lf 9297969744653746339864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 882802294390292528) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 7969822192339821985828) (lf 1826911) (lf 1826911)) (lf 3440955))) (node (node (node (lf 1543577607) (lf 9664225296) (lf 1543577607) (lf 1543577607)) (node (lf 3154436103) (lf 7527082316872943042590) (lf 3154436103) (lf 3154436103)) (node (lf 14564237449) (lf 9002758780282980319240) (lf 14564237449) (lf 14564237449)) (node (lf 15503777959) (lf 1044953872617635888) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750411) (lf 1135014320024813612) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433647) (lf 9298167919530025418806) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 7305649321597894688782) (lf 15101206733) (lf 15101206733)) (lf 1135041812513980628)) (node (node (lf 12013723795) (lf 7895990169053459496976) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 1062934734143586324) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401625) (lf 9076536757075279380502) (lf 5973401625) (lf 5973401625)) (lf 3326217)) (node (node (lf 3825410069) (lf 95668115193886) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 127556503429188) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 7969885242734605287460) (lf 6510288977) (lf 6510288977)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 954870333587488792) (lf 11208417415) (lf 11208417415)) (node (lf 3288653833) (lf 8265105202209998159902) (lf 3288653833) (lf 3288653833)) (node (lf 13758980235) (lf 1044953869933281288) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1099005864776204344) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 711647915559436422) (lf 1135019269370642508) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384971407) (lf 792718755695558664) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 8707800029585975410702) (lf 64327135043605) (lf 64327135043605)) (lf 7986913369)) (node (node (lf 117110136283269) (lf 1008885487811280912) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 1071941933532561430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1153040261929697302) (lf 778333) (lf 778333)) (lf 3473695)) (node (node (lf 119309428007061) (lf 123156845821996) (lf 119309428007061) (lf 119309428007061)) (node (lf 17248493745) (lf 1098992668690514000) (lf 17248493745) (lf 17248493745)) (node (lf 843811) (lf 8781623046772594769956) (lf 843811) (lf 843811)) (lf 3424597)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 6509813777) (lf 117659958689846) (lf 6509813777) (lf 6509813777)) (node (lf 14295867589) (lf 6493893499862860808200) (lf 14295867589) (lf 14295867589)) (node (lf 7315693637) (lf 8707655927592038826022) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 14228414548) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 7822230230848925761582) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1044925282898968588) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449747505) (lf 1153051260938453072) (lf 7449747505) (lf 7449747505))) (node (node (lf 5435957261) (lf 9297843639466133225488) (lf 5435957261) (lf 5435957261)) (node (lf 11879702673) (lf 891797947766325260) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 8707601874500905631764) (lf 1761367) (lf 1761367)) (lf 1139544861982818492)) (node (node (lf 87421443301511) (lf 7895918115857467949080) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655833) (lf 828753601303609382) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 7305703376888051138596) (lf 6510321741) (lf 6510321741)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 138552827412566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995717) (lf 7674584199774221926408) (lf 15637995717) (lf 15637995717)) (node (lf 7449927751) (lf 1099005863568244774) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552868493) (lf 107212987547678) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 9297978767246163886132) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 1099005861823414284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 1153052362329145452) (lf 2007157) (lf 2007157))) (node (node (lf 792713258540826760) (lf 7895918111459421437968) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864357) (lf 1062934733740933134) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 1153055654958497812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 9297978751853001097240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516123) (lf 127555161251888) (lf 516123) (lf 516123)) (node (lf 6376054863) (lf 9002839860469435924516) (lf 6376054863) (lf 6376054863)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 810737552788455440) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 8264952079822667284510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077577) (lf 1044931879700398088) (lf 15638077577) (lf 15638077577)) (node (lf 16040943819) (lf 1071984266475061296) (lf 16040943819) (lf 16040943819))) (node (node (lf 81604190059559036492267526) (lf 1008901984982138926) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 9298167931624653324364) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734800) (lf 8707601871202370748430) (lf 123159329734800) (lf 123159329734800)) (lf 9298262528114529304756)) (node (node (lf 1220629) (lf 8264952072126085890064) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 738672804676984854) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438565912) (lf 1044926383081701398) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326221)) (node (node (lf 3825410057) (lf 10603839518) (lf 3825410057) (lf 3825410057)) (node (lf 1548469) (lf 936857584546742342) (lf 1548469) (lf 1548469)) (node (lf 123709890961617) (lf 9002902910864219226148) (lf 123709890961617) (lf 123709890961617)) (lf 3490125))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 3825508361) (lf 7822203208151649861676) (lf 3825508361) (lf 3825508361)) (node (lf 44535388921925) (lf 140753058725896) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497500845) (lf 1153051259327840312) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 123156241842254) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071953480082866318) (lf 936833943771676680) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 134704738771155) (lf 1099005861957632014) (lf 134704738771155) (lf 134704738771155)) (lf 206716105818200)) (node (node (lf 954862087049461892) (lf 9298167898639304491024) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 747687708499165220) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 9003083047152732979222) (lf 778267) (lf 778267)) (lf 3277089)) (node (node (lf 972878684850667668) (lf 112161863598126) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17181409456) (lf 129757942603884) (lf 17181409456) (lf 17181409456)) (node (lf 1925349) (lf 1062977066414997540) (lf 1925349) (lf 1925349)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p30320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ef678283d50d720cda7ddc6b10db93bee1038efb0b3109b632a826c9f731cdc2f74fb781f20a5404e82d29f6b102c2d485ab08593dbe1f083fe8be33dbc7da45ef8be216142f747ab90761eaa7dac9931f67086c4f24fb18b9217a27d7c09d01893eb610580c49f57027407b4fa9846a0a540134fa785ae1a627d2c0190c313e8e3218f9b880a10d276bc40500ce10da738c32d07a9258637c86f71ce1257611986510c312126328806d04d120e6034814490530b644a947f78fee2584360895c8fef1b0c362897c8fdb21143a847818e4a16623a3ccab0fd91d163e586b390861d3a281c017003a03da250c29305f5127e41d87f685831c2476b423f8c5e1c5c3418685047e1c84281849f0e2e18bc160841f0dc10b0631784a107ca0f4c31782c107f20afc1648b8e89430f4c16082c9180a2f3437d8bf908ae09fc58142c98c8a1962160c3e106b60fdc165423f8c5e1c5c34186850d7e199c34686b305921c3c11f830505820acc1ea86b50db20cb439b854b09421a944148747107214361d0870689431a944138745109228847c38a22847f18bc38b868305921c3c35986850d7e199c25083cb079e0a4c15b86990c12191432886d70db214347cd8362845308a43c0823e9f4321343818f9d8e8e20e27cdc39b0a961cdc1d58f9d1f363e7e4248745106e1c1a7ceca0714420c3c12a8e1c9f373e1c5048a3509920c3c7294f878b421c3220cc403083110c620284309957210c3e5470f8b16165c25244a1859218bc38b8685094218bc16283d50d6a0d4436c44a187c20b2a249c7090e1d10ee08b8125024632aa164c7250d6618bc38b86830d0a02fc16180c1058e124c05c84a105720b2421d85991f0e13fc36b443b841210ec30486150c2e009c32c8f9d00da01a47cd4f9d9f3a01ec2334f9d88ce01d47cdc2fb0d311c36384870c9f332d540ea81c3160601ac5b94f979f222bc40e18aee9f2307540e48b4488770f4436b86d90a1a0d8c1d883ab0412081c7c8843b0c16183434b86450c9e009c07d8f9700d6119a7cbcbbf17e22d545d48b73167a04a40e182d9122110ee32c8f970c32006404984670ac610ea7cbc01b081a024c2334f918466194430c801b04d53e2e1a683d48d6718bc38b86830d0a1c943598209079a162c2ca85970bd2129416180c107f23e2c36c86e10c1214540bc81f30cb211b27c5c3cd07f216542c58f0706ba145436b86090cb2162c2ca851517f22fc42eb8bd71f262d52359c7250c5e1c5c34286831f160b0c24984a105720b242cc83d50d660fe41a686d89f1718bc38b86830d0a3e2c30486b51f213e562ac855d131d3e4e0ec84f313a13e461f08f8f8d323e3614983d49f171c5c31786d70db216bc1f284a50b2614541ae835307f23e2615983d48a071c5c3178491093a1c942cc86b30a061b5a7c3c6b30b313e1614980a101e93e0e369871a9f03054c0bd40cd8b9e1cba064c0c9001a03327bfc5af083e12927bec5cb0de61cb27bdc3dd0ce61c4a10ac20704293de62e387370e5a19341f185ad0e3a196c0c04f738b8e3dca7bbc29306360bfa7bac5a70cd63b5a7b9c7370e5d3dc63fe87749edf088410f89809edb16cc38e41818e361c74358862f0c3105f60be800f03013dae11880410c6e0d6c127473f80121cfc39e453b8a7616627b3c0791ecd3da618d8f089ecf103429e865308753d7629e8f5c9ecb201c3aa4f6384660e141354f618a1a15d27afc2330c9609a27aec38f1e993d6e31486589eb31ac41c486f4866b0cd41ea4f578b5e12a274bc32d07253a3e7378e8f0df63a5a7aac15303753d4e2058231009e009a7a8c4e30b313d3e422876a96832d042cc4f4d8d621bd27a5c15507a9029e10580a69e930bac1ea48079046201a7a3c64f0cae0bf23bbc7490eed3d1613686510caa1cc27a1c65504d53d06119826c9e7f054c0da4f3d89ae17a23f0c7e110a6205279dc16d02e6009a79cc6b90de93cde30786d89e6b16bc28a4f338ca63cc6206843a9e5f103432b843a9e5b16ac26b84a49e57199c1544f298f861d6e418875a9e4f214c3f04f2590461db23d2c6b10dad1d2e3a587a49e4721143e047f98cae09aa3f3c8530ff11d263a487e69e430aa440b878f90961e3a78fced3102d1ffe40f87fe8ffb1d1c3fe4f1d8ffe207c3d747818f8e204c3c04f1b87c23c0a402c7c1108a201278cc207041603da78bc6c307b61c4278ac23b1b493c4e32d86849e231e8441d884c9e1f1d1c3d583789e1b0a4c17e4f0b909219b43a288270d5520ae3a4882a9e130f841fc4f0787623b32782c235046e0f52781c29305a13c0603880f68e9b1d343d383789dff1b8c34687309dfb03cc10b4efb82b208523cfc84b0f3d3be620784110b313bde27085309deb030412082d29de70d247754ef19daa1aaa777c66d05593bb61968eeb85260f941ea4ee98e120f7433686a7104a209c3a687450fc2212438985771d9d3b9e19383789dcb05d410140fd840e068410a40fb81f6005407e479d8e961e72771c1a504011e6641687989dc30b9c76fc8250f27214c3c94edd82a6009a76dc207042d3b6627185169daf1a9c3898ed5904e3b4e42588489da301a407b477390a61dca3bcc81f0ef13b3e2bd84bc9d9b0f7c1fc4ecb87ca0b32764c60f0c0e081c10a81a303421bd2763c47509453b1633283d30b31) (ReplayFast.packedGroup 6 0x85a393c2330ff11b8601480430a8e371228ec03f0125146628c85870a390a1618a8f69134d085e6ea8435187e379c82c828503821c9c6a590131b16118422c8de51b8a085c049803f03b2346210bc64300ce0704202808d03b234640a98167086e1f3442287c1042e326c01b85471bda0d74370421780ce2e2c09b812b1b42336416c8783042e06d2393c461039a3792142cde7086a30fc82c8dd508c211646f28dc50e4e053c0f68093001e00fc68c84f31232059c48d8fe909c618a428a8585204214fa0b3c51f0a4a3fe40dd414f9bca10d461f8dd5080a352c0328527029e190c21b87cd108a1dac0b38093005200fc1428d1882cf149c2028065086e1f34422876b03e634640a6803902cd053e6ea8de51a96149c0328de7086a30fc2028d8b029e08cc325826b03e60dbc1c38d191bde05347f747279bce10d461f8dd520b211646e284611bca02443e38c9b006e1f2c8098d8b0c861db46d0813120ce37ac32286590bfe18a46f685471f4e1c9a3b6d0131b16190c0338c9b006e1014182814520d20ecc19c876d06ba408c6f684372006151a3b6c64300ce326c01b84051a3213cc0b489890eda095441189850fa203bc21b851f037141a603383890f0637bc16d90091bd61f3442287c10a8e37b4800c62905911f2e6f38435187e375482c84591b8a1f1c64d8037011a02442308de5080a352c0328527029e190c21b87cd0fa2211441187c10ed61dc42a38ded068e34641ae83b306de1e8e0ca814b02f10d1e01b8285829a059e2798166829f37546f28d4b0a4e01946f38435073610146c582330c9609ac1b783871bde15147f687d1050a1bdc411878d1bda1dc441681950f46053c0a683471a320d744da47c79baa416404884591b8a11846f28b8b026e04ac6d08cd900c241a46c5864305b21d946a587270f060ecc19c87c71a32054c79f82178376173410b47c780c2101401c84f30a8e37b43e384370f9a21143b581688f8f147c2928def0c8e3d323c1c64304560dbc1c4825f1bde1e1480090088e4f190c1158cd900c210145c587c70f7e204c42187830f96097c7d1843720120dbc25a851f1bde37ac0dc8727042d1d9603084050a4e083c21b8ff10f9e001c418876501bd41a666c8de51baa2e2c119864b1ec609ac6a583870a4e083c2a28213133d419e03381370262326c66c8097096a0b7c832cf9b20c7038c830cfe50f9d416682c8db4a0bf196482ec5ff0d3140be81786f4a0b70b5c191505988c2379437d86fd1bde37b482bc6471eb541561e582fa8fa7210c3b744359bce1f4c21a50538a720e240dc505185da0f52827c35706960f5281fc35d02f91f4e81f87d2a09b0fc41ea504b8d720f52824c6590c561192823c2ef1ebd4116305860d004d410e1c083d4a07f40fc7af82ef02163362820c539037540fe0918da0a07b172c39744359bce10d481c87d2a0770bb415980a1053940e630d9014a06f016c804502d8c36196221ac4351bcd406e0e88057206d40660e88641205920ce32486588fa7362c13b8da104f23ffc6da46e98c8210147f6852b0fa61ba440988329f77189c8104435886a192480d8de51f7640646f74fbb887e37140188de52072362c02c82791b6a3eec3e088450ea2078404150398c9208cc1358de5070e0e3c6da8d4b03ca015c80a862b0c5237146f69037806240d62a387ed8fda020a80dc449086b375421a8db52036362c13b90339ffe3682816c05b080a149c21b87cb0fa2210c411874f0ee240b2818c09d025a03e2817c6010cb1406e02d84050466192c7b1826b1a960dbc1c38def1fda14ac3e587d11086208c3a78771203637940e8902d8106000c0ca501b80b640340e48082886b375402d840504f20a046c58da10466192c134900720360bbc16b8deb19b218fc21a87cb0f9e210c418874f0eca038c00081df010540ae3138658a053196c3435027870e09aa812c65b0d31408e28f85271a963d560f48f54a043191c32c501f8c4e40527ddc4030062106c2a384f31f7637b41ae8d18a0331bdc80c47ed8fda1f0280ec0310a8d3eee018841b0a8e13bc6f686291f75406e80382ef1bd612d466c50199eb637b280bc629202b192c32c50138c963d8a808c23304d54036018900ca01f173c396500d88aa3712805cdeb0e4237c2804c4050c82149421b500785e23d7a802c5cf0429400e79187cca0031eec3ea4fff87ee37c27fec6f50c9a3dca7fdc58f09453fe61c48dee9fef1a1430786d68a8f100c31184f1083515162a2858d0a8d3fd62b28ff389c6150a7f7cfed1fde06527f8c405086e064c7f7c36d0fa13fb6320852b086d3efe01e812b1f7d3fae02e820f03253fa627185189fcf1b5c198868a9fcb20c43b24fe3801e002c0da4fe1801606da1b6c8230ee10da61b683c906d13f7e2d485c50bd11fe603d87f8837b161439641b9837a005c0dc4fdd8462011c12446e182a605e236dc5a90ada17a2345c6e10c021b6a344c68b0bfe1a227edc5eb08ba17b27ecc4d70b5612b27ebc7090b4e02ac7bd8673055a3f564278791905a1e427e9c28d05cd3f4631c82508a0b14142cc4fcf899a3ba618b8ee89f9b02740614fcb8d621b627e4c6b10c6a1b627e3cfb51f8d0e0e1c183d49f8f171c2f44fc582a606da7e1c7db10961f8a56cc4cd09a6134456c4fc18c623c4a7dfc09d018d)) (q (ReplayFast.packedGroup 6 0x17242aa89768ebf1354057875f0fe1002601b800909de13cc68e803f1f0100262018109012e121400487bf082d1dbe3278f3080131db400480e102961dba83fc5a90a2941f62ae8553123541ee3908da8831b063439f4ce78e42339a83cc7211ab1378e2e78eda9bbb37846f18ddca0ef3d9c7eb5075882e106c23e84830c3637fc1619028a0e716ac25140c788fa120c06382c31be941c62598f310c9e38026f1c7211bc541be311841aa0db368c2948daca0d7163c2f650698c8637623b4c7690fe126766eb9019039a272c80d899c9aab18ac3148d471aaa419e01c8546a0b314ac6fd50539a9a14946ab5049842624f26e2cdc51b7117d62fa8418a08f4184070503b8be61062819c5af0a2a164c252502f8b1e17a2813c06d10a5408e29385291bc1406e2e4821885eb32746a6809705e940662eb8dd6a02712cc2588ddc9faf3f5c6dc500d88ee029a5c4cb890b31402e1078d4e9fff083c6a04ff99b1236cc13a8d9e9fef324c2428d869fe31a846dd4fed8d3e38027ebc6fb1c093ece3508dfe9ef7326c6724de59bca368a7bccda30d4237d27bacfc51e8b172476d4f178d42376a777c113023e321a6f5c4b1095e33826f2c5251b5937166d282751b1d214e178884b8ca209a2422c36f0371210e089812919a120ee03b8dea906301947f8482d8e123dd21a3c1d9068d1ba603286e890470f747eb423f8cb608fa410c2331e89207e1ee8eee903b00f46f2481380d23712408c4051fd9203e1108fb2901b1c247bd480b9ef23dca38ac7090e2910562018414882f100c20b441d88061072108c2050421097e115825e886f101421b47bd8e123c5a388c7090e2110ce20284328e271c2438947b18f7a1ec23bdc7bd0ef51ee640f87b88fd3207c40e47df903e1fa23ddc81f0fbd1d0e3dd87428ed31eec3b4475f8f761d7a3abc7bb0ead1d0640987408fbb20b43ee478d905a1e323d0c83b0f411e2e41d878a8f6f212c3db473b90961cea3edc84b0fb51f5e42987d68f4f214c3d3477f90461dfa239c83108e51fbe41887ee8efb20c43be4759908a1d62004c843001117ee41085fa8b0720342c14809901e160a3ebc8090b051ee640885828f6f202c2c144738fae11ca1e3c7b7078d1ed63dc83c68e771ed41e340098e7600223a0c74100111d0e3a180089fdf1c5c3178ff69fd3183c34240678c86019c2588f9a8dc301843704fdf8ac23f7a7e8c2311fa13e8e0338fa29ec701dc7b1415d8412057214ec235053909a6119826884cf08cc133447b881e11ea128c23104a1093e118824e849708c4125424d84620932132c23304c910b6205842c866f08dc19b44ed882213b2124c2310491086610382188427081c1094c9b80ee326a7d3c0772025269e11a89a69e8701cc8234df180c2019c6674def87be0eca6f6c0270c1609a26f5c233037203bc1324de989c614fa6f3c199004d379609b80929bab039c01342d5841a0392167c2cf07960b523b8c77110461d9a6e2c1310125212632d868285eb083c070426b80da08cc424865105ea09aa6dac06d0ec11e163dd87849b43161c29f426b84d6362e1bf83d49a9704c407b4d198c9a196c30c4cd98126003407c4c9b84660e3c7a14c3f84660e1c32a8266971708cc135826906fe3d223b0c2330ec11fd642587f48ff310143fc450f80f63cba282c50f0a09106e201841a934f197481d49198c9a4092136c07704660e3c13647cb84661f2a3fcc527086d1f2e1c287f88f8f01d479847618caa409a359c6b30ec11ece0a681c703291e0e28085988edf08340db476d90861d8210bc1f120a5064e2e385ec800f001c0c8416790a61ecc1e3414f9bce053c0c9807519b201bc61f80791a9619242248de50cb2042c0b34193829e379c6ea821703263ffc0368d8b00d233646d082d90c8601ac6a5811108c237943b2c1cd0ec9064e6f38193029d1dae30386588327064c6c58217206609dc61f434b8c8e40ba0c9cc3f042e014c03b80730ed601dc6a5876f1bca01cc66c82170c96375402980190216149c0e88b8b0eda064c0008d190f060ecc133834b06ae0b5c1ea82f51bd61f0625a90630dc11e0e1b78387203237ba3b7c0771a96072410b900d00e6336403b8d4b0c963754029801902161db62028b8b01061d5c3dd87d51fda1b846f78deb070e0ecc13383df05ea0f541a583311a321bd428f81928ed733646a5864b187e37543b59048832700b40a6819301051dae0e0864b201a07dc68c810b029a020c0c9851f0a5637bc1c3902e842f41646da8c3f042e375461f876b0c9641223b5cdb50ed601dc10b476b9b6a09e46c58db51a96073c806840500a601cc66c810b01061d5c3dd87d51fda1b848058dee8e7b189c81446e18c7e12d47cd41938e9e210c3b787570f761f543a888450e7a101421b8193086617dc06c8008886b183c34c421784f2362a0b3c62b0c52371480d8dec829f379c21a8c3f089a085c0808435187e379c6ea840520b21dac23080931bca11640078029007e00f46e28d19193613cc0a7901302ce362c0338643086e1f3442287c10dc2105c20d8ded08fa122430d8de90cb2181c34187171be1053e21a8c3f1bce085c82c81010ed6024c01f8d1908b237142308de51a96071c0a7476b9bce10d461f821720b204040e081ed03f211640a78dc4842f10d461f8de7089a) (ReplayFast.packedGroup 6 0x19c3e78fe512ca053c03387cd1e4612c4240477d829e044c6a490191bae345c6e1820f09e600e48249013191e376c24184170f861df41124371844e07cc0f681c1029e2d8c418837096c7089c0fc8df3044e07b483b909e844f053c004811301223714230844d08b23fe4258822716c6175c6d182751b6d2d8e0a7909d12ea120c5b182750d3e36ec6de8c8f8c4e0b225b1cde516bf3eec6d349659b46353416c891b841e0392113cd9d04ea36c2004c009044e1fc666d875f88c23372113c009199e053c2eb822719ae37c417a8cd30ebe1fc46658527039a26423f8c5d700d620746438eef19ba116466a8485213a37ac164862919c61bdc6738ce48ebf190c0e081ed03e6332c6648527086e1f44403855f09e6335422c8cdc85eb1bf437d8cdd19c6415c6724227889a3372004c14f001211341138d89096211646c384611b1a044c2eb82f5026e3fdc6498097006e1d7a17ac7f1029e002423082271b1a044c2268d8909620bd484a47f1829e002423082271b1a044c2268d8909620244290c9750a4e14946a08d9703da191c6c286fd1eb63652240c9750a4e414c68486471aaa1962113c05f00121164230814f193212c403387cd0f9e3c8c3ac8fe5044e12046e381131a3604dc64e8097006e424a240c14f1932002422c8481026e175c08080670f9e3f94258909d08fa148424284831942189c32c86070a470c84343452180be325c04b848701c6372c16f862705923732240c227029e3264258800908b2113417a85210226053c17a845900fe120448d4521829e019c3e787ef096225946e742f580d61fc440e8eee844f053c64c80670f9e3f943e687591e4612c402f800908b21184048808f044e371c08990991a9a0bd410780e501c20b7c04a80011bee031c8464227812207040a78c9900ce1f441b684b10012116403f822703da07cc647811309030e6c18290a9029e4274240847f05121e1c4ba85270a4614845af8b630fad323e6a38d150a4e05347f542278122053c64c80670f9e1fbc258800908b211346e7822712cb323c089814f096237444b290911a8925960a780670faa1e1432184b100be42a484e84830742097c16b82df0646355c16189651c1e1c847044c8f829e3bbc6474227829e024422c8dcf0382079c113814f0226053c03387cd1e4612c46e88ddd1a26370427980390c8e40b420d4ddd829e12c46e88ddd0742258a6eec0670faa1e1432184b100be0dbc12f82d705be0c8c1f082c307fa175c84e84831c121c847064dd18a4a25d26e7cdb10dfa1bec6e790571ba1089e03387cf0efa3bbc2eb82269933017c0048459089a11840a78dd71b86044c6ee8de1010e04dc64c8097006e12148448fff1a92267410790130c8a0b2430d85ff08321a643df82d70eda037a7ffcde31f89378608990191bae423c8434ddd889a11846eb8de11b66053c089809103da352410790490966404c16486291bbe1bdc6ee4de18dfa1bec6ef90571bc1355e83c8d568ed301bc8384009829e00243b490a51ffe363c030814f0962019c3e687cf1e463f946f984571b92402c08980e501c2428c16b82df000204dc7009075210a13bc6ff85750906174484e4fff896202441b88fff20d10dc604881c100c212c403387d106da429c0fa81f91a9e402c68e8db9029a0dc40c850a79a9a044c1079048a14b002480d476980121da4853901b9be6112c6ec476983de37ca004d01b213e002483b8d8f029e152c209846300de2074777907100be1da283bc14f0a96104c231806f20e202440a7900b20d3044c82440098a96406c84f841308c601bc0a7906920e2363c02f822b103a0022834c54b2036427c209846303da41da80dc14f09624294834901b1a8242b629390ab839a272280dc061029e12c403387cf1fca406c08081372147402c64f809701c1406e0a784b1022642a46a7900b039a406a834c14f096202448348d4102264242834c1c1029e20c40f990a2906310bc8348d4f20163474293814d106142a62a98974a14b4294853cd8f029e01ac40e8eef00c212c4202822b00ce1f3c3ea8fe5006542960a781ed1b1e428e7eb8061085e41a403387d50f0a36e41d08e0704be1c8416f8e00a14311046ec509f9bb211046e4509d9f461d1c26a5095a122350282dc4f3082d346e0898d1b001601ac6a682f5041e0384000905a9a3720740498c9d007e425468d509b89de05ea7bacf751395426608981e71a3600e484a8c9d20b737f484b8483018e37d404a82c320b6038a84bc419082e187c31184ef1bea37e41618feea12b00e40898097212712140574c8f991e42462938974991f323c2eb848509a9246e8488d47039a149c48d509180d61fc2847d08f1039421e64c8485012e04246eb90192112421c01f8093211f01ac6a481cd041e406a843cc990212025c2429089006e017c843901303ce3524107908d0f7e1f0c3b6875b01be02c416b829f0645423620c908b8c360b224b2c39720462592844cc99006e345c27980af1e52105a843cc99012e04243af508585860c8a568ca6d030e2b42019c06b103a327c04b80e1041a06dc7e2814b1a3a00cc3a1501b923a406c486499d8a96053c6a4820f133941e683c8d52a1070e040dd4769993e402c04b84850bae03843b484d4a1030d7428940098012327a3f8c093001e06dc76d8975122e))) (q (q (ReplayFast.packedGroup 6 0x1a40068029008200fc7068d3b0c4a3ac4230844d08be3aac7468e9d09e6106c3df8cab1f4612bc07c82f31d7917d67a18eb08a2314447068eb100d204c4020809308261184226845f0c5a3aac7468e9d049a093c15e8339198a0bd424285f51a76079c6bd8545023e149c4b745f5806e070427982d502d305a43e2451184e23ac47a18e4282d33c940b444eb807213cc20b841b08fa18947df82bd1c1912b60348092894f0af4061448185e603e21abc7a906f10bd6253858909590b5601c905a85730be43288f40850b054c6ea8fc484d70be44254227a0a6149c82c405f89d61ae40ae40098a121e0a000c00900da000402f8f2f19ad017e02f80010012053c113875f19b609ac6f582851996149c42185d715c60bd42f783f719a50a160f682f519a509ae8138842844f017c0808001001201b40a780930052010c01e803f19aa321c6648485024233444298ce11bd618fc66e846119b613cc20b87bf195610c40e985251ef6332a0e9c0650ff1017e0008009029e017c66b82270572332c03282d519b6149c0e98db519ca20443e8836d04d637ac855426b965e01b4328826b20220dbc3d98cc9007e0d5c0e687a283a7000402f8cd70572332c16a8cdb0a4e053c004822719a6074c1428deb13910a160368651204e09a41428cd085ab00043af42b9800200243f88c9b19ca33747d386fb19a5089e00087f10002089c665809100be335c004806d029e149c4ba8deb0ca2409c8088cd1062a252c1f0829b875e0fe2113c001001207bc0f68c9b19b6334c37d8ce4813f0ae432e809e844b11f434141f580c21b8416e9062832f15742a989c882970cb41b140e58caa09a2063c51106c9000e14d8618800300240008db5044e01840a784b100da044c00184610c963e9c134821305ae039480380c702961f3c7cd84330dca414c2938dfa829701b4325826905ae3e9c0898fe5108903960a784b1029637ec0198d4c8007000400181f9001236d40a7822700da38140898061096219047cd87cf1fca039410980331a9d03961c2826503720b5c16a40038006053c0048001171e039413583f31c0d03967f68da48007000400183f71bf900ce107852b14d9000e0048001029e044c6da8e05044e01840a784b1080a402429287cf0faa25d447c8fe5012204dc01990a28003053c113800900da000c230864b08b209a480882d706de00040fa86e3193603943468c8f1ef2044c258848100c2078c6ab820f0a4e097c3b88196829740ac0a541f58012089c001846108b20004325814f03ea323c7bc8c8f044a12067f88d9a844b1bf437d8f5b1c2507d600482270006118422c800100da192c13480e585fe0f2c1fc400180da192c13482d7029e044c429902b01ca326c000814b822612c40a587cf1fca097c6a9869b1aa1052e03086e10866149c6a940e58c9640ac036885301ca36f434d8dba81cb03946fd86fd202e384a072c6fb000337f40008dc68007053c089822700c212c4004806d044a115c2fa8db91b9236942408e050caa326c13490111a9e402c16b836f039603943b187671fca3c8c1b687cf03223e6c0a58003029a17cc68e841b007e07d484d44818902053a2fac00900da089c1128457029e044c03084b1080a214c6dc8dc91c021b843e687cf0faa3c8c7f285f50752245c0f7900b209108960a78113096237cc7eb85d70caa326c13482d7044a36e2240c6f90901031e0308dad1a86097c8308810812b1d1c7cd400180da192c13482d700c212c4182877d0dc21f343e78f231fca038c04a8001012e327401e8137018e425a112cd4f2016072c112825e8beb024409b90a3193e00cc01b84850be91df66d188531bed14863038682844f1484113409f813e0a72290c00900be3764325877d0a421e146d945219f4e36d4290477d8012017c6ec864b08b2152c0e080910efa1e1637e8f5b1bbd1df66d98fa703e61df2290cd490426083c0e69023133d097e02e891a844f089c6ec84611bad089e225844d1be5017e004806d1e5d00260a7805f00123344350869f19ba337c6478ce080bf002402f8d831b1e053c350869f1b22323c6c9405f829e0024089805f044e148423084591062018403387d50f0a190c16c84b10f9e3f9412f884581ca1a8434f8845041e323c6a84845841e354a418c0670faa1e143e78fe5022612c46d18d9d0bae42742418da7106242b46a148318c86018412f82d705be36a43b4c6452049148602f814f00ce1f543c287cf1fca190c08980610962089c29082d901ca097c80545218012369212fc25f01c90dc630f8097006e0a940588f290831017e02f8d89089a363a02fc2270012053c02f8461089a375c6cf83710a4226721b8c009044e017c230844d1b3e375c22c806b06e207647ff8d1686e3053c1b88521a026323c78b4371829e40647ba8dc31bae053c80c8d1709e6272c4e385a90db6163428a405fa036017c0a780090226152c1b890a108c61da42eb8da51a9e402c16c81cd01ca08963b3877f04490dc61b88dd9029e002411387690bae369429081b91db617245718557139514860a783891c0a1bdc240ce031c0e3ecc11f8fec84bf0834422825e86e300246e242278122053c089822706e211842268d8d1b1212c429043719b1e089e0a78009022602440e0805f044e07e40f681f306e2113422c877d0962) (ReplayFast.packedGroup 6 0x1fc63fd852c8f47198414e45f7800e0bc4328905d1d620b24003418d9f3610cc07085f703191e1630785ff0db90536177814c86c3012c1b085f48ecf0d6c1274497892e3eba3a2c62d0d670d6412746658c4a1062288c62d0cb10db623a8664832b0cb41ca414d826a0c8a003cebd00ba3204606800700163ac40a68cc5008e3834139827d04fe390c7338e7d0c960fc45c5414d9d6200a4005805d19020db47338277050209f408c8e431cfa38343258fa7009e012c8088d7b1d0a34ec1b78057038a053404187510e9e3c8c3e981950a223a742228e8d0a4e116c755451180ba320432e87451d190db675880290016003402e8c8106da390c13982791c1a39f4027804b1d0a34ec2888e8d0ece1acc74e81d50cb91ace1b68e430c5a1444746805d1902016422d8eab03ba1acc0418d030ea204d479185471d820d6c07c831b04951d9e02e81171901144602e8c810ece046c28847678f0a017464080590ece020a3c2c05d190207742248eaa8ecf1d447918745888a3a74224848505aa3aaa1b6c05d19023d0c7af8d0305ae015404b81030f823a341b680830e9e1db43d1436d80ba32043b3805d19023e9c2248e7d03ca3aaa003cebd000e331402e8c810e8a3ac41b68e0d04e609fc7218e7d1f4e1d9e0e48d7a86db01746408c0d0c5a093c12683e50ece35ec1b68e4304f209dc73e8e6705621e121b6c07706d91e16606875c8ecf017464081cf038a39f41ac8d3a8e8b0174640802b0ece3a343a28d0300aa040c04187510e9e1d643b68eb100ba3204081809700aa1e1470682731c8601ec7af82d70f47038c25985108f0b0174640802b0c5a093414f80b1087e3a1424285108eff195c134476780ba32043598d030e8b3ac402e8c81181a1d147338f431c8609cc13c8e0d1cfa18b4127824d05770aec158875d86920f523a2c05d1902303413b827d1c863834039836c8d6700ac08186f88cbb18fc02d802b095e046c32e8f9a800f017464087451c1a09cc721827d1cce3ac413f8e7d005e001a12fc6b30105001e02e8c811e86340c02a8fa71af6192c75e810b0392083c3ae82d704be40441b780070ecb1d3c041475d9f4e35ec02e8c8103923d0c681810b1ebe01ec7468d0300ba320437cc0550df1097e75e8f431a0601ec74684b50c7e01746408fa71af60b5c3ae8e9d021e1b843e78fe504bd1d7602e8c8108b63aac08587648e8b017464087451c8609dc7338eb1057a018a3a2ceb10c5a405237cc6e10cbb1d14041405d8cba0172372c49f0b0517d631b824e80bb017475844eb8b0a150a02ec44d00b9088e0ba8ed880cf06740ae40638c5a093202ec6f909d6018c043805d1c1a01040338e67181a1304231836d0c5a390c127822304ea39f2111c4eb1d0a018c048805d1c1a3aac7b583591d8234ec28c84f703b2263a02ec4eb00b901961078097054200d4056875d0efe088a02eceb108be01946bd8eab1d0a07340338e6704de390c0368eb10c9640441b7826905ae09ec73e803b0c4a018c74e805d1a0604ac04886e480bb3aac0e680630202083c00387bf0bea106c2a38d3b09de3b040f9903e800f01743b687d3000e037a3afc58d0bd11b962608e850472399c66282cf05ea0a8424289a480cb019c0328e668a23111474e40638a22018a2fac4f30835144603580671cce30340328e0d00821df473e82750a210196137827b1d62390c7d38e7c80c71e140318eab1d6235ec681845f0bea3a72031c6e5198a00f46bd8eab00ce399c034809300ca390c031875f1d1a149c32184370f9a3c8c13a8e7d03e634ec1378e0d1d623dac22c8ec120ce3a12032c78500d209ac75e86e5198a00f46bd8eab181a0194293863f086e1f347918eb108b20db47428e0d0c4a00ec20c847d1f5d1b963c28eab1af61b9421785270a8a3ac4054845908be3a1474e82f5090a25ba372c067023a399a288ceb11c860db6325862d068f4044134824f1dda09320c8c639049d019e0338e43204e3af403683471a061d7c74680610dc212d43e78fe50322331404b86e51d3a04243b341918dca13ac0c841ef8c7209320c8c75f068e019c721902700da20746818ebd1d1a1b843e68f230a2234ec74280390f4606446bd81ef1d56118c2799039083506461a38d0300ce390c8138ebd0ebe3a3437087d106da144469d814d03211e8e0338e4300da0dbc808864b1d6106460e08061041e06423c2c75f1d19019e32e8eab0a2234ec1a38d031d621164742803909e6117c2268e9d1d1a019c3e68f230836105c30d8625090a383466280410f070af4126477d80d607b4049477180820922288c5111d5619762308eb08a2300fc32e8d7b00d6079c04983471a0619746bd875f1d1a01840358101027a04dc74e8cc50bae12c404b85111c86409c75e86e10f9e3f943b3c0e305ae3d7c75845118962427424285108ebf1134758465d8cba1be674e86e588be3ac232ec3471a063ac432e85f50dc919761a38d030226083c09b8cc5012e1974372c44d1d19197602e84b10a4e411c21945f58226060c2a5842f0962149c2a28974868f0d1c288ce8509d711647584347826201a42888e7d0bea390c32e809303f207b47558d7b068e1f34758844d1d1a190c0e943478a2239f403481310cba024c0f68d7b03f23aac0f98d3b1e463d3c2758347198919762fa8e430262)) (q (ReplayFast.packedGroup 6 0x23165c9826f1189427607f8b40a1370f341e982d10b2e08242c5820b1ea612ac34e8bdb165242362449077854a27ba462cbad1ebe300245cc3cd07a60b4446688c5079a0f4c16882090416423483b88b905fa08cc01390711105230e13e8b04917341c4104820b118622e460482db175637b61198dec9173230c105820701fe082410590990466009c20588b8a0e3426c8388b26a0ef423446283cd07a60b442cb82090b16082c255840b004e08cc17e90972132230c84d9077164d426e15082a51721426684c82dd05b22eb284cc5970b22162c2ca8b3105b62d0284bc20b040e03fa846c8c5079a0f4c16885970412162c105820717822c645e18b8321320a9c255840b004e08cc17e8b9d11860b7c07f8b32918b0f341e982d10b2e08242c5820b118a2f0458c908d170642642549097095542665c182a70412082c847848709122eec5db90978816009c1198b9d08a642561398af6a11b0f341e982d1119941de58b8b0f162a0b6415188c2919b08241059094918b41dc1e683d305a2082410588c505460a9484a8b14918b41dc1e683d305a223142cb82090b16082c84684ab119a423c4679079210e425612682310c06009a847c209041623244658026919f233c24384831639233e590848917a523361e982090416081c17d88c31172009c46688b7211e232245cc207119e232c45c908f81ba2cdc2448b0ea11b0f341e982d1118a08241058f532113421422c9087a10e09bc13e8af4a10f2dfc13b8af2a10b2e3c1378ba8a0f304cc78c5077879a0f4c16888c50412082c5d59077004e08c483c5077879a0f4c16888c5175641dc83cc26f172141de301824ca0eb04cc07a48c58b2e08242c5820b0466009c2058603095623145939075049a2e4283ac40b17b20a84465848517e62ffc13e845f160923162c58597081612ac46282a3119641d45928603059141d6301840b09120b245eb48c58c06102c46282a5119612241268b86918b093458a48c38412082c46288c3004d41c61518b149f0716c41f38f82a0df0d6c12550698cbe16620d8c1ad0362009a833c29905fd418e205840f09451b462cf848c8d9b1b343688618a0c317340d98214a0b718242fe86dca0b311b423286491e61414e0d08212a09317340d18218855f17340d1821485570abc1dc82aaa08f13842a884fca07f172c396480d8b3e353c4065039862a1aaa7f8c6f31fe139b63458e6ca05b069c10050238b5a171c39985ec9e531b0c1ee866d0926213442787a10f223ca280dc5c50ad217a280cc73720053dd62d68f74a02f195413350138b421ef2805c3e30e6a0ffa411c28d0612208a78ac23b074a3c541fb8db8a0130c941ea500787c61c72801c3df07620ff27ffc07304c93fe6185828d04aa0b8a7fbc28d01ba0b9a7f8c1a907293fb62e385ea9fd70c547314fd78e6a0ff27dfc7350e353ece18f83f89ef718cc1264f7981ba335e1738cd709793dd639c871c9e9f0c141ff4f418b4e1c4a78ac3151e29373e35c89748f6b1a347b941938e6e064a3d5c63304950f1e1f68205078e1ed43d587991b9d1de63bc879a85c309541704f119e220d0a66fc5a919bd3ca618a823b05520f041a14f25864e0e741a14f1d909e3c5e41586a49ddf16742ac85d89dbb092c31b86330e3d3b0611d8e069d7b0f8c39a8cfa9d630c7c78342ad851a0c2c1564eab8b4e2032246c47109193a762a786c10e053a36270854f0a611d2e3a588409d0b060c2984e7d84c20e42733c7410bf5390e41a87049c27133c2ec4e0981763822706c293063a0bfa704c0b5004d11fe23f84f88e2316943818cd50e2137ee2d68dfa9c0311c42454dfb8b8e37de39985ea9bd7060c0fe4de5864e371e1ed8dc68eeb0fb42e0818f0dce08441bc87ab0ee9378632882669bbf01cc17f4ddd8b4e1c426edc7330bdd37661398e1c9bab09846e8c0ed05f5373e1ba820f05c137362e180dd0421372e1658dc98c66093a6e3c3450f4221343884dc386321aaa6e0cef10e1936f61f0831b07fd36ce27185409b6309541bb4d978b8a15a42f54d9388e212f26c4c17506cd361e03980269af70f546bac3371933180464c4d57874a1b1473b4d5587c2344a6a9c06901fd35463cc87ac9a9f21446a6c7e90bb135262d287bc9a8f0d743454d458b9203f26a0cfd5055134ee19382550f6a1e641714d1d87c633ea68dc3e10642344a68bc0a51a2b198c23d4d138e6e0ffa684c5a50d821c4221acffd0c9a10d2681c49f09f133ee18f83fe89ff13fc2cc4ce783160de266fc5c519bd33960778f4499c715bc670c5a90bd5337e2b085ea8eef1ddc1084cdb8c96099a66bc79d0fd533567ce884c8f771eec4284cd38c6e092a665cf9d0e0d332667d820f1ae9331616582970d05328631786d91933183c3414c9787563b32640c04b04912e2e316824a96c7092c12485fd001609a2488c3af07f9079e0f38fc4921b245c48880dd12192b8e31689c7808209324cec0711db925d60aa8336857301cc15c484b899a1344425496f8b8e1cb24b2c4f720dd09ae039826a9297182421a491b8c72013c1264007800e3ac2425c41920063e8a02ecf1d0a61001e2fb8e4300ba320400382731c191d160258744908b173476d40078ff2001a2fbceb100ba32042fb8e67000e1fe413e8e0c9087002c12748318d6a0cda3fcc62d0591) (ReplayFast.packedGroup 6 0x189c08c86570cb117e634f8b06823317e457a80df15fe2bac08c8005015e165c1e982090b1616541058275210e2be47a987450892129457d8aef0a2a2c0424284f3191e0bf458382db155517e608c80df015e165c104858b0b2a082c85182770502421c58b8ba5173e3d4c3a28449094a2e8428a8b49174e1214279814912d914a634f8bd2823302bc84f8b0281bf037c2948b03015e16442ca844304ee0a048548ba9179a195c3e5902881bf14a458180af164a037c1e9820904162f942fc82fd02323d4c84d411998022f9431f8b03023200ac55b8468963b1644584c7610e612ade02d8209040e09f414090a9171e2f346028ab716aa0754041874f195641dc408851f16e60e140df4ab78412012c1ac81f702f129fe1408bcc8bf314a406f8c01015e2c941058207210203fc59e452981be02bc00283d3079a189c29482cb0bf21964583820b04123d4c1e9864b0c92191c1b88af505fa012c16d845b15de2c2c57e8afb0b22162c2ca8b010a7e14542798525156d17e606f85910bf2255632387308bf302bc2fc83d301be0bfc222826904ee2c5c5d68ba321022cc23e9c2fd212d1dae0158031163917e6002862701be082c1e9820701fe405417e452981be1144294876b09b217e405790a107a60bfc4928f5f21311ece79b86848ed7001431386e98ed61a1a2a3c27d05022e12294c0df15d6001431380af0412082c29486850d1218443098607004e151c3748af504ea421c8378af88dd302bc06f80050c4e14a434486850c0e0f4c374454787a6151c374c5f905fe09a22fcc4d91e31151e58383d315ea0bf416d909715da041c8438b0915f6162c2ca804b15de146c27b84d912a914a657d8b070c4e0f4c2c585950a52405457a82fd05b6151c837874516122bbc28d84f7062a29fa2a3cb0d0e2e0f341e88b8b119a012c1b345298c4e1964325908681bf001464780de86c300bc0158b1481bf001406f80af1606196c13b827d05022ea45c78bcd0466194431988cd1d8a004c30c40df815e0f4c10483cd04160b2c7a990a7214a2c945eb802b0232037c5fc8277050242a45d48bcd180a194413590111ec62cf41b78b7300aa074429480830ea21d3c79187d30a8e1ecc601836116a9037e10582091ea62f5c06f8651213d037e2218be500b6100c08c802b2156301413b828117522f34135826920223d8c59e82d706de2dcc04b88110f9a1f3c3ea8fe50eae037c04181850dd217e439f50ab8e42301a854c27705022ea43b08bcca14b191400283cd07a6429416550a7800a0f341e982cb16061914852c6330cb1428e0938119164142860868119161d42360a48f18a103025c08381f5896a07d283bc05b086d41c6104804b02f52d2e32d895c815f02bc5df48778816103423448758a9608242c5859504162edc8228b4b0a2a13cc0e3887710ea009a822c2090b1616540bd908102f140a62a18f30976b181c34345378412081c29b81b69173090416540af815e0dc430fd02b0009121e252868686e308241059044815f001458c80af15ee189c32c83d30c8a192c3248bc3173a0bf45dc805906e2425c599809705be1f02057c0af090e11845de4487976e00fc5a58b190b1616542a584f30a2a117c5dd870f090a289a057c00516320f4c1e6804f0596115405743718416081c080810301ea2cca057c04d1696010c57b8bbd03ba010c57b86270842114421f8bbb177219748148bc2800b0f4c1e682d111720dc45e08b19000a2edc0578455177d02be0218af7177a013c5c182a70b22165413f8273177e2ed45ce87611f4e2f142a18b670a5227d2002c37116322f0445c861f0912121c1538b8300822bdc01484190f861f243ad875720e2045c0418005015d41c60258b4b0082075457b45118c6e41ba243c58b0b2e104c255837116322f0424483cd07a60b444f7437191720f341e982d10b2e162c1b88b27090e12ac5ec8511160a0104838808d119e2fcc5cac45f17fd233e0908485128d01960e180648a230dc45ff827d172218b413b90151755121e0218b05009e09f45c8437191720f341e982d10b2e162c1b88511054a121c02184ab011a42345ca8bd3119e04844a34b9588be2f5a546c097020e02c2243c8b906e20f341e982d10a22121c2cb858b172a104c24484ab15192e5657d845116052a3645c8371079a0f4c16890770a21121e15283cd07a60b442cb858b09522bfc24381211729231622d8b028a23165c2c58aeb0086010401f84ab20e22c9422f88cf08c22c4458e858b0b2a2c8c28a84f315190dc61b888c5164a1914592827d0a222c523fcc20b040e03fc17c8277162d0dc646288b90ff20dc459e909705f2427e13b8ba886e30dc45eb804f213709f45c7437182320dc25cac149128d1fe613e8b9500fe421c3fc88c4972b0a04462864502320a942888b9486e312241b84b9584d601fc5c28761172e426c22d9001171a1bdc5ca509b879a0f4c16885970b1612a40a1814f090e251a762c3d10b2a1d8484f48c59172004400983cd07a60b442cb85910b160f442ca8ec5118a0bf484d827d05021a745c98c0117a218b432587610c32427e83786bca1370f341e982d111721a742cb858b16522c1c152804309562f6c24489ee83b7082410381c103b607145c28b61070a06d2462d09b0d3a23125a3c04d168d41d6105820720e9)))) (q (q (q (ReplayFast.packedGroup 6 0x233625988c5859230223fcc4b112591f4e00580fe8eff082c103807301fd1dae16d85f9896612c45f445f380f61dfa294c5910e5d0b6e2cb85910b16165459d8b41095e2ce213acba904ee2efa090cbab04f22f3a083c06500162bdc0838aed00e62c0c1e683d302420b44031908682432c0c032810715da01d40398af500e22bdc1e9862704ea2c1c17e82db2042048213acc8f160504865788af515fa16441e8859516160e642a4852b06e62a9a083c065020e2bf403c8af115ee01ec57a82d9019e0f4c17d8274820f041c58088c500ca048403b8af1019e037c1038aff028612c4107893c84eb033c06f8207027e083c49c4121819e2bdc1e98af505f60b6406f813f1249041e0678af701be01941e9813f020e01dc57a82fb05b22492083c54b085e16442ca820715e215041078527127d037e03280df1632045c0828af700d22cca06fc123023a04445758069161d02be3018605004d019606f80af03b60192057c121015e08c4119908480cb0484592811901be02bc00283d304120f34105827520f22cf408382cb171e01941508b55110600fc013410787a6082410586330082093c1b88027061e22242f982fa80cb041c8428b8f0ca209ec0328bcd090f3d8c5b942758242037c057800504ea14a40908c01015e0f4c17f8b3d05ba121a294c11920f2037a243c12118022c9408c80df015e0f4c1e690750efe09a459e8be506e212d402082cb171e0a8453e427598022f5c1e982090b1616541058ba905fa0b6c84282750c6601041278bcd004e3dac1ac8c030a362d5427b88dc8243046422f80de823300142438119191e2fc208cc0050232165c2c580df0466076c2528487191e09ac057852902420f4c10483cd04162f5c24285f9081a009c02082cb171e0a844f745f9967a08241058be5096223ac4b5808d004d14a62438005191e2c92243c48717e2037c08c80050a5218cc020824f06e217ce64b90108a5302bc06f8119090e17cc2cb858b0466076c252800507a60f3416585f9164a233c2948bda8bf3082410580270c06184434345f3853e187c2fc85f28c3f010446645f9964a0a8434f8b928be72c84150814e890f0464325861e83b70824105840b0086009a08cc0af0232076c06f85970b22162c2ca9085089a2e8c1378b888233076c05785f307a617e417d8597090e0f340ed82cb0232037c057858b211212943b584850fa61fe415088cf811a233a3fcc12116fe37c459786430962025c16c90648fa708241058027211e239c15084b1165d1dae5c38b3717420a8425882d914f917e60ed80af0bf2421400283cd07a6076c16580df0e7b1cf422c870e8bf30f4c3e945f3962e09bc58a4487879a0f4c0ed82cb000a165c2c5840b0c061844243454789620b6446d41db8232082c1048f530b2e162c252823101be010401380af000a076c2a384611649151e2c8858b164617a42eb88ae83b7082c10482310082009c7a9863303b62e84020858b0b2a151c7b58bdd049e0d645a7851b114613d45eb846117a9151e13a8bc683b7121444b4119974a037c05782090b161654105826f04ea2fc40a78bc904623d4c02087451ed6009c5e98b5117ee146c27b88a281bf02bc1e9820b040e037c08c81db15fe2f7c851854717ea17cc17e8ba501fe0b6c0a18b3b096a254a2f9c0af01be04644b6864b0a8e0f4c134908d05fd151e00280af01be0464647896c83b7076c2a385f9098a17ca2fcc20904160d847a9876a8be7151c08c85f3163e02bc06f90a303b611f4002896d0c4e0f342c585f90c7a18fc321864116522c5c595865b0ff208cc3908683028621940c045f980b63e6c13b827d05021f5458b8b1516361d5c3a28fa701062c440e28b128be702bc06f811912da076c24285f3000a02bc34f8c8f17b517ce2a380af01be076c23e811912da00141e98209079a082c7a982cb0e7a1a7c13e8b928a8f076c23e80af01be04644b6800507a608241e6820b15d6121457d8f5305961cf42fc41db800a02bc06f811912da076c64785f883b702bc06f8005023225b431381db04ee405458b41db815e09f4555802b015e037c851811912da165c1e98209079a16442c58595041617cc1658b8900b60a048438547156e08cc7d387610faa2d842a48b970eae14ac04188d1151e076c0138b470e1d17ce05780df000a04644b686270be609dc80a8ba28be7037c555802b015e428c2f987cd0eb202ca2f9c0df155602bc851811912da0014140805b041608247a9802b0be62a3480f8aef1f463e6c81d8ba095df12bc2588c8f0b2e0f4c2c8858b0b2a082c10382fd21392a363a2805b0f921d5c0418277203e07041048207169207140ee8b65174e085c0db8baf0a3e190483b45f380b6082c1048f5300562f1c13b8b9f15de1d4404185f30f861d6c5468b3504d61a7c5e845f38382082c1048f53178e081c20c84170be613bc83b90710a3e2d340db81c516d12bbe791875908322a342f98b351f3609ac2578bd0956f165c2c8858b0b2a2e245c2805b210e3e9c3b08b6110222e5a555c315015d25b65818209041609f45c78f5308cd046606f80af12da2fc408c869f1801046605780df12da2c0c8518bf1164a04642cb858b155612945eb848504d6050c4954aab800a196c1058209081a0464119802707a60f343188f5305961084343496d800a) (ReplayFast.packedGroup 6 0x4241e982070c66093c0e7824d06b20b1c06f806500d201b417d81d308b22cf40f7883900c9129e48689390312255a140c64d0d31074e163806500d20f4c03682fb01be0d640e98281191e426404389248503019403483d300da0bec06f8207167a021c0f7cf991219074e2cb858b094a0194034806f01be2eec5998b19176e2ee425885f68213114c22e845f088e41142ca858b0a2a16440c1854116aa2f5c5f2810917f1073e15f8f7a828716542c585150b22060c2a08ba717462e845a481098a4e13cc0e389ce800b00145f98109172a2c12084c00517e6073c0f78be700b601fc0848bd902862e4401d854b08d20a045ba81d103a6020c139827d17562f047a1810b167d074e03f81ef0212152c2348be717b2050c5c8862500760f342c587510e9e3c8c655901d083640dc0e98c0b09de303431f86290d62302436b87210e390a0603f81ef0212152c2348143172209cc13f8bab1f4e2f3a0f7c00503de2fca0a1c00517e6050c5f381ef888a2ffa0a1c00517e6050c0e7cbfb08b62ffa0a1c14300822c1402d804b16ae011c593802903ba073c08b8082839f050c020842f0212152c234862d160a073c3a7414397fe00145f9845b17f607bc316824f06b62f3c37d814283df00145f98bff08be2c142228be702122f6422d8bfb0c5a302c80e87bf039f32ac81b8143a0423032090c6370ecd04260028bf308a22ffa059c3d3079a082c06280c9008e0b32002c005028611645ff4005960a04840028109167e2c1402a810f01662e44017814317ce12c40e78bcf03de3e6c13987d517562ffc3ab864b1ec611540418b7503a22fea0f7c63f0c8619046048bab181a0bc461f41cf839e2c12002c1090166001459384c107a60f34166814701c10616104820b046601ec013414381662e440028b270982165c1e983cd0b16128c0c282cd178203840a188c2830b13042c5859709460014593820b030a00f409b80c4830b2c140e78185179d073e05981ce830b0fdc607414387a60f34105803d026e0b34065412181662e44139827f17562ffc0c28bce821300145938109178204b40598b911e3201a458280730285045617980fa821302cc5c88005164e13041e983cd060a0b34070812b118503862cb858b041603240618049094502ce0028b270982165c104858b0416011c0598bab01c23d4c2518fad01960af45e0810902560482084c005164e082c02384c10b16165c10480e11ea6128c06582bd178208c4013840d17ce02cc5d583d3167e0bec2a340e1800a2c9c02381090c7203845ba82810f062f02070c0e117ce02cc5d58005164e0f4c0c184a7167e01f4258865d17820bec08a81ef10511976023820b057a04dc06144a7800a2c9c023820b0cba2f0409684a68cbb01a458280b304ee2eaa084c005164e011c26085970b16082c25180cb057a2f04140810916e90a060598bab00d6048613b8b048213001459380470982162c2cb84a31f5a04045ec80e100a602cc0c181ef167e04ac582812108ce18b4084824e83df033c043807c81c32ffc3168832816700145938047098202cc039806d00f601dc59f8b0517ce12c407082bd17822ffc316824f03de19741408bce8cbb2dd45f385910b1616543a2835b08aa2d5c605851717f6150429384f515c107be0028b270982038415e8597008e162c25181471f590426018874506b62d5c60581c50fda2592070c0470b2e162c10580cb03de128a059c0b3041608241188005164e011c013840d17ce2cfc258889c81670014593820b008e08241188027081a2f9c1358c09095e2272002c0a901c22cfc0598005175502ce0848b0500b21b840708b3f04f22ffc5e7862d0e8a2d5c059807500e22f9c5ba81c50cba2312059c6e10e8a2d5c3168109160a00ac08d820904163d4c5ec848503aa020c3a88f230eb225940598c0b053e41ba370c6e117fd001603980050e870bbc3bf46e181c22cfc05486e117563d0c03980648dc32e4408482731609050e1398baa8213038459f80a90416081c0348d4b000903860708b05021212c45f3844d17fd04260708b05021213042cb858b015212a42c88595028601bc0358be716ea17dc5ec808708ae15048488bfa8bef1214043896a8287038458284c10b2e162c05484a902862f640c6c4851449050e44c81da81c3042406784c1015201fc46680e100ca050c03d87f917cd0386466802b0212025c0708bcf031a30243b18759039e2ffc2fb909317b117de104820b1ea610fc22a807717ce2fec5ba81d10df1073e13f8b90831b03845e788cd0056042404b82f100aa214c2f9807717ce2dd420284b1039e020c3a8874f19561db40c640e1919a00ac0848097119e038417887430be610145f340e1919a00ac084809718122ffc0c28be7080a03820c2cfa70c9616442ca807b0ec23cc4224854281c312cc02a8be70df21f0437082d70f9e30fc7f285f701c206145ba873f80ee0e1413241858b2216540c1852b030a152447c873e8e8701542c88595040e19441788f630be630fc5ba854917ce17dc25888110a561f5453688f90eae1d0c0c28082919f01543e68763181219441788f630be630fc5ba8be7102217da3b1c7cd0ec6015425980e305ae17cc3708be6919b2eac03f8109019e02a426083d317fe09cc5c8862d119a233c16483030282254a467c2df1189)) (q (ReplayFast.packedGroup 6 0x300459e8bf1021e148a2a3c20715fe2c1c57685f10a4712cc49641d385b61d0c0f883af0e4e074a253c2db00f601dc0e94443841617da1b0c627191e0bc6810873083b7076c1fb8c0683b7076c00581cf0066189c32c864b07ee2c345cc82731761076e0a18209079a162c10582f106c2073c15f8f5320de076c1b8c4430d110d8617881430066082c10383610cb21154303837103b61a1c18e82c301fe05021b0c03305b6214c58e42f1806617f4313863305b60c7c13442db85b62c0a0edc5970b1602f42524143806616440ed82f108b6050c05782db179a214c58441438286136422d82f103b60f342c58633057e1a1c344860706c241bc221c3f70e350d861e681131f6609a2178c1db028604ec00581cf06c204d4080845b08860b6c03b8be516e6072416c8c010df22cf216cc65105e24092089c113179907be0f7827f04f22dfa0f7cb9f04e62e120a1c45b03b6050c253800b00e601dc16c81ef040e2cf45b9820f1241129e0a181db0886116c2fc885317ca2cf4600810b096a24b20f7c10b022e2c3a0a1c1db089e116c16d81cf057e012c0a1800b03dd050e22d82db0c66092c1e683d106ce0ff45e68fef0bca077c2b8814285b72ea41398b8e83df0afc319824b039e011c025859704120f342c5820720de0eac1d883f7036a1c6c7c886891e5a050a0edc45b023300cc581411384f22ea2057cb0304fe2e3a019c547094e076c10485910b16082c01982db08be116423085e90232044c1388b8d029e175c0f188ab028602240478f19004e02bc59741138b1616442f48ba7174a175c0f181128233165c2c58137010e12942914113974a082410588ab028602240478f19004e2cc4057c11310d500ce2a385910b1600cc206844b088e06142f4803f011a023c0a181e303ae2d4a019c033094e151c08c902700da08cc30f80af0bf2407c0f745f98416081c17780f483df08241058b3d17ca30045fc81e3096a21942fc8916815f129c0198547023201b42c8858b040e02bc01e808f0be217a422f90790cb902be1e6803300da02bc1b881ef04d23da47eb86848cbb2cf40828b248233409c036823308c211743a1861f0232197459e811317e1046622e84610412081c2b98567036e2cf45f88be502322dca32ec20904162164013803f011e050c49681d70ed62d422fcc08f004d151e25380330a8e17e45e6461f80da0f347d9808d06e209a22fcd02700da0f342c8858b1ebe3d0c59a845f089a11845e485f90bd22f2c08985d71f6625da2a3c0330416081c2a38b3500d2121c07b45478066129c5e68b9f07a6033c30f854705862c6c082865d06062f4416f89248cbb3da43b4454787a6151c191461f819e2e7c1e9813d17920c8430f830317a20b7c2598a008c3f04dc09e873c8bef0b0c0614547991e0c0a29bc633058e0932253c033079a0fe216dcb8f04e22ea216cc49b1f5900ce16d844d05b20b6c206803303f2111c5fc82090b22162c10585e9011e009c45585d717e10b6e16c82db1e32121e095813100c90b6e16c803305b6023c1b8902a85b700cc0f681f903e602440e984530b2a162c28a85910a822cf45fc820717ca2d545eb8b7309e6083c2938a7283a7074c5b942d9811200ca084c5910e6100ce1e9858b0b2a00cc16d810900d201b4037806b05f62d945b38b2d16da09bc16c8b7316c2323c3a28f6b16ee11645a28b790a3612d45b584f7155d042616d80330412081c032803d01260dc409c84a7090e116423090450a6e06dc0da8389021114de2ca858b0a2a16442f48b6f16d62dc45a285d71f25121e2438546894f0b1c30f42db85b600cc1e9806900da01bc0358b2d16ca2db45b98c8f16ee0c0c16f84b514010b6e01985970b22162c2ca8207103a0b6c25385f716e60e2429b853f08ae11742b384a517e217c42918f19167a24b42588be48a4702340f780af0a4514de01982db16e6207429b8b2517f2165c2c8858b088e110425285e917e22f5c24285d7145517de1048207036a2dca253c209040e06dc5b942db8412081c3139021021206dc1fb8b7a83b701040e741098b22165422684610a7d00ce0848033007e00f400580650b1616441fb8fdb0286070c5ae4143840e17c44854109811a00ce08480331026050c40e809306e207bc0ed40af8412082c05741db840e0c7c19083f720560b6c38781db088240945f88b3d041e17e445e42db879a162c34486870c5e1c6a0f7c2090416184430980268287021c2c8803310260424037806d03060f4c2c58595040e074c647845908c20c0c82285410bd20c8c0a182c305b62c8459d8bf5020a07ba16dc5970b1612941e9806d060601bc10385f1094e046416d8b370bee2c3a253c20716722fa40f7c2df094d074e1038bf1167a2f9408cc4b1041e044c49e403383a604240f7803300d201b40378547023211840c185910b2a1504822814304de000208ccc8f0c4e01bc036806920421972019c1ef03a604240c185910b2a024c08c812b0066151c22684610a8241140a1800104de21d45de403386e20f4c104820b04661d84134802705fe10346478591030616542a4820717e22f9459e8c05096200ca0f7c1d30dc2076c11981ee8dc301b40f7465d8b22060c2ca854907a60bec5dd8b3317722e745e18bc50bf20b7c31cc52b1561151e8428bbe83df11648448bbe83a7) (ReplayFast.packedGroup 6 0x1d661b286330eb12c561ee8d08962702ac33982aa8df31be41ea4b11807e05ea12ec6331e25096e12e825b1ccd2c3e03881b4843317340d98218961b1b9c270854f031e14c2585c5cf1df12556322895492cb2bcc01e8964961336946ec8c5e960f01a403682fa960b069473e48f9a01e03342e7864d11f12c066328e2504e636ba4dec3a1075226f257ec32d07212bee186825518952bde2e78af5842a01c476d4af3807a024a578c06b03690bc616482f095df1b047114aed84aa0e8470b4ae1879e0b2a32ac65500e609a256ac6590592191c3954ab7869e0f52555c32f07a92a3e0408a8e954f01a466c4a8f84aa0e7c6264a8d80d606ea53fcde1202e1caa53ec06d01c9268617f82fb0ca225b6036901092cb005406245518aa23bda4aec6f30e61255e1ea87f98b9e1fe24a9c17506d11cf634b86950e7924fe2688adc91b7095446d49398dc63a12486c3ad0f070cb40d081d1072a19543c148f99df20602473c69705fa237632a84c68a8f1b4c2a3477f8b9e1dfa46dce1719b6392a468c68d0dc6131a467c255050d23360f88214918b0a641ea48c3834e10e42a248998b0e164c2554875846e1d0a435c29707a921960cf8de6907319b414682a890671a4c519483186321aa23b3c209065e3baa079c0f30ecd1eee29c85748e231b042ad8710893b3aac3dd849c8f0707440d0878304d120a676d809d0cc9207603b82689027173c07e48118b6a16623fccedb014219923f6c6d706cd17e62d785f8893b169c339849c8f97196c16647c188ee19923c1c07304251dfe41080731bc51db62fe905c80070f3c1e583d300051dae4e9818f13411d9e0788026892b11ac24a84688ecb085477d81ba8ec726f456a818914cd1d862d287128eb30d941b3804b04991d163368a908e870cbc013473d87ca3bac78283310c3111ce2d7841f08e6144a378c1750a8d129e37884a68e1f0bf436882fe8df311d423b829c8ddb162c2cb80e10951000e782800307a91ba602380628dc3011c7e646d180e640421a4c3d506920b2a35ec33107a91a0630085fd0de9148e1f285228ccb085476d807101f1197600e81ba8937126c26f463985260f940148ef30595187e1e082e28bf3107c25145f781420a722f6d00f050203322a4c241059d151e20f85378ae21462291c75d0599131e2e78730896b1a5c30c42d386920b4a253c6ed0c3112760558491898e1232243c29706d91206023878288e7164c25144438cd63d020f7c2af03dd074e2dc81d2815f086c057441b80b63e6a1ddc4c30da10df61d28f2886f704d4240437182ae420a1acc40708e50d4e01d866485bb0f8c7eb41e780d6079a16ac2071df90636319818c829b0d4c0a64185881a0612163c3e31ee9097e0278fd0844b1cbc68c872c83df173c066900f01fa193437a41e58b9215bc2f541dd86420ffa0e9c54d1ded07460d08390839f0bf417f809d1b0d07163408f6c831b011c163825082d3124424e859882ab0df41dd837a829b055441841438076189420d4119984233bc13b8cec821b30741378c1a81c733446748273183d00be104820b005d02be10e893280f72c0c05781090c8e01ea058c069090d02be322807a812f006c7d2407ba0560012029c92702c6242a017c231008e009a015c00b1e3100a60028029005e038c13a810d0206019403d802f01c60434319810300ca002c126829f0286093c1ad835904ea01cc03b80530036037c1e985910b2a05345f28b55164a2dcc59e802d038a025c01580af05fe30042a48c0505ba18e204bc09717ca18cc1e6858b07a2165425a8c010106196c4ae87510d7a1c843ac871b044a02c2086d09b177d038e01781188057196c01783d10b2a09d432881431ec6053413e8be5167a2dcc5c7805b021a18cc0818065164a006c005802b012e2574127835906b62d5435e81c5187e0b5c12f80e2829b00bc5df414394fe2efa081c0470a6d02be1e98c3f1bbe1d8202ad087173a42545c14029800a00bc01440338096073a017c627204216442534029800a050c0198055005e18cc0e782bf009641bc014804f04960ce45818bf916aa300c5eb901d03ba05a2017c033160600cc16d814d001601cc59e802f0202040c2218b24805f050c02a803305b602bc5b98bf9029a01ec5f28073167a2e3c01781d10df20b64600414d8286015401982db015e2dcc5c7802f17f2074402b85910b2a1d846028543029a1d9465590371e5e2f920a6c03305b604042fc8b3d0206043c5928bf10586126c06440af841216442ca820700ee326c1c287cb0a7e06fa02ac03300aa02bc5e640558066044c0a18633039e0afc02580470052013c125818d029a0154581416989e605a202acb3d00aa2fe45e68b2517ae2d540f2810301061d5c3e482d508fa1a241e683d106ce1c5c603418d8226002c42987430319050e01985970b16050c0e981ef0c66073c15f8047009e129437481130e860dc2089c11316050dc60a181ef039e013c023800b10a60dc40c6cc0117e22cf425985970b161294592818d17ad0dc6319901483df00cc0e981db03de407c5e641ef8066074c0ed901f015d076e0f78af315ea09c457c41d3828600cc2c881db06e20d840e944a7991e1cc21b8c597079a162c31981cf057e011c837804f094a0dc20e9c5910b160b6c3a184a710a60fdc2f681d30a8e))) (q (q (ReplayFast.packedGroup 6 0x385e05f8321059d37ce75684f11d0d37c61f187189b131ce438d4cdd8b52158476c42d387ca0f3c1694cb587c61ce41ff4775865a0eb46c446cb8b9e378c10a819901e514c6415881a844b379c2ce892f10aa216466e8cb50af215dc2cd857b07c6377c39a9007038a3e0c38d87750cea248c49386bf0d96248411285cb125a24c42a98df10e561b8c2538929031e0e742984df190aa216434684b5124a0a3418580dd07de335a298c7030a621ffe3ff883e9bdf14c43f38e429bcf13244964ddf8cf61b3c38f4dd98e6a3df26dcc0731ebd210e13382650bfa210a6d8c2490496002c2fe9010961b1704586454782ea151a5f4c3ed17d107962d481e49a770f4c0148667079a0b42625c3eb1a752d061878f1c839f2d040e7428580e20a1260fcc1f1895361e43e821d10e135463608e30803b032c00e817a9a9715644f0406782d6019a62dcc5b04e6386268cc8a30d8222d2677c0150016030a676cc9b0a7d313e137827d189d31de1188c7699d315c42354ce781420f5266ec5a112693366007832f02de2ce2419c5d1106532d62cf892a995b081c7384c77846a0b32632c667005113a631a8fe680cf13a40334c5d8c5218b41b24a738b3e167451348338be220cc2e885f1124120ce057890a8d9b154c2ac8a7288770f9c366871e825320cc21d811f02523042625cda31c3609cc62e4c3f8b66128a610c17b1671307e60f8c5104de310260fc27d04ee363260ec0bd004d306e31989c680cf0cbc0334c158b42167c5164c138b42167c4b9450782ea05dc04944ff8a0e13fa607c5a10b3a28ea606c03f06d5302e0b880508ebb15743ae49cf815627723aec5530ab2273a1aac3550eb930266048c0b04e209fc6294c0b9c5a09cc6354c099b72363c13c8c42980f37cc63b82731c6d30161e783cb06d51d0e782874307a9300630485fd0dad2ffe65682a71b452fee2de880c97ef0fac6d84b1f86ce1ac43f6cb1f0fd92fd62ae87048a5b16e4296465d802a19725f9c6150c161bd25f8c017001605fa5f4c5c1031e08425f3c6150c061b725c0c3eb04aa2e0469d41dd87c207725f2c91b0f563f7417a4bb9875e10025cec58b173a00a2394cc3f1bc21ca2574c4df1c911dae1ea837f05f51d8e3b58762959b189c7894ac995922ba45664ac98d862b2204bcbb9012e186253bcbdb07a91dae53b876a97b70e345ed48338876305408e8c5a86ef0ddc08f812518250dde65a811718cd045608a83e107fa36f41ff839b060a2f9450385f11222400c5108a15064e0fac12a883317ce1eb41bb86e30dce1cb42e58a3c97cf1e343cc828702160b92419c1151b7a20cc5034be5822a0f841fe8dbd07fe0c141cd900f019a173c6f182150dc61a34067818307122884503825505ca35440aa4bdd8bea093c3198718964f00345934bd383da0852591c00d001603da07ac0410125025e04b802101e91dd61038b22822b2f4c08083e317ba17c44fb82dd07fe400c488839b142a2f7c5108bc904760c9c4f28a3301a633743ba8115207a28f25efc3e315aa18a4313871897bb2f4c1f1810117ab2f541ff4bdb82ae2f6635c833697a72f4c8018a1517af29041be89f697ab2e841914bd38be2173c10a900f17aa2d4c5d08bd308012f562e78215201e0404191840107fe2f4e1c48dee97a33b546e1461f84aa0e8430f8db0979f08144f24bcd87723b825e5c5cd1fe52b263608ac89793334c3d5871883a307441779052978719b45e147c18b1e1f025e3c163208d2f1614683d90e752f0e361849297830f6c38a433b9da6124c3c7873b06760aa23a2c74515be19bc54c47458cd61d120e2c3e903892efe1f483d4977b16bc20f84aa97770b2c32d86330d052ee600f801901e92ede373854f0e0523e63738ab88cef081c782871d0cee23e25d8c5ff0db12ebe27286f495d31b145744bad8de63fd25d5c6bb09d20cda5d4c32706852e9e00e800f01892e5e00e80c48d6b1ad45cb4ba582c628e25d1c3db08852e8606682f31bc52e76333900696473c145914b998d2612f25cbc5b10db91e8e333866f1eda2ab2273c4e709ca0cda17bc2f70f452e56066900f17273b241404b9185f6094c1ba47b38c5e1eca5c7c2931e060b341dec04705d318b412742e585d20ef41724b8d8c52196430486d8971318b41674b878f3e0d0a5c2c64b0da12e0e01f817896ff17f436c4b7ba02e37843984b7982ae0cda0c8c04f03212dde31486d896eb0c6c1fd4b73801e005c0494b7185a20b345b7c0470be92db61d882dc896b1a5425a4b6b801605ea5b4cf8116712d9e1b3804b06c92d9617f82fd00e63eaa5b0c0210026030a5aec3e70da616c438f4b539bc62d4c1ff4b57885605dc79a4b558b5e12ac2c9851a96a70bcc0664b51967201041b14b4f9a12156c3608f9e94ef062c0c38a76969b183c30386f49693158c2718b47883e3cd25a2c62f0d0921063d88840968308d411982fc967f098473e807106012cee2e5873096730d8c58f824c966f18cc3424b3589c6158c2d7841f0a252cce3038684835f06bc0d5802696632cbc03b82fa965f0bfc17d8b2d8ca24042595c32307fd2ca62d78f50964f002c07c4b258b9e19923d1c0a10f452b9e2ad8ae6964716cc7b6867511f12c863738ce696273aac7ea8b12963f0d8c31b8366963b3f5438a4b1986ca0f5411c828b0551) (ReplayFast.packedGroup 6 0x102c79b84110e6e1cd434288f7113a21f477c83cd000a089c25184ab027604bc1fc8e5103ee0b0a43ec8af0a9616bc441887d112e2fec45a48f7868e18443018685115e1a345b08df3044e220c45a88df1de6213a113c22711ae19bc47b44119e6e06f47be8b9d08213df679b81bd1efa3e442b688ae9be7103c2058df29f2317440d04f7d837a22747be85a90ae2229a7becf370c223dd63058ef90d320f3467d4f37837a15c42e388af0b9e361a6cac013081e102c01084a30956136406148e181223cda418c8e11f0d18e67f588d6868f18e444e8d95068e20c40de860b0c06103420588a71ed207e479bc65908cd3656308860b0d310d1e31c86110c160d1c18e8698868f18e4308860b1eea0d1a44ec6110c163dd21a3c63910622274308860b0c06136434c88a7068e3df434143478526182c301801b00260f8416882cd025e0d1c17d489d8c22182c1e683d30052199c1668699040e180c00988a71d62093a418cd1b0c71068642c88af0442399c4388215055e03f46ca81a08c731844305801300421a644188cb1018a18e2418c859113a18443058699106222bc1f08f90906322d40de854b0d1a16842dd85d9103620ac418463985261844301801307c20c6c16882cb0cce1a0c79b8639049d3e4618d8d1299631cd40e24411881e102c208800909fe32c279bc3e30e6a0fea250c31b0941308e3088603081e102c5b084a505ea223e2d98684837b06f4457888f1b0e308c44781bd115e399e42c821f10f9223e0de88af0b9e399c6f1888f1f062c2c2d9821510e23cdc157872103413e0e1108858911f1844305888e9ccf06f4308860b1cce1a647af84de9efb009430a873507c633ec8018911066e3d4a7bac6991ebf03bc6f14f538c2200841ff83d506420a727a8c4df1d21228e2ce88a29e8702a41dd4f418fc2176279bd00f1e5f03f46ca4b0b840e2c2a794c5a10b3e23da5f9c5cb17e522fe2dd85bd117d3c6e2ae8d4e9e33173c10a900f0712100277ec3ab07f93bee34982c09def16bc0ba851a891b13142464ed9861e2c22740c7351f0509a630586030036004c7d983f904d20c8432c824d1811394676d88a6951b02443058603081a009400d840b151a06d442281331db10d9e1ef83669c6f1a642634dd7804a006c1c490409b2b182c30a82af0de9332604881fa996316c428d4c8b874209547194c479b56365413b8c4685871844301840f0c2a102c20885af0a361b647838321058604ec5a284aa9213103420589089847182c301840d0816308a62ac0910405308e04889098cb211a2470c6c111c11226740848919750d9e19683ab06cd23c619683ab072123be261880c91c31b0c47048e38ae205fa161c6110c06103c20584a3094a0b0c3424893902e1762447c0ef0d3121a62c885ea837b396c0de486790ce045c0918cb090cf318408e8c188efb04140858c188dd3308c08b8c8a8dbf0c6c78d4251800a3be20dec1bd0c06009400986150e6e17bc30e877d0b9217ac1fe85ad0b52223c1f083df02f61b7c45a860300260944113840b18aa383c73f86e911c11df639b861d10b616b42f7888f10ce040400d802101ee22d40098021020203143be866b112d219e39b85ef09ba216242dc7371fd91df666381051a09187639b852b89ae17ba113c66b0cda232a0dec40d0816118c20680130c2a102c11383f70a560404234861d0efa0ebc4848ffd037a3fb2295c40d0036004c205802108d2137430e877d03e6189448488f101ee216c434852b0a9e332230ec40d0036004c205846909ba024a295c4dd10cd089e206801b0026102c23484dd09ae024c30a83b1075e07b40f988f117ce32744848ffd17ce006c30590110c06004c127840d11de18742a7852b1126089c6eb489384de38da295c52b1ca1187630886030d06238c30e88930d8a3992484c40d082224162e2854091df1844301868311de219c48283190cd63972447c6110c06126444748f18816104483f48a79b0e22ba150c12b059d08a61508cbc807700ec114489391e219ac484488f8b5a1a0a1b7c5bb113906862e782071df2060c457836f1126068445a88a70aa616e42cd84c70d1a223c2d788970cd6133c2ec881b1de720ac351488f90e2229c45785530c06004c30a8f8111461b5c68c85751a66058c447832d07be0eac3f6436f914e154c305861506de1b9c37a8ef30b5e228c68c81d30fce20d437f4ef3916a184430188970d0619ac0034ed98cb2118a76ac4c911393b162d590629d5b0c7c64b4e878d263a1618786a88bb717842ed8ef89cfb0f7c1ff4e67881610342318e5b8c16180c32c48eb8992133c4754d638b8e3be2295ce5b0a56358a5dac5fd176923fe0f68a8c8eeb1b4c3ba48df87ba19b42d087128bd316a42f448c191fe230406e88de993b16b464e46e589c21b948234e49843e247a359c04b0d65362613483928c3b0c6443444838be220cc49944158c3a13c42418414993b0f8c6c442a3854632720bdc17b200605fa5b7c66f0cda25ca1a7c34f12e918962e4821484531894114435b86b62dba374c33d067e34fa15ec2bd0dd1374e6e98e1509e237f26f9c5af095536462c985890a2531566f98ec2988b36446228c6d04e231526c8ce4904fe09e46c84e499b7609cc717441d8b5e144a114c2290839390e73f8e0f04e239125b5c01716d5)) (q (ReplayFast.packedGroup 6 0x44011861703c60fcc19e885d0db21164230809102f20cfc43f85190462227c11d8dd290bb00a478283df0186078c1f9833f10fe08ec1188e06867f0f7c445433d90ba217c302861704621b6411d886d1c29078e0f1885f074a0cf20f1c1e3067b184c302823304621a146dd8e2f04de39320f1c233046209ec30986050c2e1a145bb80910022008c0bc833d08c2078a19ec23103ae21cc19e83411c15078e1188d31067e078c439433f9a5634e419f8d1e818700a478283df0c0a185c36c8011003e040406186130d0a2674732888b0d8622c24cec6130c0a1a1430b86d9023a0c5c4638cc2929f004400c801f01860192484c235046e0f8463b8c6507a921b643686c310bd23f613e826f18ad23de47b81d903c2078c61548f791ee31a40eb8c2c91ef077c0ea8d2891b3236447b81c903aa342a47bc8d9185a070c61b48d983b207840e68c26916f19b445b477d916219b443f46e98efa1ba245ec4d70bcd22ee45e88bb01a6236216fc2df11b1231e46386c311a922f606880d5117923ae2628d9291cb03cc6f142238da6088a470c6490f8d235e5b789470cd6253a465c4d30992245a42cc4c9099e270217fc2ff10b20bea062c0150016031245fc5c915ea18947a2820707c60b1c39c8cb507fa269c20848b5831e0e7437383ed1dcd22be38485a50f6d229e0778212914718a43d2489d8cb2302244bc87d0e59004e07380128dd71bbc3758618911f171c39b872c858b13742f742b7856e0b141ea4889811e02240134883813a0114009487d8c9a1c7432d818090ef17146f448759ce21bd23c0c48f0f01004e009899c8d97004c365443b802610ea438c01310e91d0e0098742835f004c0d748658026219225ac013096903ce00980f28e7b004c39e40038026000a253c013094d073e00981ce90b3004c5a541b1802606c2418c0131e75202e0098e08850b004c14247bb80263ea238dc0131015060600981808c33004c30c40278026009a072c0e5072a0992343c6870cda19ac5404687958619bc543460b8c9625b2301c1a113ed16de27185610a25103e00980b7183900be009802f00c90b6e0078fe08343275410e8982820b03bc82940258b9a04ea00dc5cb0a7d004e082860b0c0606841f0802506420fe400982db098e173c10a8dd71212004c0d0802506420f841fc8105098e0b6c2e782151bae0e24546401383420094190840f0c16180c00985b700363c1c444824f0cb20c3c0488b088b6f16dc453440f804a06842db81051eee18e4077801b114d089e2e7836e804b16dc457840f044d00861d58e9680370684082860b00360c6c14981f70e1d006e012801b002600846f6463986363c3230ac3ab05b90dbe39a872e844f3e0c43841a1844e068426085b7115e21c4441836f0c2a22d42d08f1b11bd185639a85b7115e089c6c38105019918461d58194891331fc1398e4088230dc41ea427b9b8a104413d826f1c59104672582711c39089e113840f8b6e22bc73382db820a131c2e78f2e854f1ef4134c5531a9d089e11382a707ee0fd40d0813d04d10a9e00d802500260084113831f1bda068409e8603049a2b54012861518120b6c1d783b1066e1042113c227177204143978bf30e55089e39a81a109b2024415382270b6e22bc79486110c061a14009824d0342130472d88770a9615c42ec88171e0e3b4c207831511be369c11d88e4881f20c446b440d8b42102e6a788de854f16dc45785bb0b7222fc15788fc83430a9c205840d0342024472d84668343308c0d042a78342308c2db88af0342361c082840d08160a9c2e78b0b1bc6131c10a85af02561eec23242a7881e102c252885905e90686301801303420a9c126814e854f1844301868703420a9c39a8e5b0c22180c34381a1044e3a4a153c0130816008474f80cb09120a9c65d45db98ea09cc71a41a18b6e0682153c2a7119516de0828f7288230fc418f8f52868f02fc25242c3829e313c62d425184fa09bc62941f7875e3da20dec3130476325209dc0ef1db5041608281bd0276130481181f71d8a180c30a82510bb6358c2d48897116a19ac36b8d191d8509462c5819283ef184430186670d0616ac0148d62834323ac457413b915e3b54082c3470c22180c09d81a1020a10440fb868507c61c6c5f383e305ba34741a68b9d1ea507de208813b058622bc451810503420d1c0de854b0c22182c803825103ee16dc2ec8699102e365422d831f19f63b4c113863907ae1c4a208c347082221663088603111e1a1a208c58b0b0a04140d0813b04a20f8c16e8d1d1be23d4c1a68be684a304ec161810503420d1c12884d903ef07dc74f42c3820a06841a381bd08220b0c30885c71ee91046308860b1a3a1a62082c13b068e06f43088603081e102c5b0810508220b1c7968686882322bc0de83470276068408283e317aa399a082c6110c061a145b0840f0816104445785c710fa041477c84ab044e0012082c6110c061a145b0801b004216ac2ef8227197203dc67b810510b121f630886030d0a185458585ab0bbe089c36b8d191d35104673385cf1f210b0e30886030d0a16ac2ef82271d3d06861a3813b0e4a1cdc39a825105861cd439287370341094630886030d0a16d411382508587227439b88af1b0e180c305840d0816136447041f7910619b445a413b868e06f43088603081e) (ReplayFast.packedGroup 6 0x173c80280fd03062244297839710020efc1e187b10dce0e841bc42d9840a0b6424588ad0b7222bc2048407072e060c0c78891075e0b7445987090fe21f5c3718847032a1ef4446439785b2122c45685b9115e14cc38488b30e6a0b745fe81f116f90b6624588ad0b7222bc2048405072e14b4297818305b10e5e24588ad0b4222cc1f188af0b3e225440087b10e6a22f4801891110f6223445a889085b3122c45685a111660f8c2cd86e30dce224439a872b075e0e5c38e82d907f5224e3ed889291d303ac0738026917f0ebc16e48af90de22fc0c488af10f522fe45b821d080a10242dc852f0ffa206445f88e58bb2132444d48c18b62215245fc87b0b3e168444a88b3117b173c42f48b7891622b2457c1832009227612a81548fe3102420287f0910716ac0c948638b5a37da299c409080a14ca430c605004e10ac28a47f191061fc230ec32d075a3fc2299c8830ff614ba245c48b0b8e18742018409080a12cc39b888f0dc6064c36d85ef0b3622842a5856710f6229431281830a661f9c45986c10fe613e2404c73907c616b431285c907fa17ac0f88567117d12ee2b685ea891712cc44d84d7112a3dcc34684c10c3a21ec2018405080e3d1445980cf0b4e19ac25d8fc30915187630e889d1bf51d262d588bc8c3b22cc44e861d0e92137444e8fb88e9320243a48863098a1334430486391d2134443148098b86226a3dac5ab1e791d263a485a711291d2638482050812101c40487491136101420387b5096d22762b9889d10dd22ae2d288aa913b12cc2b3856d113a22942e088b70b3622bc48185a7118223b2457c59b040a102420388af0b4623d4460c4d7032522de2e0820511061c24459489d8ace152c3fd88b70aee227445248b78ada159c45b85c30b8223ea45bc7fb0a96081444e8901115612cc48348ab8806102420387090d82340c2c1489d881210140c4852e91130f7c7384883880e10243db485f87c616cc42f487d898e2cec16d487390e631a41398db690e709c413c8c4084ff363413f8e2a8097012c174486d83e20e241d9486982562bca008c011129d219600888c090bf004442f4855802221a2418c01110d9202e008887280270044009477d8022220a38dc01111111bae00886ea8d97004443e461980222392207c011081d184e00886ca8877004421d41af802206ba306c01110c912d600884b481e7004407944a78022129a0d8c0110361181600888308bb70044405428580220a12259c0110e350606008818086c7004430c40278022009a00fc2b70499004600f801085bf09f462c423384ee3122086c10d04ee09f4667423189b2052204bc1311bc5007e04b86130c1a18141198231063e0c8434c885505be0d8c4558685116e007c34d84d90bb6053a16fc8550c26183404b831f0d320c84302813d02620d8c342877d04663a7c75f8d051c8a12cc16f477d812e0c841b1877c90ab184c04b83210c0a0fdc1fa836310aa1a1444e813d026e2c84782489d8c0a1834119823111392c862cb80290952007a585ce3d18f609cc6ff4a8d8cda22ee26485a1058122de11982311c8a383c1398c82916338ec6fe827318f122ae11982311c8e38441398c848ce70f7475586731a8112262448e06910b19b416048558b163c1230bc5a11a9e3522220c3e51ce1025e04b83631161025e1b186050c26025c1f0868507ea0fc411982310efa390a04bcf050c2e181430988850c1a081c04b885508820fdc45d8b428883081c1fe87370881221644283630c26181418d86851e0a081c45b8004910b22141b186050c260c6c3428f050efa0012442c20d10aa184c30686050c2e025c44280d1043e22ac39b8b431e09267648d804b0a31253e4188f3e92131c9c67648fd8b661c7a479c24110e10e2e1c583d491ab19243c0c0791e61126634184990f0123260388ce701f1231e2d086c31f421ef21bfc00f001606ea0aec38506fe0572460c209101634ea44bc5cb112d088e2b28222913f081c775489783522eb241cc30b107121de2b088768eeb0f845ba45b78b5216da1f3c3e70ee9222e2d98dde890f18a47e5425b8cf2121a115c22b04b51d9657a87648c3f0fac30f487f87b22f0a43cc3a3164120e61ee88388cef0fa433b48738b961bac396486d8b9621a61f1885f8e6a225c1b74013a00a004c6f146dd9cc609bc720401192120042220c44111550d8e39a83628883087c43c436387c62e74782433f83da07e42a1433d8ae617ba11bc58b10d108d63498cd6827305d41b140cb825e0b3a061c09103f9008e2b385ee803f217c46a866b1191006626e86da802308cc0088235003208dc00f80c307c60f540148065129e199c06582c702722d7419e833f07f204ac1d582fb0032019409580290cce165c2c88595040e008c26c8c3f0122110422b81b50a822fe43ae88c1167904e60618011003e006411a823707c60f5403280cb129e08cc118805500520f8c2c586670e3e181430b86dd003201942cb8139083e30fa22ec45308ba1462061c87f018619b4458485f8cda19bc479485d994630441398c94867f08c41198054867b18343028658818700a478280c3067a0fcc3098605046608c43428c44867b0f7c19e88c7062a08cc1188b00867b181430b86d9046608c40f1cc4711fa388c1398c6282f3094458440c380523c1406183df0c0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec42e5861d13b609541d080fb13be00ec06a86930f5b378467a46a98b4216ec34985d90a621aa23cfc5a10f7a21344278f9d10561e6636183a50d521c0434686e316751c561b08b8e833b06740134677843a24ea310c819074a332a186c56b0619132e1d28f9e89231eec1ea430d804e1c6c81642d9a0c2173410382d9055e3b6c10a80f103623da418d83e105260c34110898d09960ecc1aa8ecb0596199c05480c11316167c24887db104e370a186cf6906360f841498225121624b42ae85bb07660d547658667059602a4060892b0986224c1dd42df85be366216cd0610b9a21147ff821505b20abc2e689251252242c1d482550aba0c3c186900f0a7238ea186c735126a0c341fb8e1d1c3625542b18659125e18a4577430d9c5a38ac4aa85630cb224bc3148d5085b3418415788450b9a2bd47ff83e1040e08844c28989061a095426982d9076618841ff80cd1c820aec3b48fb68c431cd44ca83f71c32387422d89552056386c32c8e1f0ab218a4335898f166a262a16cc2af0442134c8308989074217347148e2d08b6114422f89551c56313432c8559022e18a44c78ca505b214620f7c6691b7a07bc2e88669126203f40e2889509be18822c1c3831e7107be334900f019a193410380fd07c6160c40981ef20163d3435c8f891be1160e07e86690ba219dc2d885830aea071433489310ba222547a846ad8746020446746698e6a03f2310c93110f603ec67c45838eba2b9c4e9456f8d263f4a1a1c69311d503f607e8319126103f607e8a3e85cf18047f44165818a3eaa0b0cca116e103f62c1837b126203f40b0816513c616ac7b9873703261a346de8a31098227d40698ee882cb24c42c180fd14521cdc44641618e6e40645d081e5112239b207ec58306f603f40b0837b0b5624c42e38737203217ac50980fb10f615bc361868b1a0d05862e48f731726223a07ec58306f624c47b98737111e40643468a051452284c07e89e301a2221a07ec3db0b4e1b8c3468f450c4a35140f280cf0306287c51b83eb064e1b247fe86ad073a0de43d487ad0f3e3b4c3cc834506861c5417282e702ca0584310866901f917a62b785e88b07160c51e48918d861b0456345839262087c456837b09a6160c4fa88910cda2f42459c42105e9224646f89f48b0716844f181f70e820c6c14988e70e1e160c3468891109d22b64568a3c915f3f5440f48ad9262087c4f1893109a628141bd88130b9e378c50f80cf07d622b451888290cca1a4c05188af146e2ef433388bb179a1a9a457ca310b76134c777881b112320ac44840fd851e03f2456ca051bc6033c51488870d2628c244dc89b066d22ae3f48eee8e830c6c78345fb8e8217ea452c3a50e0d21ee43d8a5101aa29b2450ca0504aa287a44dc6090c1e38da44ac4d3127d0dee1bd8a3e912328c4115c4cd0d5103f607e822a8bf703f42fd474181fa1d021bdc37b1321220e26b88828fe30f8414990431ed10dee3f8889106f62254498437b8fe224c47a2862500e2033c2d58f730e6e223c0c9868d098228c477489f507c23dbc1fe837b07121972448c9311452224444ac21b13c522467a280cf1ee61cdc3468887140a22366de8a31093a27d2443c66b09a20c4441686a707720ed4770488188a2144a43dc0d101a62ac243ac69301aa3f3a437c7671dda06ea42bc5bb14611fc63f88a3c90ab16ec4e4480187ba2a323f8c991044224c23d8c55d074e231a365c6bd10e9160e3de8a128aff081c1f182270e6a07bc17b904b201d074619681d08a6b0e84299c255007738b44aa86590c4e18a4315862d1c5e38c47138d850cd61b0c360803a8a5f1b046e0452d99aa143227cc24919a6267225fc4250a3110e62109058880f194c2034409851a312a203cf311ece01d4109440587c63efa1e2c69307de3fda07ec0fd116d0b662e68405108903f616c85d301f90b6616c889a872f138c20f8b4708ca05cc0b68439004e103c23b8f7e85b316ec264839705b21f8c27c88870b7612fc07e852f0812101c10283ef01ba1edc38483c51166335c39a83e31e9d13e62dd839705b21f8c204840709f221ec102821f0f6e215c3848ebd116513e607e852d097d0e5e25f80fd0d1a1a4c44384f911660e5c102852f90f614b6157855311490e5e38484c90b76102420387b70f721f8c428839711be033c7bb888089f31cd41138d1d10f6087c42b44bf81fa157443744b98e421b2a252c41f09b23644252448b8ac62f2a202c77d0429100e2dd88ee8787172c42f42d9880a101c26484b681fb03f4452848b115a100c2048405080e172c16c887b040a16f41e184b911661cd4460872d1142087443784bf0b06127c27c90030d8a223225fcbeb0a6a2ff225cc0fd114a172c1e1848b115a0b6443d85bd040a1024203870911561ee44508851043a087c3de886f10ae22342b28175076231521e1c48b115a166c2d0885511650e5e20284070b7612e216cc0fd114a122c4568405108a401416c83c30e6a22cc44d85a10b760e5a1e1d00f0a7214f4744439781fa229424588ad081210142038397167614e429e8be30fae205447243bf899217621cbc0cf09160e5c45642d981fa229442280cf200a122c45684050afe15f416c84c7072f1a3444d8405080e12fc2648f4085b314e429e8be081fb122c2048405115e22b42dc82d910f6) (ReplayFast.packedGroup 6 0x30fc4a389ab122a27144d288751381251e16c8c3f044225444a38bfb12e60f7446b830b11da3bec4b548858fd21e6a422c6930616200229dc2150ba22fe4160820720c22114410853b13fe28b451289ef07ba1a4c264830b11090b064c5821d13b908561608214846b133c2dd84710469085616c8c3f042a1e5e6098984842b174424182d9042a260c3cb8994987f0c8c80547979046242a10ac845019e172c10a818320c2081c16c82211252248c1f583a30aba30fc1f1873520160dbc39683050d1a0bdc3718fd307aa1e5c1928f0e987f0b6438cc923126a100c49642c18e321744160820720c22114410853b130a309e5048a01175627a238cc2c1040e418442288210e312fae29885d89757157420149a986421452410c5cb07c61cd416e836f03ba1cb448c82f707663e2c6f847198582418442280cf0b962bd441085d10a762fac42c8bab137e273438c89a8975721644c18bab0d2626325f5c68917d61574267866b186e0c2c2018c27143530de35489f097d7288c51a89f91783133c38cc3eb0b7611c43498718972f1ef43498beb108d14ee42285cb042a06b447483e106423dbc5d6851504820b2c57382cf079e2f042fe862f06d623940bb853a85830b04416c985043a275a160c5cb0ba220b4160900b06de3764190868d0c062e5c4c442c1905a0b02616c66b109e20ac615c30f0d550b0616085d1132a133c3358c2b0c060c2c77888de9857265433589890b960c843cc830f04aa2f7670f83611c390b064ae868d0b3e17444ca84cf0cd62eac3018321192e261c1ed830f058120b62e5821d105a402c1b78dd906421a344ed89d5172f133c5cb8edf17b9309e12a839f1c5e39141fb8e1e97bb0fac7fc482d843a17444f3855d099e19ac4168bdd060a0c844ea8ef11d552f764ed8799061e095470d8e1908b63872416c95d0d1a2eac3018321192e2f74187882c98470c2c14683ef08e230763498f78982708844924bfd9c92268a5fcc59b17f12fee2cd883118251aa618786a897f320c460a4bf3815627525f5cf27119d2f9e4f38be397ba110a579caf308f52f86328881c97bb0f6c4ec4bd98cd619bc4d44bd58cd619bc5264bcd8b3e2aba5e5c16f02ee009a579c66307a9129639a81dc821b16bc252401f8c66007a071c10d01c52ade3508af291db134c476435f86be2ada0f7c2d903dd21a6034886897870c6c7664b7582022dd21a4cf6905260c6c69d83e10691251e16c894697830a5414b847a975b02ec05a81b0972f19bc5cb4bab87ba0c2c4164b9786161a9a38cc28d0616335a245c1b30de6122a059c029016634ea049c4c90d5101be6478718808701bc021809289232f6424847cb8f961a624e9c2771c811ad6393864b08cd0afe2108466848b0f8415f82b113a6401c38c83d5048a090435a49d3857e0ac45ee89d30e311f2e14b87ca972707b40f4805103392e26140903e92030c6c14983e112012df639086ef0e1d2dd601480df0167199c059426184c2128253ac6c514e92dbe3138b8896c316147fd45418b0e16142a048e5a04a23924aec5cb12b92d2e23584650c560b2255ac62b20411456157906107660fe21dec3b10779010e021803f0a292396472869880df01ac0378db2955f28243de89fa8b6b0b445468682836b3f8c06281b48a7717341038735098e16d429d49018dbe24041664a5181a22ad2439c3d514a22f642a141b5972e06d213fcaaf10e609fa4e9c35107a919e633c89d296870c6c14983e11b961b7a213c42715cd2cf62c2858f095514862fe85208b2b16545284b219ca63a4c579c69d1d292ad60698ab495df08247a54ae7998a0b3a558c08115612b1e2d0859f13892ac6584825118852abe4398c50951b0b4431982ca94db0cd433c4a5197560f5250fcf111781088e2d8822293a70f9477a499d9fc63e024a7c6bd06c5096e390825a834f1b540d3493f89c614fc03c8ff2836306c4802493b8ab228ea483c5b30875240e2ac8a2e84b7096c3754901808e3eba47dc42508d123d6362892691df010c02681fc80a7014c49748ed8992133c4b548e5852e0b42467c5bb11d5230e2fe86010bfe0cdc7c748bb81a2034c557465f8cbe22de051847a912b0a04397439984d60e62449c3370c124042275c58709d50e6619683988cf319fc33c836291230ba427ec19108d110a636084fc883b41a412d41a7885210720cec1a703391eee0d3854100de07f22ebcaf50f750c462e68edb042a06b407942d986220b642e88483053e172c2eb89270e820ec430e892505ba24a444889348baf0c442e583a50bae24d480587351182376418d872d125e24a444989248baf225418885d105b2120c1d285cb0b7a08943de86c3108e213442787731f3a20ac38387010bae152c2ac86e3124a24bc4618ff505260c6c0fb8b2f030624a406783ed0421175e36183a5061e175a456c25506e9225618882d91241224e37185590f3d22461d0825500761e666f090171675175e3cc85d70e0d221e264893c8623087c2e882d907c2120c188831b0e8227642698319110e223680589e6910f0a4c2d086c31b82199c2e587150e532dc4730431185b2087c2e8848313ae0c444f385cb11820b7439a8dd913c21ca44ed855904aa21ee2b58e3a8f3f1b14193850d10822fda188c2d9043e275c2e884830622134c14f879f13b2)) (q (ReplayFast.packedGroup 6 0x20c433d81b90ec62b546af47e38c2a1f8a49cc3ab065a317432c90150c8e00823f1c7e30f3a180a3f1c7e30b660f8c76e8a150b660f8c39a84051eda18bc483cad51d811f8e75e87e290430b246d447eb95522b4c4638ace8fc71e743dbc9e5140e2e5c515479d840e3d7c1cf8de320c220823bdc255156515fe2bf8de28e9b392c5c58d9a8e7b0edc3a646af802e002c61044b9812212e2171c7930fce0b8c1298afd12723a5a254c2f5095210ac23b80268ceb03743498be90ef23f4a25cc4d90281036606c80d71565129e33a867b094d10ee33d890685ff12e439642e5961a3dc45f44291879e0cc417f428f8c0a07f212cc16b03f5095e2b281fc81df0c7414980ee82a30c3c34984c508e219ac2d38709040a170c1f788eb19ae1f8c3f583b9051e0a443ed8ed30f6e1dec3ce848d1c02377410882e5006e188c357815104ae09642fd43e987d20a4c1668f030ece090c0e786970d2a1cf42c5843a978f0b943c988251d09041682d8f5a81df04140774bab82be37925cac5cf17292e5e4fb88c7146527165428aa3118e2b12117c0dd068505c674b819517c21cc20b5c16b02e2009a116c22d045e059a160c993138a0b02386c3b308010b064c584b31ee61cdc5cb89950d1a263c2d3866b0d820b043868f6f109e0c1478b4b978b52171c39b84ba96d326040c7898885831a2406482c1198d27164c98d1b1326262c4e287370e161a245ec898d098a137474f49c589662652214c4e1085111fe10285c10a9e138423f490b89ba408a463c4c50b86308a28bc5a90a2d23067bb8b6516462d0a456c78f1e5521f62a58468830b0c74432800b063a0a4c43281851ba11736236864908c90b0648580ab130504ee09d873506f6009443e86650b9904ee09d837b0b9904ee1bd8025058228a451685cf027615544ff88a7144921be437829c914f1324354488d8dce231a3b5c87d06f61dac512487d86f60b023b5c37b004a28a42aa85b90b9e1dac5068c15145a404c3dcc8510fd20efa3b5c37b004a174439a88c10aba15d40be8d35141a058c513401d808a0072332c1dd073d194614086990ca20082220c665052a110432e47198756052a1bdc22106f61ee43b58555004a0e7c38c85550b7200941cf859f1ebe309c26785d9103620ac43e866f185521f661b89f88ed71574012839f0ed628fa3dcc37b0f7121e60c58d768f73009445385b90aaa21f443c447f88fe1ee243ec21d0ba2180c1d4894713ce0b741d5887c90f3009445385550b7208742cf85d11242180c4ec83d9178e0f8c39a900b19f60c144eb828d099e19bc11d8f210bb121be17b8baa88230f7c0dc82db065a0eac5b4439f8b9e2bd48028de3040e0f8c11382dd05ee10421bdc02506f60e7c10e88791262248483e85b9040e173c8028af510de22b243cc3e10b3e0c8480583f9073621f47af8de3019e22342dc85551c2616e440a88171e4e1e9c769887914120d0c51a4879899e155422183b5076e21e450d86a913f922365028a31147e157426186a890fb08742cf88a713b616e42aa86e7099e22342ec439f87c208742cf887d1262249c49489210b7215540c58327099e081c2e7900515ea17640dd881502ae1e9c7c6839f182521f62cf832120162f1c7af8de3019e21f42dc85551c26205440b8f271da62f341a18a0f174628d243ec59f142628145188b97147d0dee012887d192e0eac4a8832105ba0dec83e85b9115b08742cf8c131242133c2e788ad0bb121f610e859f004a21f44988927124216e42aa84cf0b9e176440b87f51da627145d1892f118224d243ec3e10b3e0094190900b07f22f1c2e78f5f1bc6401457a80e7035606bc1c485db10fa23942fe89550c9e2b9c0c8804102921304234854b17c616e42ec88171da622b45e64be3940a28c43548a3e978f08742cf88a713ce16e42aa84cf1a9e2f8a1cfc3eb073d2eae5a684c696fb0f946568295065a081c43582430482129c0d784c70732084a456c3a9115927163628bc6915b20647ce881b10563a1477f8bf4873f0e7c456496b8c22008403b81b684c7098c31c493f92d6206a453c21d13c503be0778b31114d1dae518840313e908562648a24804b00941dd898a804b0eec10a82c1004a1736110892a87771dac49f83bb0b9a085476d8b7d131a271424e89c1132927161dd893f0ed6263410a8b7d0b9a3b6c4e089c5123d2df616c8982938b1274485493f877608546f1893f1383089c179900a927f1dac16c8221125a24d45d58922911b20647ce8bf48ed70eec2e6813b04290eee1dd888d13010eee10a85d107760f8c39a8cfb09050eee419888d10b216f42e889950cd60eec30188df0a7725ac42743bb842a0c7c4ca866b005221642e5859f05263dbc1f08f8d1ed2263429d876b102e1764777854b131e270405480bb016a0eec3ee884f0f7a261c4388b7d127d27067b4834907651dae2cf87db1da60eec3de80a90692261a29dcf8d052625743b58335066603b425ac53b096926ae18a823b1b4d22364468832934b20fc382497381d203b4013496b905640e248ac4cf0cde40e2446c915042a0c7c10e888c92a30eac5e14915842a17444a8855d12292546385859f0aba08744ef84cf0cd616ec2ec88170fb63b4c1dd8be701520d224a3c4cf1019245610e86030806277a29dc5db1519085610a853b05b2) (ReplayFast.packedGroup 6 0x5dc2bf812d012e04d40cb823f01ce23a41ea816b0406090448d84668613004c01f89fb20060abc33483b10f060b742dc8925141227f426985530dce1684027c3a1163900fe009804f13f600fc09d8984807f22f41ef8309064200fc64b83f9073626b45048a01140a27f42d085bb09921b9c58e4309930a22f44f48a091402157446f85a10b761ee2027c7970027004c18485cf06f60abc4098de3200a2bd40cb80e70332183404586bb172a1cd4354832107c2176c1fc823f03e211a402784268d53378c0678813055e283c3548ac3157e2f0454346a9899216ec2d0884515021aa454146bb86f60c2433fd0051bc6039c306808b0332173c57a82af032e19962e78de309b20e64210836108cd0dee18480131bc6033c33f80250d760dec39a86648d7700942d0876b136608644da89b110b21aa634988cf0aa63d0233fc0130b9e217c4c38a0f142e142e264855d0d5113a61f089a8892318245bf44078b9e16bc44e8764827b0fdc09e820286130c24203801307c2123e40990050332173c57a8de3040e1fe459383d50922226a184c407002615fc184440d8b7227ac50b855309a61032184c30913d5110635d8336880f004c0494309942e211450742358d822842049c9870442249a009c2070b9e004c04982af1bc6401457a80e70c1a05ac04583df07623c1c16e8203025a04d4190817707aa065c11a824186d2302c28584e8846b091c02782f108cd065e203876f098d05de6f185cf0bee0bdc76484c68127004c15783b110263c1c801900505ba0c14334818302ee154c4208963012625a20bbd00310260ec416e8669200a060c2a981770b42210451141778aa616e426981770bb2206c4158e86824327c42068a348027173c10383091bc6401457a80cf01ce004c1f2803f03ba0c8439a8c9707f21dfc1bf81bb1eaa1d0c0ac828b024208fc12084410a96154c0cb8b471376270c1f5830f046911061878e1d04aa26e404989be84b72b2c0d942418ba21d742ba830f1cad08fe2e7834b1702131a0d9c98d114e2652090d0050b9e2bd40dd81591eaa0e6c1bf81dd0e6a060c103813b017e06cc2d78599113a048470b8169091e40cc2a586670d7e40140c18177047e131c3718703107a20ac34984c90d4506ce3ae8177114e288c4208a3e82ef286c4208a30807f0f946f180e70b9e081c01288e5175a06c442f832104821524165867f079e096c263894b007e2ca40bb848f047e0daa01fc6d706d600fc11840139bc6039c80285cf040e06cc1ef839f00260cb41d58889192e24e40d78b6702e20a743318097026a101c2ff87a5088211aa0d9c1b30b9e009442f886f931a260c42289948367378c07390050b9e081c0d9813b07be217c009832d0756222464b81af0df22d9c0b8829d026a269c2ff812d1eae1e92009cde301ce173c57a900506fe21bc0098871167106ce6f180e70b9e2bd48028207004a06b40d8840f07be06cc2d78b2909c605dc21586f90a360d441a68051012e0fe20d9c0250b9e217c0d98de3019e157429685bb170f1a4c2648b4b8fbe20bc5a5452d945e27c451a8a1b0d8214b446f456f86161a4c26485bb07d615bc3ef879a913b164c5c348418dce0e8444e88410e0913fe1d08704888313fc00483668613173c103830905b211025c3c5af083e146a184cc3f06122cae49a8923108a24b2184c221132a0c244c1466187be2caa184c30910011946328866111112e064aa905e84b33c1c1d8821301ce03ac09882588fbf1fa43ef8ecf0bb12d2e2648e84936f24d446f892286f72b0c1bd89b68c9f1a64327853e963b1764586c8191f3a1c124d6c55d0aa626b210ac4cf04292b3e2648a2e959715742a9899091cb02fc1f2900f019a19344729005012e04d429e853916952b162a98559146d22ce0128991131626342a9859f10ab130c2ec4801930620044c6439989b203ac474840f116508662dc8854836708644ae86f303660e62353cbeb0d4d2ae601e8fcc8883110480248018d262002554c4c912f121be103837110de0f52551c20707020e241f983d505ee131a3dbc207019a403c6f187b720090d5e19383eb178a0d5a53bc3ef1b99299e45a8841176d21862d7886094bf2c7415449c5942a0c840378bd691f340942fe8f1286770f6c384833a821b107c0868f7e915b03742b7410d88ea0bd45a2810c8fd709cc70147e3801e002c0df47d398da07546954135826a378a3dbc2f714ed09ce71f827318f909c67398dff04e238f23d4ce730f4738f413c8c7a8ef701e40db467b801a1f4a043c08d010e009a2a4c0bb0a9104b60968de285ff162c2c882ff0a5101be252806e8ceb01dc100465b86420a6a2fdcb5103f5036e074906681af036c06b85fa8953103c254406f9d7a19ec5b6900b13ee0f8c16e83f7179219ec1d7839b0cea2a8c55483d904761e8c03783270afe294c1b7903d0b0a2ae420288b50d7e2e1c3d4406f80de37fc32d8919171223e4702406fa00201ba33ac3e305ba0fdc5e483050cf60ebc2bf8bcf0ef62af452f8ac5138a0fac33a8ac107862b2a3bdca7f04761edc34686930e5640f4569877b0696363a3dbc23b07b20a345c08a6707de0a3456987eb01ba3db43db8fd28e9b0e943a647b7915a1e523cec0910ae2080a33dc79d1d7a402c3f182dd07c60fdc53f8a21140e09543db85b31eda))) (q (q (ReplayFast.packedGroup 6 0x9fe0c7884084d31e0c60741eb9ebe04f20cacf5f002505063378a2c813711ec4084067865e1c6a027c339009e04f40338f5f0672013c09e806707be2d4c39a809b024308843cd409b9196260c4ca83150951019e3c1804f0136174430189e70cda237c427882b13be132481c404f86720ec4090806700263c1c7588339002607441578de30c2640141798197098e1a0481081410e1603f402785b904d2237a0a0c2bf11d9013e37180fd0b72154c0a084d3009e27b20a0c94512920e842648b1c80cf026c09081eb13aa0ec419c8eb100ce0b8c2dc803f07be19b446f82e1109e214405487910fd2024441c85d9047213040a0827f0caa3ffc6dc8195029509fe3858359181209fc62284550c4e1a121acc689188907ae04d89d5024219b446f884f10560dec81c412187620f7c19c812100260abc1fe8f071d6219a40e882dd1bc60bcc26386e30aa616e45118473009d06561968393032a17cc0f5846a85c7147c2a586cd01223b92090c3b101360b744f3409b8f2e026c10e820d0ba226543018315095213244c6409b8f3a0ec404d81210cc20ce4758803f13e62114517412181361e741d887970cc228ea04dc3390f3a3ac401f83ef00ce3c1c18283b10f2e16f410284ef02420f0c2fd815f07720a3438484e10a9a237c1708845128e211c426884f0fae0b8c24f879101361a3c27d883906b21f0c1a943b989c2153427783ef0f2e16f43ae86c10fe61fd424f8817109a3bbc7c38d090d360ee417143c389de0f0c0d989ec82430ce43ce8eb100ce153401f83ef1e0e0c143cb85bd13f2142c77788150f2622b409045318a623bba2fdc32d1d620ec41ef85fb06ce2c7c0d28c011b111e763cb821f0f3724d449189b70cda213c4158de720711e5e106878386720b7439a83b1027a347441946ab8cde133c49f85d88a6314c4355475d93f210a44f946f98b2e1be2382c55913e51bbe2d089f88dd72fcc4e78a428447088c0ba8b5d0da607ec1b487e31ef51b4606480a6857f130404782be816f1d9c1f2831d017e02dc69d8f8c816f0f94149831d017e02dc20882d1151a1b44013447389a62aa2074c5cd08da1964314862708e502de14c80e908ee02dc05346dd89b23dfa368c0ed05211a1632c82f10c0e1a145b046738d2e1bbc59d443b8bfa17fc21d46518d021a12327cb3506ba2d2230fc6dd1c0d15d67a387c68a6b2cc4109452f80823032296cc7f13a6398a253c3cf07962d9a213c37f2009101e7aa840682df158c5a4825b02dd107617c88dd0da105be0b7802688230c7414983e51171065e03c8196876f0a64806425b89c62d5a09ec06704b2004c09e851f04b6147c2e887351d0218542ba875d03722da46bb41b38b420c3c2a985b90dce0e843828835106e20fc3c987a71da61fa430f8bf70bb21a6c1db8712827b155410e85d1027606cc2088c97027a20ca208c555043a276c0c588408367147c39a8e81196206cc2ba841110f2276a1ddc5a113290bfe1ef8efc83670f7c2d9873505fe401c32884a70e5505ae4f18139843a2642033c06704b2004c4f1821d043e24c409c83211e0e264209cc13913ea28fc4228a308273278c10e8b6d1321019e12c801300ce04e423e83bb0762172c30e82dd1e0e2dec182832102d6172c5bd85350a5905ae23e8689144627e4337841c827305ac10f82d907de16f4102847d07760ec41ef82dd1e0e0c144db8923126a211c14689470e120f740b386730ab20c9411c8139125d05ae23e83bb07620f7c0d9816b06420fe20b5c16b036611f41dd83b11e0e0c142978175084d14be2cf864f149a291c2678bd50a5d193e4f38535899e12a20d9c47d07760ec416c82dd1242275441189e682d711f45b683ba80cf09640b581b3043e0ec42e5861d05ba3c1c033892b064228b44f78a1916f61a24336841d84aa0e8471740679e0e0ec416e861d0b96087c20e832116f6019c4fc852d8a6a27b2033cf070642019c18283b105ba18741e1c3ef0b7a0f0c456884509921e6c4558a3a883b0b645954085828e0514042840e8787240c29641b382d609641e1821d061e193c01285af09c6172c42f8995036620042a58321017e34ec20e464f804a172c42f8f950365107620e84e30b96069c375864f1675142e2648a348787004c419416b84b2004c1e1816b07620b74783813d864204f2254cf0b11bd05ae16c816b027b12a44ea40679e0e400c2b28175027a019a1e1c25900260f0c4f389df0a162602254c9e7108a277a1e1c3c300490c1e4cb8221126d0b86146830b115e237a0b4c28d060e0b82033c5cb00ce138c2d781750aca3cd43dd88610952082c0b4476b81ba03444bc46ff8b42279a35dc1451aa60522354c59d13c112fe45389de82a303740a8437b89a6221a12cc03f13f508c60488230807f0964009837b061212fc18483b10cc227a44eb85bd0b420f7450185591a1221443f4803f0bb119860ba879c897f0c8478344278ad631521bdc25916da2822184c9d7043e249212cc013105909061d585cb0de605c20cfc0e511e105ae39a8660807f13245004013807e0c248028de301ce1834009816b055e2a844098a9b0dce060c2a98a9d0b762e542648735154a16842ec881510321f9c7ce8e8d0dfe2a7c35f81730ae212fa0bbc7df10a105ae783832104b2067c0cc83b1055e0f7c48682071bc6) (ReplayFast.packedGroup 6 0xdf449340e9810a237c427882b0cda017405e8215207102f6048857109b2107c074408581860924114805d007e09242b882e5146a02143448a2d0cde231c504831f142e13e44d5408580ba28d426480910ae200fc26c841f072e043482c846508da28fc05e801711c201e42a983e7010a0fdc748424980ba09242d8873510620b9410f83e300ba15c401f89271262154c151436f8f7a249a075c0cf01d509261f185b10e6a0dbc67d8911080a20c438e8bb5204a3d34395417384923f746408172877f1c6c771802685cb0efc17280c3078d0efe172805d007e0f8c2d88735080a3b74367890686f708ec78a8e0686df02442b8888b083e136420142e5818600fc4ec405d80ba27cc02e82e506ae01741b783bf05ca16f402e870513f20dec30b43bf80ba0b941b7870505ba402c39a83af063e27b453f89e9081a095443d89f486df00fc4f54357843e248a172c0c313aa017606182e513c2087c02e892f05cb0b9402e80c3007e05041be822885cb0b9410f803f018601740a0859d0ab21b144ef862104d10b9602e82e5007e23d42ac8357117e24a2172c0c3007e0502151cbc905450a963368a6a854708ec6fe422993ce087c49a41a383462ffc15282a2834737d41148e588283276410f892680bb01740a081a306fa24ea0d1c3e3077e0b9410281a302820f6401f82dd075e287411d83150b961cd41b78d1d17922e6c346840914050efe2ac805c85cb030c6a5805c83472b1402e414180ba00fc2ac8a1080bb017401f837d14220f742d082e480bb01740d1803f0d16285c2b583bf0d120f0c0a08ea8877f01740d1803f142e1a2c2b584d917ca0efc1e1c6c514750efe11d8df88347017401f81a30b7a172c6ec900b1062217c1b783050b361a341df83c30cde133c35343c3944e1b141ab8a18877f16f43558a0c86af102c3a5850c83470174061803f0b960b746ec873510be1cb41cd8d1d0dc627640d189e10d8a1c0c41e882b1229068e5318a690f3e293a02ec05d0786017406189e30b720efa02ec0c300ba00fc1ab83c70b7a303c0d18a3b146e2b3c15341a38186017401f8357078e16f40d18a3f0c2e132451841a38186017401f8357078e1a2c20681a3075e1b1401f832f874a08ec6df8b8b1ced068e6078a230346132419743c786fa279a1abcc0f142e28441ee82e59a1221443f48269141d017621582e5117e0d5c50e8a3700ba3af4501435787b2167416e873520160e6c68e8a7f060a0d5c193840d140a22841468bb3078d0d5e4fe8357143510ae17280c30d52278c4f0842b117e276a215c223107e10963f4826913bd0b96061803f084a22fc5098a1114161cd41728d1d141e037412c442594ae297452d85b907c61cd48058f6d060a296433384c90a611036362839d14cd102e1ec823b1e49100e23685cd0cb10f9e10088e303f50176102818f00b90f0e2de83bf8b3e1aaa1cbc09109b20e5a1dcc59f13b90dee26489f086af0fbc1858269110a22b2134c5bb077d074e2dd885482e7109428c8cd300a1030e06181d3002640140c181730afe305415782691026174426f88ed078616e40d18553054e1b9c1ce8bed17de28241ab89f883a740140cc80c3055e09a40b980c9102615fc01f85d10c26137c47681d306f6023c094437b807e08920e9cde3040e2e841fa82f305da3ef42634173a00a06642e78af51bc6204c2bf82af03a6030c103803f032e0f0c1bd859302e6184c7e68bbd11f2131c764865082e713940b9842b0a322ddc3d983b911310f0e2b881d2877300f4234437b8b5e166423b886086d330542dc82a714590cbe0f58a1a844b08942dc8927054e24d2171c4d305c50536273814d1e69030e06181d2834716e41538a22818740146f180e70c1a022c06181971ebe204c2b8823f11f501761f583270b720e742a986e706ae0de42c0805c81d713040a340c3a09203ac07386050346159406142bf9a9a1eba134c57f01f9088e362826883a7074c15f89f30446289c4978a2f093a15fc51d42bfa00a060c157881303a6088c5398ac50afe03f410a82be83d7154c0f541d383a60abc1118a2713e628bc2bf8a3b158a100a0e9cf5f055e088c53981d103a628a44fa8a31098615fc51f8ac51019074e0e890050306378c06780131026153419781d3143615fc0f58a34865f204c50c857f03d628b20e9c54d098611c42ec88151e4e1f9c25e88d103a5088e111857f181d0b8e264895a844719fc1578223125e28dc2dc857f1476154c4f984d30815088e157867f158a40140c182af102622f407e8223057d0b86491892512520c2c1f58fd2857f16e401f85d9102a205c3f38ed303a626dc20686170dce288a134c39d176d088e2698de683d70e7444641d18b72215a01fc04f0b3e00fc0f581d104463a041dd821d0dfd088e2ce86a9043a263a0f5c13b1315074601f804f0b4207441128221117a26520e8c33903d600fe027859d0b420ce401f8225043e074400989e71d0227820e8c04f007e089410f859f0b3a16840e889dd13ce27841d8843b0da60f9c0ba8223138e0da20e8c04f03a229cc7408c1483a30abc01f804f0ba616842bc857704d20ec4783900303a219a42a38a23200a0e8437381831bdd09a602788bd181d00fe02785d50b4215dc2bd83391d6200fc00982691d021bfc3778f0707de0a341828c1d1469)) (q (ReplayFast.packedGroup 6 0x5de012822f043e24c20adc1390e6a2e741f1883305ba402c48880370aa6091453f8bdf091207e475340bd82721cd42e881c5017a120a09cc15b038202b409c801302d708744ec4139827208540ad808502d607040568225200a378c067817709d206b43d886e3098e23e41cc4177940a28c40e8855d202613243498176844b04e42d0815b043a1574809842510a1088610e89de827308540ad816b038202b451f8a090aba04e483084e91bc628d451189f9019e15ba10ac15b042a1554151421582b6282409c8a350aaa132434985b91bc6033c5a5416b82b6088449a85a102d6004c0ad81c1015a378c067836f0f62085442386e301fa1e4c26382d920c21a3417042159bce08920b5c16b02b6070405682210ced05ae0ad816b044216842ae901310a21fa410e8269127905ae0b5822102b505ae0ad821d1285056e10a816b00260ce4147823102b613a44c84231842a0b64147816b057e134c1dd80fd0b7208c400942bf851e05ac0098215123e0b6483e82a2851f05ac0098339042a0f84077848e82d70a3c4c282bf051e08540618833009e0c8405f8d3b2026211c4278f2710560b940b585cb05f23e5415142f99066013c594846f05f2277c2648e8685f316f44c680dd09922e62172c55305450afe0f5828f81de0c2414780ef042a0b6407e82bf043e154c25f42bf81de154c453892c8547404c36184ca851f03bc1144215806e0852145c0d501a229c2139c76b12b1096603581b6845f00944cf41eb827226520cac23b13a905a63f188ee82b706540ad80ef02d208bc0f589b8845f147c80281971bc6039c02781ab045e06ba0b4c16902b508be043866482d316842dc84c9054d056e0ad80ef0aa616e46f18f5f019e26bc5c389cc82b722f40274139843a279a061c0ad130d013e0778025009e04e40b4404f845e0c7c0b480ef010a06cc06185bd1316133c1188987009e3b344a8839b1312056c4c6422f81de0214056898701de05a40d980850b7a26144ca898b1746211c793822f131906ce39a8169041a03bc0428d1d2016262c4c283210342231c4c6416981de02140d98981063e0c84077802502d2021410ac86f130906ce077808503663d7c4c041b381de009404281b304b2266c4cf859f0b72133c805821484b303bc6f180cf010a26140428025131608644c683430fc222ca118c2a71329085615389a2836702b4009899882f315c414740ef81de0c7401b80e902f206cc267821513fa288c6169012842b06cc2cf8179064e0e7410a8259042a06cc267859f02f203bc18e803701d20f84190830f04aa08c44f382bf147e172c3cc8e1d05e2255431687cb146a1a4c7104231855e1dfc11f8e1c842b05e41ce83270366167c23e833901de0c7401b80e907c20c845048aaf0e120f6c36181eb0cd6211c5028a1f055e08e44eb820507da02443cc816703c60a2c0b041b3806e03a41908215036605e418e803706420c9c1ce82310b42096636190131b8e211c426815f0f4e1e2c7ce83eb061e0954286828706ea152c03f8dea846308c451641b381de00dc190823113fd05e6077831d006e03a4190825902f23c1c50b8a0b0cd60c3c0d9825514261e642e58bdc82f300dc1908f0704622832077c31d006e03a41f0832105263da41cd833f02f203bc50d8a230cd609cc014900881df05e4267859f067e03bc01b831d01d20a4c190832707da0afc15184cf146a28c4809866b0ce6213c172870e85470f843a08f6905260c8426785bd01d20e6c6de847104e628fc33985cb0b2a15ac38782a30d1a1c840678543097a060c3bb42738b3e0f6c36190130cd6287c42782390fba3d0c1654179806e03a41908179042b08c450c4179867e00dc1f0831d01d23da41cd8dbd0e820a4c1908357145a058410a836907b61b0c8098a29109a19cc2e585950f4202442b5870f0e2a2ea415182f904e503be01b83e1063a03a47b4839b01de1d0419089e70dfe276c1ed86c3202607ac6f2884d13c6057c3d086730b9602442b581fd17521c547b1823902f10cfe01b83e1063a03a47b48dbd073603bc3a082930642285c4ec8a0b141e16842de84c906ae2834335847100520f5404c815b142619cc2e5870f0e2a1a3439086a3067e2094413882f1e4e1f6c3f484b71c0209a4217841310f9056e2a986e7161a056a1abc321046302fc118431d894a00da15fc5bd0aa60afc45a42e58d1a3bca151c31d0b9638341518721017602d40ce854285230c74086876707d225cc333867d052200a477542a3812204fa124c3df1271074e2d2842882d315fc1cf415b8b3e074a0a1c41d1ffd04f61f58168827727046f1410d81761042074c3e10cb5030e56382c0815b0ce409e409982b61102042c1c10275017618786ac806f02140618249017a03a4080808500ba0434277803f054608144f589ef13e208544fc866b0e122e8c1ed8847109a213c42887a10fba1fa42468e0104d200dc361855313ea225c4f6832707da3c940b3814301321f0c3ad80ac8547021406189d484930d5c4ea410d8b3e27ba074c3e300ba16c404280e906ae20c439a89f51a3a24442a989e904fe27b2074c05d0b62030c04280e910622922074c085017a030c5218a4500ba0ee42d8855303a620647ce840505ba1afc1cd8706817b021402e80c313aa02f41ab408581d20b94042821f007e) (ReplayFast.packedGroup 6 0x1cd418d8633063e199c12e80031ef6002c0148b2301bd000e019831b183618cc10380e105ce01cc12e8b370006222480285cf098e1bd4764853911ee0a9a070c3df1fad037e173807300060c0c444901081672d8c3d58b8b0ee21ea2058c68d0d4901ee39a80c280e717f459940698cda19ac53d406593de19b4516406397aa0a94521402f91ae0b1c1ba866f0545009e02a802704120f34103802f12e603b4058806507f2011420782c11f2e2c3c1d58385005500be02a80290cce009c1e98209079a018c0598d3b059a0304434802f039e01cc015824305920382031c20b040e03dc01380550052199c039806919de041c03d82c701be00a433385970b16235c37684ab08a209d202ac2f302b6009c18f82ef063601541798109079a0f44031800b16ce05d482b811280c712b403141758a3a2d4202ac2f305de0c7c1e8820b040e01540ad8f010721056e1fb852880f7081c2414055804e0c7c177831b0416081c76883b308f500ae02a815b001600ba013c3cd00f60fe403d820904161c6c1d7802712e603b4032802f009204bc02a86b52021009e1d8807b0412082c38d802b004e01cc0adc05505d2038613a8b0280f70824105831f05de0c6c01580271f9a01c403d83f701c2030c1518029173a19b410c40e18b22162c2b985ea80f7082c104802706360c7c1e88b0500f5018e0ed8063022501ee104820b0e360f3410383fd03f608041f3830d02ea15cc334807b043e0b8c1e383430b86063c0ad407b81c201ec08b847280f7165c2c5807b15fe199c26f844f095511ee0ed8b8b022511ce58b827916350386260811f024a2bac03d866701c110ee21d83f708df34940ea8c608883040426f8ad90882045c65c44419832047c639443b8fa6077c0eb8c30885712c41cf442787ca0f543a188f30176109a214cab716421a7c75742158cd60852128cb0904a2363c13b8c42802315c428c801102f1109e1e48ae081b320141b7401380260362212c0131749107600989c480df004c03742c180260b02208c0130ec510360098ac88813004c5e7440580261d121f4c01313790f6600988d2878f004c4b343bb8026294a1dcc01315750e7e00984d4872f004c56f437b802629021bac01312e10dbe009855e86d3004c55e434780262b5a1a1c01312f50cfe0098ada863b004c4e8430980262a5a183c01314790be60098adc85cb004c4f242e380262502170c01315090b660098ac0857f004c4af42a78026264a151c01312990a3e0098a888517004c54c42738026292a134c0131525098e0098a9084c3004c54a4245802627da118c013115108be0098a2a8453004c51c4227802624ca112c01315c9088e0098a328443004c569421f802625da10ec01312390866009897e842b004c55641ef8026272a0f5c01314dd07460098a78838b004c3998a208367119c2f2846883431fdc0298d3e832b0a4c5dd8f0282ef159c2e287b482d7029c043415b8dce153c74687ff09fd050670f8c6104f2393208ac0131441034e06981148277004c503413980262852091c0750edd04862d583468223044452d86c114c104463618a7481df03bc088411598c6042c67841119d4639dc37d8eb681df258475286fd1cf1034e09181111849030e0098114817b15cc29540b98026034c0688ab2815b153c0e94093817e1b7a027c20705260f8436f83d5018202e419980f304c2009a01fc9430516295201bca5104e500963738e8d0ffe088a009c013004a03bc0278f5f006e02dc05e80370026009418f804f017e0a4c1f082d10cce32c47af80ef007e07ac2d083db0e263c7c049403f802600940278037017e00fc18f8d3b07c20a4c1ea8325059608e41688667196203bc1dd899513120e741ed86c3143d00fe056869704c500de0128013063e402c01f802500263d7c0778037017b05ac4c34037804a004c7af80ef006e0682049c5a1044215741344037802600947af80ef06fa07aa012c013006e0b6404985cf017a00944a887410ece3b6c21380f2817b1cd405e4025806e0b6407e85b9004a004c04982e307c2081c7c690051bc63da45ed87f1019e0e6c263868d141e282c2a987df0dce269205ec3e1040e3e34149831b11ce403c2c18774812700dc00980930e8220ca049c025028100de01b803f0126009600983390186081c2e7813b200a378c57a802507c20b647b48f8d0fe2065c5ed815706e2131c07988c311fe07c434a82f1017a1a0c48040bd8182125436f40258026030c09d81210026030c01b88cb027626541dd80bd004a03f410c82a6817b00dc00980c3027626544c188cb017a0c5c25440bd806e004c061813b132a404c42887e90d860eec48b826920fa3e548308b49122602f45d540c38026030c39a8dbd006e20ca061c0c3038220ca061c0c305b203f41728228818700dc5fe80c3043e0df418340c3806e0df448740bd873a244a056c29306360f8436f8d3b14d90216149831b1181004e0428013017a03bc056816b018502f6042801302721e0c0a0408582721cd45ce83e30672056c09c8735017a070404281c50b66101410e82dd0a2220cc4ef8195099213640a7415b844e22f480781b30c9a0b7480590051bc61edc1c48bdb05b23d345df89a71be102f609c8735017a03bc02781c50b6610140d082dd0a222f7c1bd40bd817a056c0bb81ef006d)))) (q (q (q (ReplayFast.packedGroup 6 0x86416c806f1d5a0fe47b483c907962cfc17e838f019a121c1788627046608fc72682438cda180a119c06f047e02447278179081903360d7831f0e420fe41e582fd071e0f2459f8f6901b63d7c10c806f1d5a08cc11f809102f21a2c066423f862a041a119cf69063e392c18a860284333ab41d2813883a718b481041af911e01bc0d7837a81cf14b45c580e7160209bc11941af835e0ebc756831f1ebe08641f981d303e307c409c42199ebe06bc1d78ead063e1cac6de870b03e20b8418a866d1fd62b3473441f186fa180a0e9c2931baa21947c683351b160ccc25a82fc835f3ab418f84011f663da41f18107035e1cdc08941af942e1cdc145823b062a1d32055c227015608ba0cbc1d50392343a0b9cc35038630ea0b8cda10bd50506345817d034104d62b0887717b636ca096c0ab020d039e16f8e24819b103472740cb8d020bc204bc3211e1101ce0658428804b0b8c6f190051ebe173c04b841d00e6021c01283e104320fe40cb80cd098e21b41c483b3047e024427e812c819b025c20e85cf200a378c043802507c20fe403982e3061e3d7c037876d12960b2436c812d03221acc127804700823984206851916aa23341608d2303aa317a043cc9b04d61cc2012c02500e6025c20e82e3061e378c073900500de03340d58399010e10140a040cd804a025c20e82e3061e0afc576828e804b033404b841d05c60c3c80281831bc63d7c1f98aa30e7e145415f83b3061208fc170828f04d202440f885bf004a2c240b98260819b025c20e8f1904861c32039cf5f00de01cc0ee88f9019901ce04b841d200a3d7c2e7806f026a0b9c03988f90f562074263817106c209ea0b8cde3200a0fcc55185150de904d604b841d05c6378c07385cf200a3d7c037820707c214541fc873f06c204d40d58381056e021c76c41359ebe173c1d9835703a5025e171830f0b9e3d7c04b877f057e041c190817106c204d20b8cf5f05c6025c3bf82bf020e0c841878219047e04d670e8255022904b619082a11db1025e1ef8de301ce40147af85cf00de06bc64b8cad075609241908135025a025c14e82f7134e129c0b885ff0cc60b1413687a51eae10143d142e39ebe04ea15fcf5f02760afc16cc06f06f50afe336830b1bc6033c1118115027a1a4c3c982be85ab024426e8148858b39d4739869b1cdd0256258809508550afe41286a485731db4164412189b60482155c5870ebd0a9660381d903c230ba151c58920d50a5e2c4902e84eb13ac80d425d852a02d405384790b69096e2e38293052e22544b742478b8a15a443142199bc6039c10c81b084873d7c5ca421f9cd61a84750421d9cfa1c320fdcf450c4a339410384dd0e6e3dcc4478d1b0bda008c0fd82f704d617fc5a681310592222412583891811086619083e10a9214520fdcce51e32076e7b98435111d074e2909025098e3b243408682831f0a2c03782a282131c4439e8834820f091408389d50b92081c31287371ee6223c2598f450c9a27e417b81cf13e6042436089eb20320bfc1ef898313da0ae45a983d50d960ff42ad89e9069a14e412a8e388213091408389d50b921cdc0e789f3096627e444786e307b604240c782af0e22260a0e7c5a90975063e4fa8109048a12cc4fc888f0dc627cc2d28e9d19aa1ef2084c10713aa09141d3839d130635144f64107848a1cdc0838983048a04244f785c70966406434489f913d619ac12286c31d86338c3454109820e260c05e8244820f091439b8107058a086c4914107848a12cc4fc888f0dc6152c2b3856d13ea27cc2e081890aa21fec3f387f5106a074c0eb8e9c81c325b433a901080ab041c09d831b01c20914001c00302260dea001c10900aa000c1bd83dd0cda0a9c0ba86bf0d82254c11441758926213c4158dc3099a088a0adc5a504510426084880e82270df409c4109818607041fa831b040e173c8028de305aa0bb417983d50e62055c371838d17b618641f481bb0a72088c122837b093a0f74117871104b608a2083c07b01c103de122823b027103ce1d0828e81c304ec18f822680ab0c7c02a406782ae05e2001c31f000601561fb80338186089a001c31b000600cc06183f500aa019c336824480cf1eac6698b8b00ce0a2c170871f0b62355c13040678f56334c337837b11fa1c7c16c85b1067e1b14197405580660c6c0018fdd0f561dc45c587a905de1ba2019c31b0006334c3d5831f00660a8c017866d04320f8c47e403380060c7c15f831b19a61dc46408b8b0f561ea46d882eb006639fc69e83411d8500ce002830507ea10ec1c581fb0439000e18f822701c208e418f831b060a00cc00180a9090218dc2f880c9048a0dec33683dd05561e44378884f0ec208a2001c03301c2000c1ef831b00aa246c11c83050be209141bd866d07ba2c4c00286e9045e271c44c83b70c6e3bdc11485a50e26213c3c88067163101561ef831b123608e418282ed00aa0d7c1ea8351048a0dec33683dd162608bc17a8b55098208a42d2853b0e2500ce070800307be0c6c48d831f006603cc3708de281e7081c59e8edb05da0bbc17980df0d7a0d7c1ea836d0082091c1b1835116aa25540798ca7182e09e465b40f381be010410382ed07aa0d441af8117185e31c463e84f70451037e10382ed155603ca019c40501922b6426f844115c63a4a001c3df07fa) (ReplayFast.packedGroup 6 0xb6c3bd8259036e2ce42338015032d039620e802506420f7c1d58cd9018e052c4b58249065a17cc53e8c9b01ca119c00a800b1672065e17f872308d201bc2808f610a1213643ac8405000a04b20a5c2410839031e196891b018e052a044c3dd020d017e1f08910807300e40cb8089011e0ec41d781ed03f207cc7b9888f0e6e07d45968ffd0d020d2c02f86b91296093c38d829907aa0fc430f41f59f72216c2238587120907162758d96832f082c104871a81ef13443358dc2810b16240424039875e00e4048822680730c64080822701860fdc1d880070ee2065c0f681f301ee0e6c03f8d111a863694144860b08be1e346c18459089a053c41e83731b3a367c38086230072212a0cbc227000e0ec4147836901860df40e2834681733d1c05c4011875600420b9c19702e507c62b48274805f199c01741358b8a04d20eec10f0855069618583c4833f04ac55c418d83f600920c2c5a308fd05e60058438807f12cc07e4037806e00fa0bac77914ed05c61d582491c9505861138f070be104fe26c84d7044d04be14983e107a904b65798598825317140b841198cda3702084c8c7044903fe0a4822681d3242c03740d180d63d140db408783fa021a065c3a91cf501ee037807a817706e42088d648173143c3e382fa816b0d2c6b3409f9a5a0754637407b80f6089a039c55b00e5026e1d48b4e81330a4c44f83310cf1025e75c8ebb0dee3a9a049c927025a2832045c12d144d021e46c82c0810b163c2f5407d854e109409c407581be0bb4656837e80e70e8c36081090e0500ae2d584db0325004e155853e801f04041228483000f004c0038227001e0f8418c848f200a378c2e78087055e0f8418d82931ed21c542ba88cd17a613f4584401782520fdc1bb4013800e089c007813907c20e941728013075e0a6c0fb805501a203ec1118693002d004e00382270632003c09c81dd07c20454009813b00aa0a4c39a837b010a1b0c1ed872502ea1c543338728802f33cc15c8cf480270b5c00382270632095405c8223099a1a4c5e3400f800e0ec43a0800f0026089c57b813b022a03ec05c82230742095434987ad19d5004e00780070e8207741f0829b121a069402a86110492004a007c0070e8207741f0800f0536243402a8249002e0084009c7210025003e007874104ca00ac08a40678d2608aa015c0071e0e01542e781dd055e19a41d886e704aa0e8464580cb1c59003e003874104ca0ec40ee83e10276045412a802b001e19a41d086e71c5a38cc6758b9f169a191c3408f85129d00ae3a080070172089a00bc8530027089c07d80b904461a4c67e4011865a067a007cf0700aa077439a83b1053e172c08a8255074200ec1bd400786423c1c04b8091001e009403780e906420f84009808b016a02fc0038147002e027c0158b8d08b6336c228844503c6103428c801103d201f2015c02b1bc204ec1878e5f0d26088a015cb0b1db208541dc4017817e01bc19082cd02c2199c290802904ce40ac1ea802b00ce005c6ba4067816a019c2ed402b80de00aa003c0bf016a01bc19080ff002e001c1668667005235ea003c0b501fe01d40978fff017e02ec0378321013e001c3b68073171a18ac2328571081a078a039cfff064201cc584400780de001c5c68ce90d15001e037809320420b2400381e3081a1bdc2b88c1e812733a40f8408b80de0c841658149027e0a547ff80ff00ea022c26c8ae681170b3c5b7862f0c6211a42b8802b881a1faa009c00f004a01bc19083e1002604fc33d824f151a19ec14a80ff00ea0ba42fa802b0ae22242015c40d1cc20c3c09d4013801e03a44218191004a01bc190810107c202ec05a80bf06b60ef415a824f0c0217f42ff876d005616342c285910b960f5419b834f02ae005c28d80ff1e6210347308013061e0eea009c1191cc2004c1078d7f03ea35ba015c7310dea16540ce808b066e00ac1ea408b84122bbc12b809a801f077403780e906420f84149808b0422003c04982d116e202ec12785fd0e1e1c945c780bb049e17fc05a806f030a082400b8f8d0132055c0bc809a830b0c84149824f0bfa1c3c03788c3030a22442b8840d1805003e19083e10cce06346e4863300520524007800b1f1a0cdc44980990c1e126431c4211852601bc19082cb059a02d405f866719421484014870f1f1a1c9434a88490132026c461863102da14da045c29301d20c8404541f1885a119a0eec0c303ba089a0f5c3df0e31043611e86c70ce2297a05bc56903f901de03b810d0ece25cc1498321052202dc1f2825d03e22c1c26e814680ef04343b3897305260c8417d8291016e0f9412e81f100ee084c6ea8e0d032a02a4111822f06f6045417285a70cd60fb4014848d1f1a1f64192874107d20a9c0c381ea83e3219421341eb8ee61e9c5c880cf0422170c11140d5822a095409d40b981720eec06a81ea8157040405540a5814a0f52055c12d0156098a045c9a1011604ac5a141338e6e04ca003c007043e1a7434d8e548267137419e8132835f06240c58a6482670c7c066821c81cf0724618400982fa002467040cd863e03340d78ead0e6e344c20083cb070e0bec6aa873701ce1dc4099861f08c23ee2066c0cd1b7a0c7c7af82d91d5a2ee40f840cd835e3d7c16c8ead0e4203341c383af0c7207c2066c31f035e1c8406d87231ebe)) (q (ReplayFast.packedGroup 6 0x546d18031088a3d6c0a78dab024a40d206bc02d1a86015c0098d9f087e36740188445029e19240e080151b463d6c6d5901d0f921d5c041810f19a240ac0918da70d3636a2016c0131ece367a009c07f002a368c06b8d9d002600b42938d4319362ad4584402d9b4a004c06b8d9d00b60704228814f0232326c6c182790c86366c21b81090faa34443ab802d024a020a08cc07f002a08040fe810981ae367400a8da3009a07a46a185270212369431584511f8d0436092814e8213004c06b8d9d00b601fc0e0810d1b3604242288da4821336bc21780151b4611ac31581190fa2201c1b786fd09de04246d54119886e18fc83d410d8026035c6ce805b038204346d58119026201bc1d8840c8263070402d80d71b3a004c0868dab002a368c113813109ea34440268125022e042c0a78c95092e3342098c0151b460dbc4018da51956114421984cd029d046600a8da309de108c1b78803195610dc3218da5202a360a086c0151b4618d408484ef06de200c65584370c7e36948008da8821301ec3d2401381ae367402d81c1002a368c6d68525206e1f443ea86fb0dee201c3ab8d9b1b5636941b7845109de053c00980f381e603fe092822681e7040403780830d1600b41ae8d108027035c6ce8dad002a368c0e08da508a2053c29290370fa2201c1b784ef0dee36ac31487cf0fde36bc21780130cd2040416a8049085a400423e8da9095e0e7a009c5c50025035e217807f038200546d1841308ca035c26e80f31b5a149481b87d10df636bc4038d9b0cd20dbc2a284f303d23442079c1c101bb0054217807f082611a43238da320ae19646d584f1203a1f1440380dc81af0054217807f082611a40e08da301ae1efc3e28cab100e40dc6d686470cb23d6c6d584f101bb0dbc37e851f0a4e366c34083891a85035e00a842f00fe104c2348da3203a36ac0e080b18c5200546d1865920ae18246d68525206e1f44403836f09de01ec36b4071a0ae36b2034c0fb01f201c431240159b4a00542308c3c802b005422d814e803319b40834015898201fc00c8c95023603fc00c8c95023611246cf84551b3a121400a82c90cb236a431e84af083600d63a3839e802b11246cf85730032325408d84551b3a13043138b6f1b4e3f6400a902311ad00662248d9f006a15b42b984551b3a049400c81c903aa350c68880451f010066018805b01060b043a8875308fa3c8c3f7841900d20e7a00ac1250062130402d807f028e005400c808305821d443a7847d1e4632ac20c8f9b00d3186c2578820806b11246cf84551b3a00c4260805b00fe04941138147002a006404187510e9e3c8c6558f9b098a12bc20c908b1b51006631f86431b5209ac6c14015987a051c0a481d5039234443be8d42802301a401a80110cda005400283050b8e3dcc34686a5104e3b4c00c8b15144d004600a818d00220c7c190800500d2290c54580dd0e6e3dcc15c876d1a0204c433d826b049a1222034c0350cd6001419083050112110c427882b00d100d6002802b006902b60ba81a480d302c47b94035806a06344f38321020e00d40088a2d118e28d201ac4b300090056015800480230c84008800501123dcc346831f005601a418289ff1e3a110a008c005063e00441638a08802300142598005064200ac344400581e60c840808025000a0f640c7826304e6035c02a400581e601bc0128005072e07440848054800b0c84079806f080a1a240028025083a00d41968015060a16941ee8713109a213c428849f0f2200441d68055107208e41ef82e503d62c640af86bf0c3a043405682f8821b16943848307030a0462008c055064203cc0378405002a16941ee8713109e1e44012841d006a0cb427782d7107208e41ef83ab03d61abc5a080110d1a25747e24035804a0b94190806f01e600940a58055006a0f6413180d782a209a201ac015064201bc0798405004a052c1828055051a16941ee8713109e1e4440f8839006a081438483ef108e059c3c981a5045a04345a0868f0d22088409e83290656035a0a5c05505160e5c08481d081e701bc1bd8321029619b400a802500aa107412183b105ae02246848847109a1dcc24f816b02be02b4184861d0b9603cc1478b7b0a6505ae190802504e609a453b81831991052e02a8321011200542d28713109e20ac0a58321060a1a94349826882970154012814b07de0b920a5c055002a169419080890e262d0420e83210112015400a85a50e26211c01284090e120a340b3832502961a4c04d81ee82970f7c2d28713109e1e4415680a9107208e416b84ef07620d941d883df00de04041fe8fef000a0f540a5813f05e9052e31a84b90dae04de30785f681cb06941114015802a08a2063c13b022a0b9413f8306802b015420e80150762198200ac2d7004a10741908015018e0fdc0728411037235e466d80d51ac1039603780e50c9e10143448eb281cb0b5c66d864f080a1a2406a8e44818f0b5c00a802500de0c84063813719b6039420f891b08b210141ac4137804a0b5c00a80c70f320fa416b80d51c5903962718321083a0f7c66c801500de336c2b185cb05e21b5462e862d034e189c6c883cf080a3114098813702d5031e16b841103720fa40638cdb01aa3572063c1b908220fa46b54015883a0f7c0128321065a09241d58cd9018e052c4b580e515fa) (ReplayFast.packedGroup 6 0x1afc15483d5060208e460280ed179500f601982d700aa0f6c0448139007a01dc0b0403d80660f6c09c808906920a4c00382d700aa0f5c1fc8001040e3d7c29a852306aa089c111814310d2126c26682c280670b5c02a900b06f5001600281071ed2001c0008443045e0ecc00ac00700ee0d243b3848301821862002c2d700aa0004336844309261c4c11786bf02b621fc09c8ecd1e0e0c5400282e51ebe2bdc802803d080d001615382d700aa000408a820d030e2cd418381b901761b9c05a400180f60054002813b019a000405782e4800b000400a880f044e0014041804f020e0054019404f802a0dec1728231009e08bc0a88222809f089c0028083002a00041bd83db013608a41138005017e0b5c36e813f08ee1aea019c28d06160dec33682e507de102419d879501c9000600082a6800721d4111400186f6001c083866d0002089c0198003064500ce00a8007020e19b40008161022500060038107075e00140668f070166000409c4015804a089c18c8813054e0ea40198207009e2b6400a83e115d2418457b900506e21fc44ab401590260a9c1d48025044e00cc00a80c90156015c1d58ca8809f204c15383a9004a089c01988bd06f6013c083801502e2044a027c223117a0dec40982a7075200941138033063205c409c83db0d86026c114848b060e155c4528837107a3b4c415849300ce199c027813a8067004402a8033044e0b5c1fb832320c2001c18382a70102378c2ab83a904462a9c2668c6918ce116c6354083992e04e203ec115030e0b92038c30f11b5011e307897510d500f611385cf15ea40146f182af20c201c4414809d0efa011c16b8673018200f445e8055054e0dec0838143063219b4558902b08dd01c615782a720c2089c6f180c3022a01c402a83f705ae1dfc5538a8e80e3089c83082af022a0a9c6f18143010201c4113813b154e2bea038c2af044e173c10382d70ce60c4445e805500e20a9c594807d013202c2038c4751bc603c480281ad055e089c2e78af5117a0a9c041807102de02c61bd82290112026a041c2d700aa0c442109061040e01f459a8b490ac605345c1812f168a041c1bd866d10cd01f6345807d02fa1034646811d1a4d01c623b87c1036219cc04c406f854e220c16040598d423aca000c3150476000202bc227027202046088771037a041a018cc0101dd00b6281817e802b0c4c08340138092125a000c013005a30f400a8da303c20002009c02d187a015c02c8d431b06004c6cd8fa71b49004e0168c3d00b2360c02d8d9f0cae015c6a180151b461bf437d8dab1eba36b2000c02d187a00546d18da500e236b437d86f71b3636ac06c800100263674228843f083e053c6cf90370faa1d5c07940139b4a00546d180711b5a1bdc6d58629005a104c20180d9002a368c0388dad0dee36ac6d2802d187a11140588d9e800303646d2802d187a0b040098d9f088a053c07f8da5005a30f40098d9f087e3674222814f0212350c01880d9002a368c0388dad0dee36ac37d8d9b0002040403780830eaa201c1b780f909de351c68840d99b4a01c46d78001005a03646cf8649087e11146ce814f01ba0b0408481f10cd21f1c0a34109805a30f401880151b4601c46d686fb1b3600040f48d1109e604941b78f65010503766d2843f088a19242d5801520560a5c25140d9802a368c0388dad0dee36ac6d28001005a30f400982c109ae053c8008da9095e05dc4e4407180e2369455a8d9f005a30f406e8d9c80e33694000802d187a00546d1843f1b3a01c46d5901d09e20362038d0571b4900b601684591b4900b6016844d1b4900b66ce8001005a053c00a8da31b3e118c084810d1b5212bc21887cd1e4601c46d586f7082a2d7c6d640719b3e00540168463021200040a7810d1b5212bc21887cf0fde18a40388d9b0d363d6c6d78da70c12181c38b868316ee1b5c23e864f073e040407e4071802a368c37d8070821b367c00a802d08c604246ce8001029e368c6478da7021a36ac37e86f7082a366c6d687bf1b6a32ac76b8d82821b00b400a900108c5042600a8da30c8218fc3218dad1b52360c6da8d9b0dfa40046d540f989e6071c1b7409d813a3eac18880f881af1314496402d88be3692000cda5002a368c2ab851f005a0424226845f0002367c0a785251b5a035c6d787210231035e0488227023e3254003819e805b00546d1851f021a052c0168d430a4e367c22680d7187900b632380151b4600b461e81ed1b361bf47ad8daa821b00546d1851f026200546d185570582135c0a7847d0a9e147c0868d430a4e367c226843f187a367402b8031082e1f243ab8083021e2384668410d802a368c2ab82c109ae16ac28f810d1b561bf46cd83891f6206e2086c64709ae0054358862906c6376c23a88a31f7617e2084cda5002a368c2ab854f0a3e042418e82c1083e16bc0a58647021a350c0af8d9b0dfa415c6d5410d9b4a042400a8da30aae0b0423e854f063a107c6ce8c3d0062105c3e487570a4e015c6cf8083088a04320afcf5907122ebc289414b802a368c28f81319b5a41b42928d4311aa367a084cda5187a005428f80131b3e1924084906d0f02350a084cda5021230f208ccda5058236a400a845908be053c25781ef052e3eec83941098026367c084843f1b3904260168d4300ae004c6cf86490382))) (q (q (ReplayFast.packedGroup 6 0x52023c6bf032600bc5ba817b075e0ec4016814d008e0fcc01980c1018e04340b6850503d2345c439404781e200ca017c17b076205341fb80f1006605340bd83b107ee03c434580c1015604040168c7d022e042c65f801319fd00b601681bd036e02dc0bd814d018211a41d783b100ae351c393802f021e32040f1402f837a06dc05b817b029a03041d781930762015c6a3846d015e0fdc1f8815502de373c1ea80470d1200bc761402d837a06dc05b817b029a030423483af0762015c6a38727005a0fdc1f8815502de373c1ea81c5008f0acc15880470c76202a0e2cc810fd500b6060846d015e06dc0bd81bd016e05341d880571a8e0abc01680d2837b05ec1d88057029a00ce01986c3046906de06081b682f70304100817b036f11a429e811c82f70304100820302a605ec05d816082f70134058817a825302ac2228128810f021c01c81fe836701ec05441af835e2b420d8c9e1043624ba08fc07b023d06b61f0803c834f02bc00880588347169c2d1897c82ef413c0be4133859e068c083402d964600b206bc13309a2035a099c1771255006600c812d942e058c51d41218a9e24ba051cdbd00770ae406a4027804e04b407d402780760f84099802706360a4c5b280a3191e2e3a051c29306362f0c6478522807700ec0998b2306922d0a01dc3e101f6004405786bb16de00ec05180a105a20484014865882431164090419f8162067a0d2c09f03ae30ca0c0c0b500dd01f603e8180833f030c05540d181a223a412c419d8c8e0472048c2af012203ec047c0c70182047c01c808f012205840b3803d0b1206741e583e10da1065e060845f0261064e02080c102c1063e076868a830b02c42004177899a134451241758c5e1e92045c08b0d8a024a0b8c0c10261035e06b892a8047008c09f84450a81015e05880f08063194c018400180ae000202ac055000100f601e8000816f02dc0004025804a00020b7c1c5000105ae83f800082cf07d4000416190b60002034c0690001057e0bb800081a30344000415b8a2e0002042c0850001055611b800082a31d24000412982520002015c02b000100fe01f8000826b04d4000400980120002099c1330001053e4048000829b091c0004023804600020a5c2a30001051e12d80008287073c000413f9b2e000209ec1db000102f605e8000827717a4000413983660002098cfb9000104be4b7800082430484000412d9a360002092c8630001047e3da8000823b223c000411990ee000208ac52b0001044e2db8000821f3554000410d99ba0002084cc9d000103fe0f2800081f3408c00040f7a0320002079c193000103c666f800081db37ec00040eb9a260002074cfdf0001039e7fe800081cb3ed400040dd9f62000206dc6db00010366259800081ab3dcc00040cd9e5a0002063c5c50001030e2b68000818315a400040bf8ace000205dc5a9000102d62b9800081671ce400040b18e6e0002057c4dd000102b626b8000815717bc00040a98bd60002052c5e70001026e2f280008133178c00040898bc20002041c5df000101fe2ee800080fb16b400040418b560002014c0e90a41007e33380290c3e14b40208dc9065a007a02cce6300b23a6203dc5c7000100d6257863f006901de00085ab0c8a1da47638698808b0004022877d02a603447ef8f8080e32ddc440406787be0daa032c521205500d601a8f9a80bb1fdc08886c11175015e48c888e80ab1184295404f809e322442e8b85195d013e13b827d1926321c5c28c9e807b1cdc1fe4015802a04b201dc011029100ce1e18a16804b17143938909120900560528598801f3114003c1070cde0192002c00503aa070c61c400581ce3432001c16313b1000600a8011044e001409d8001001e009417280ad0445000600a8011044e030c1fb82dd06f6001400081150efe173c0018107000e0a9c1d180d50075000e00280150022089c06183f705ba0dec001813a804b060c00a8011044e030c1fb800502760b74802837b0006003a00ac0150272000408a839d20160dec002813b00e2044c01983b2802b001409d8001022a3c1c15380d5061e00f400a877f004a173c6f18e1d044e0bc40408b6f10d22bea00ac0050276000478382a705ca01f402787870ee60052027c0011e0e0a9c03e83df000a04ec18780d507f20e6c143828300fe07840ea8239018e1e646ad8c1f1a42158c4ce403d87be001409d830f000203541fc839b1e0e0a9c805837b022a041c336803d0f121e54413805d050e04f4615822700fe03aa01ec3df20160dec04481070cda00a4002813b051a1c24000811507d63b4c389857d0e760c941ea803d0ff2058201ec10720160dec7698eab045e0f7c002813b051a0224000811507d61c2433687130afa1cec19286f9061e1e3c40f80a91e0e0a9c04d86dd045100ce0038106802b29dc11140058002045400a8139064e00cc01e8005109a3e743d0839d0d860d1402782a703b22292027c033007a001442687a10002045400a8139000e102c0834015806600f4002884f1056013c7af8227044603dc266822f1b86005400c404f85ae01547668f07054e0e6c1ef8033007a0014427882b0f2221347ce88470f4e000408a82e502c201f41f68077020e026c336831504521a94346804f0dc61b9c59d8306809f036c014837902aa1c041e0832504a6) (ReplayFast.packedGroup 6 0x2401e803f000a003c06c800b12520b0449081870072012201fc005001e24ac06c803d03460024238811d0162002c16086f305fe24c42df87f700a61a2c0be8b5b16b21b940d8403d80f602c40a1400980f60364058800b00120bfc0a180468013001400487e50ffa40140c180d9016200f40788039126900f603d8005200a060c058872f001e378c32f811d0dc6036400589310eca16fc05d8e8d007225f2004c07b000a02c4397800f1bc6197c0679005040e1a3408e80d9001624ac47585bf007e03c429c8001031e00240d0400180f6001457b90051bc6081c058872f07be39f4022803d11920c8c818800105a500e6002811d0dc6003c00582c1125200e44974049800a24d2023c005028100e61d18038808b02c45a940438176144a01dc00b043900e603983b50e2100d619c800b02fa1a2c01c812d007628b40198034807728ec01cc039144e19ac268833900660f6c5e88ddc80731b240b183390d16002c0be80b11a7d00d62ad84d11a6634fc04d8d2e805700e40c5818913b500a60028107062e014a011c039039a072463c401f8046276200ec00516e60962008c0050176138c0214005801601bc0578011000a0524058801e800b063400580af002201ec07c80b102620474087802b01b61a2400f8401042e001c00e8004803f02bc05580af08c23a6400f804708c2002c05780350256060402280af002204046808d3703ae39ec024803b08fa016408180291ec6187a024c63d0c863d8c72040358022007c22b80c3017e1184046800b015e052c0c0814501a203341428e83198234dc24281d7144e39ec27b80351d723dac30f403582b2002c0ae883a803f118401a801f0302012c0d380111cc61a7c0e181cb1d6a34dc73d826b0c3e18cc359401f806a011c05f84610302084c024801f009702bc74c401f9a0202bc00884b1035e007c02c404988c206040658db50239011e22584611d150106005806e806b00d46b980ad007335e401a8d7308be30ec01a8d7308b635dc0f0800b058100d601a8d6d098200e4055403b80c2025201ac041187635e402384491ae200d46c0803b0826130402484b1199a012c6b486a1191e35f2025c2f300ed012601a8d8100b600ec23e8d790826130403b812f009235641a987bf0f8632ac3f78f9b073e07743218127199a35841778d688093074c6bc403580b600ec23e8d79095e18fc01a841b024e046c3e68d6919223c8c15e83531ab1011e08a803a808300ec02a8d788077035c0088d690d4235f46bc869f191e360201cc4551af100de03d85988063031c05f8150805f1ac4073402d821203f2011c1631301003e056800e802f0fdc0544013821200cc0f1400f808203ca005c0b50262003c005803901aa03640b080f7007a409c22f804107c21a243b8800704e1003e0058039030900360038cbc801700340078013002e008c03d812501ee035408e81610262043c7e0868101760104057825f01ca00fc0058b2d005a0c64584402d819204840994023875e004c0c24017816200340078469002610041d780eb027a0f2c05c40138162400c0aa8011002e204c8028de301fe066400d801317422c9a009c00f002611ac0568469085a05fc300820316f2413200bc085001e004c23580ad08d2004400b83af00be244410182010192097c1e5804d03360efc05380fb05de302200bc00f002611a4006811d0d0205840b480e48027004c05580bd087a005c0118087023a0ec40068f3300f6050c5f840278c1e2ec2011c3f1075e0ec40aa800d001e07a403c8f671e6218245bc83d50036378c0df815902d6416c04b401b802202841768068802f004c006850f001e080c100815300f23d9c7988017037e053c07f8030802f0e4c1e4891080270034287800f07ee080c100815300f23d9c0098041015a03742368179037e107c010817e802700341fb820100f23cc430386091ece080c0a983f50166143c007801308da01fc04c8017037e081c6f188b70b3213b407b860512ea339a00bc00f00421244077401387ee080400880d71ece003c21e8e8e801f04740098131015a00ec1d78201071e080c45f8f6904920194025800e80270d2c006c013029a030400680bb01ee03a4271844508a201c400d86b102250036060800d015e04c2006c0130182005c1d8800d05d2009c1fb83f102aa008c09480a3006e2f6c4628322804f004c0cb801707620ebc017800d05d204140af814d055e00b40f180cf004e3ebc3fb808b009e0c64608402f8c963e9c8088bf1016d00360098017076200340178b8b016200de0af80c10156008c0648451172500b6082802d20aa03aa017c0130162028a016c0e303c6017401b40178026067400986590c5a03040cb8201035203840a6815f00ca06b40074013802600e40c2801301aa023c179809080270534060817b07620ebc01681910026005c00883f7027e03c42c3868b0fee00943f54017802605c4057817b076200b40c883af029a030400b84e3004a094200bc68b0fee380c730827d18f9004e016819302f60ec41cd814d0182031c080802f008e004c055813b002e1a2c0628049013a034a009c14d02f60ec40168319005e011c0098c630d163f2421e8118802705340bd83b1005a0c64017804703262dd40808117087a042c34580d3002632ca085c0c70176138c078813507e6)) (q (ReplayFast.packedGroup 5 0x418457b900500160e140098005001607040c8824b0f562e2c2fe80211a6e00a400c8e5c80433cc409c401f8022000c8308af7200a06ac6f1820703820f841fc837107aa1fc403080648023003c0018af720c240146f1814f040e070400883e1003a0dc400d83d4803b0ea400e40118006053c007868b000a002c008801d0066077c0d2401d8d1600140058033013d004657b9061200a378c10381c107e20dc4828803e801f000c83090051bc6053c103800503820f7c1d581eb065a325c444807516fa04dc3f64003801e325c01a800f13c2000c002800b008a00e4614400f806a2784002800b001e000c4ec86c5008a30cc0828c2e800700d4001400f8752001400583df06ce0eac196861518022c7c1ca8021103a011457c8f48800b02c400240078d12002c003805c800b00140e0808702f900160438011003a0d7400283ab03822dac7aa9005001e00aa00ec3df07f9004604383df00220ff40e08b6b07be0eac79f82071bc60ffc00d8176802300c405f8023001700b401d81c100b2007c0618011003a002c5c1801f005a00ba005c00b005e23c4036805a8017030c05d80b1023a002c07384530d6e010a017c45d033d007e08e8035007600b401781090096070400e801f08c2015408880b11d710156017804b038200b41ef836701ce2d3434080d50c121ae44b6852f00ce020412684a10501007e01680050076007c1b380b1022a00aa00fc035007627842ad802d0212070400f404b806a00bc01d89e10ab600b408481c1017e012c00fc111003e34ca025c0bf007600b401781c100b20d9c5788166805f070402c8b10805b00d401d81c1005e02fc00889e10ab6047402587a502ea17fc05880d500622e24039802d00c6021465e404b805e02fc076402f807a0474017804b07be015447883ab0162035481383fa80ab0474025802f0076070403581e700aa07aa025d05b0d161e141f180b300f901260a7868b0d121a1c0458033198500ee08e80b1200a378c0e08079174210041c4803a804f009c45b403580920102016c147009604741f087750636065403b806900be0e0c5974009806a0022008c07b00210016002802c802f01ec00b401580f60052045c0050125021e03d8142810b1bac0044081800a12b203fc005120101e60028aa680ef2dd40044073800a2592038c005036901be0028ba680d300140b2406580f6175a030c005164d017e00280c480bb219c004405b800a141a02cc00516e5015600280f480a701ec3b2404f800a2c92026c0051f6d012e03d872e8093086c0044047800a0322022c081001100fe002832280730c64004400b80f60292004c005125a) (ReplayFast.packedGroup 4 0x1040028007000202fc00180f3011204743408ad4800b0014802800303822bdc00080bf0376055c0ac865d0186053c103809b010602b4004806f009e00546de83df0091001e0028001017e378c005800708ce048c06a4007800a401400181c1000202fc1bf80f301ca1a0408e4005800202fc0018005001607040dc80b102e5000601a8003000a002c0e088d901da000408f8071000e003c05d89e10ab6004404286890019004601a8001000e003c05d89e10ab6002c00288f7000623640e081b90b0e00942c583f707660aec4584007821e001400181c10002002c46c811f00e203b40034001823e03b4008800900020f7c1f08047009100066f1820701da002c00288d9000603ac00d83d502ae004c64c8001066d004e0758af71bc6081c005800511ee000c0e0801300fe0ecc15d804c8027002c00288f7000603ac007858711b22bdc0e08131040e378c00d83d506e2009407680110012011c0248355007e037c0288451054900466f1820701da002c00288d911ee02ec0d983f30022004c0ad8027006d004e05d80030382164c2718052802302ec57b82070006070402b837f00a6197468a8742801f0014005801711ed000e01e8003029e003c00e801f0022000c0a7800f0d16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30320 : (runProg 6 (evenMask 217) (s30320,get4 s30320 0) p30320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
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
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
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
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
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
  intro h14 h16 h20 h56 h60 h64 h78 h80 h84 h96 h100 h103 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30320 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z616 u80 80),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R Z6658 u52 52),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u113 Z2508 113),(R Z7553 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z4131 u14 14) u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1006 20),Z5434,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1935,Z6876,Z1935,Z1935⟩,⟨Z2780,(R Z7747 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z353,Z4651,Z353,Z353⟩,⟨(R Z1199 u95 95),Z6002,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2166,(R (R Z7162 u52 52) u64 64),Z2166,Z2166⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨(R Z511 u78 78),(R (R Z4904 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1389,Z6351,Z1389,Z1389⟩,⟨(R u45 Z2307 45),(R Z7394 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 Z795 16),(R (R Z5133 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u100 Z1751 100),(R Z6742 u52 52),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2529 49),Z7574,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4163 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5515,Z1107,Z1107⟩,⟨Z1970,Z6954,Z1970,Z1970⟩,⟨(R u56 Z2856 56),Z7813,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z369,(R (R Z4751 u14 14) u78 78),Z369,Z369⟩,⟨(R u96 Z1241 96),Z6070,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2191,Z7215,Z2191,Z2191⟩,(R u127 Z3242 127)⟩,⟨⟨Z544,Z4932,Z544,Z544⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6410,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2332 45),Z7504,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z5185 u14 14) u78 78),Z926,Z926⟩,⟨(R u100 Z1848 100),Z6799,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2589 49),(R (R Z7622 u52 52) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z4234,Z292,Z292⟩,⟨Z1136,Z5620,Z1136,Z1136⟩,⟨Z2030,(R (R Z7026 u52 52) u64 64),Z2030,Z2030⟩,⟨(R u60 Z2958 60),Z7846,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z401 u80 80),Z4779,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,Z6154,Z1323,Z1323⟩,⟨Z2237,Z7307,Z2237,Z2237⟩,Z3325⟩,⟨⟨Z565,(R Z5021 u103 103),Z565,Z565⟩,⟨(R u29 Z1477 29),Z6474,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z7520,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4015,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z979,Z5245,Z979,Z979⟩,⟨(R u100 Z1864 100),Z6824,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2720 113),(R Z7675 u52 52),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z322,Z4444,Z322,Z322⟩,⟨Z1169,(R Z5817 u103 103),Z1169,Z1169⟩,⟨(R u45 Z2084 45),Z7091,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2998 u124 124)⟩,⟨⟨Z469,Z4836,Z469,Z469⟩,⟨Z1353,Z6238,Z1353,Z1353⟩,⟨Z2269,(R Z7331 u64 64),Z2269,Z2269⟩,Z3382⟩,⟨⟨(R u16 Z583 16),(R (R Z5066 u14 14) u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6573,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2473,Z7537,Z2473,Z2473⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5113 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6674,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z7557,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4136 u14 14) u78 78),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R u20 Z1015 20) u52 52),Z5449,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨Z1943,Z6889,Z1943,Z1943⟩,⟨(R Z2784 u120 120),(R Z7781 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z357,Z4688,Z357,Z357⟩,⟨Z1204,Z6018,Z1204,Z1204⟩,⟨Z2175,Z7174,Z2175,Z2175⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z519,(R (R Z4909 u14 14) u78 78),Z519,Z519⟩,⟨Z1396,Z6366,Z1396,Z1396⟩,⟨(R u109 Z2315 109),Z7492,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3509⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5159 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6752,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z7580,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,(R (R Z4169 u14 14) u78 78),Z247,Z247⟩,⟨Z1117,Z5527,Z1117,Z1117⟩,⟨Z1974,Z6971,Z1974,Z1974⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),Z7824,(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4756 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1266 29),Z6086,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2199,Z7241,Z2199,Z2199⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z548,Z4964,Z548,Z548⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6426 u52 52),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2356 109),Z7508,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),Z5216,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1852 100),(R Z6805 u64 64),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2604 113),Z7635,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4334,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1141,Z5633,Z1141,Z1141⟩,⟨(R u56 Z2038 56),Z7039,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2965⟩,⟨⟨(R Z405 u80 80),(R Z4805 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1335,Z6182,Z1335,Z1335⟩,⟨Z2241,Z7311,Z2241,Z2241⟩,Z3335⟩,⟨⟨(R u16 Z570 16),(R Z5030 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),Z6502,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R Z7525 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),Z5278,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1868 100),Z6832,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2742,(R Z7681 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z329,(R Z4591 u103 103),Z329,Z329⟩,⟨Z1173,Z5845,Z1173,Z1173⟩,⟨(R u109 Z2122 109),Z7095,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3025 u63 63)⟩,⟨⟨(R Z485 u14 14),Z4847,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1357,Z6250,Z1357,Z1357⟩,⟨Z2275,(R Z7342 u64 64),Z2275,Z2275⟩,Z3390⟩,⟨⟨Z594,(R (R Z5088 u14 14) u78 78),Z594,Z594⟩,⟨(R u93 Z1535 93),Z6586,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2483 u80 80),Z7541,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z750,(R (R Z5120 u14 14) u78 78),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6719,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7563 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4143 u14 14) u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u29 Z1057 29),Z5476,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1956,(R Z6931 u64 64),Z1956,Z1956⟩,⟨(R u56 Z2794 56),(R Z7802 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u16 Z361 16),Z4737,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1211 56),Z6034,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2182,Z7203,Z2182,Z2182⟩,(R Z3181 u64 64)⟩,⟨⟨Z533,(R (R Z4915 u14 14) u78 78),Z533,Z533⟩,⟨(R Z1407 u95 95),Z6382,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2321 109),Z7496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u36 36),Z6759,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2554 113),Z7585,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,(R (R Z4182 u14 14) u78 78),Z270,Z270⟩,⟨Z1122,(R Z5560 u103 103),Z1122,Z1122⟩,⟨Z1984,Z6977,Z1984,Z1984⟩,⟨(R u113 Z2921 113),(R Z7835 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z385,(R (R Z4762 u14 14) u78 78),Z385,Z385⟩,⟨(R u93 Z1287 93),Z6118,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z7273,Z2212,Z2212⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z556,Z4982,Z556,Z556⟩,⟨(R u96 Z1451 96),(R Z6446 u64 64),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2361 109),Z7512,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3579⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨Z934,Z5229,Z934,Z934⟩,⟨(R u100 Z1856 100),Z6811,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2614 113),Z7653,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z4348,Z308,Z308⟩,⟨Z1145,(R Z5681 u103 103),Z1145,Z1145⟩,⟨(R u56 Z2046 56),Z7083,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z2990⟩,⟨⟨(R u1 Z421 1),Z4817,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1342,Z6202,Z1342,Z1342⟩,⟨Z2246,Z7315,Z2246,Z2246⟩,Z3352⟩,⟨⟨Z574,Z5037,Z574,Z574⟩,⟨(R u93 Z1494 93),Z6518,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z7529,Z2435,Z2435⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4052 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z991 20),(R Z5290 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u45 Z1873 45),(R Z6842 u52 52),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2752,(R Z7712 u52 52),Z2752,Z2752⟩⟩,⟨⟨Z340,Z4600,Z340,Z340⟩,⟨Z1181,Z5966,Z1181,Z1181⟩,⟨Z2150,Z7115,Z2150,Z2150⟩,(R u127 Z3043 127)⟩,⟨⟨Z499,Z4871,Z499,Z499⟩,⟨Z1368,Z6266,Z1368,Z1368⟩,⟨(R u100 Z2283 100),(R Z7369 u64 64),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3427⟩,⟨⟨Z601,(R (R (R Z5094 u14 14) u78 78) u103 103),Z601,Z601⟩,⟨(R u96 Z1643 96),(R Z6606 u52 52),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2487 u80 80),(R Z7545 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z776 u95 95),(R (R Z5129 u14 14) u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1735 u36 36),Z6726,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2521 113),Z7570,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1082 93),Z5501,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1964,Z6950,Z1964,Z1964⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7807 u52 52) u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z365,Z4744,Z365,Z365⟩,⟨(R u56 (R u20 Z1220 20) 56),Z6054,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2186,Z7207,Z2186,Z2186⟩,(R Z3206 u125 125)⟩,⟨⟨Z539,Z4924,Z539,Z539⟩,⟨(R Z1412 u95 95),(R Z6398 u64 64),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7500 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R (R Z5173 u14 14) u78 78),Z883,Z883⟩,⟨(R u100 Z1800 100),Z6774,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2558 113),Z7615,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z4196,Z283,Z283⟩,⟨Z1131,Z5572,Z1131,Z1131⟩,⟨Z1999,Z7011,Z1999,Z1999⟩,⟨(R u113 Z2934 113),(R (R Z7841 u52 52) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z392,Z4770,Z392,Z392⟩,⟨Z1307,Z6134,Z1307,Z1307⟩,⟨Z2225,Z7284,Z2225,Z2225⟩,(R u96 Z3306 96)⟩,⟨⟨Z561,(R Z4994 u103 103),Z561,Z561⟩,⟨(R u29 Z1470 29),Z6458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R Z7516 u52 52),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3980 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z943 20),(R Z5239 u103 103),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u100 Z1860 100),(R Z6817 u64 64),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7668,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z315,(R Z4390 u103 103),Z315,Z315⟩,⟨Z1154,(R Z5791 u103 103),Z1154,Z1154⟩,⟨(R u100 Z2069 100),Z7087,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z447 65),Z4824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z6221,Z1347,Z1347⟩,⟨(R u60 Z2254 60),(R Z7319 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3373⟩,⟨⟨(R u16 Z578 16),(R (R Z5060 u14 14) u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1505 29),Z6550,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),(R Z7533 u52 52),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4122 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z997 20),Z5305,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 Z1917 109),(R Z6868 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R Z7721 u52 52),Z2770,Z2770⟩⟩,⟨⟨(R Z349 u103 103),(R Z4625 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1193,Z5986,Z1193,Z1193⟩,⟨Z2157,(R Z7151 u64 64),Z2157,Z2157⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z506 u78 78),(R Z4881 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,Z6282,Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R (R Z7387 u52 52) u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3465⟩,⟨⟨Z611,(R (R Z5100 u14 14) u78 78),Z611,Z611⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z6630 u52 52),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u49 Z2503 49),Z7549,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z617 u80 80),(R (R Z5108 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6662 u52 52),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7554 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4132 u14 14) u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u20 Z1011 20) u52 52),Z5437,(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨Z1936,(R Z6877 u64 64),Z1936,Z1936⟩,⟨(R Z2781 u120 120),(R (R Z7758 u52 52) u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z354,Z4667,Z354,Z354⟩,⟨(R Z1200 u95 95),(R Z6006 u52 52),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2170,Z7165,Z2170,Z2170⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z512,(R (R Z4906 u14 14) u78 78),Z512,Z512⟩,⟨Z1390,Z6354,Z1390,Z1390⟩,⟨(R u45 Z2312 45),Z7489,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R Z5136 u14 14) u78 78),(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨(R u100 Z1752 100),Z6743,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2530 49),Z7575,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4164 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5516,Z1108,Z1108⟩,⟨Z1971,Z6959,Z1971,Z1971⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7820 u52 52),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4753 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1250 u84 84) u120 120),Z6074,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2194,(R Z7232 u52 52),Z2194,Z2194⟩,(R u127 Z3243 127)⟩,⟨⟨Z545,Z4935,Z545,Z545⟩,⟨(R u60 Z1423 60),Z6414,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),Z7505,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5213,Z927,Z927⟩,⟨(R u100 Z1849 100),(R Z6800 u52 52),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2591 49),Z7625,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4314,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1137,Z5623,Z1137,Z1137⟩,⟨Z2032,Z7028,Z2032,Z2032⟩,⟨(R u60 Z2959 60),(R Z7847 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z402,Z4782,Z402,Z402⟩,⟨Z1329,(R Z6166 u64 64),Z1329,Z1329⟩,⟨Z2238,Z7308,Z2238,Z2238⟩,Z3327⟩,⟨⟨(R u16 Z566 16),Z5023,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1478 29),Z6478,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2397 45),Z7522,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4019 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,Z5249,Z980,Z980⟩,⟨(R u100 Z1865 100),Z6826,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2726 113),(R (R Z7677 u52 52) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z323,Z4448,Z323,Z323⟩,⟨Z1170,(R Z5823 u103 103),Z1170,Z1170⟩,⟨(R u109 Z2110 109),Z7092,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2999⟩,⟨⟨Z475,(R Z4841 u103 103),Z475,Z475⟩,⟨Z1354,Z6239,Z1354,Z1354⟩,⟨(R u100 Z2270 100),Z7336,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3384⟩,⟨⟨(R u16 Z584 16),(R (R Z5067 u14 14) u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6575,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2475,(R Z7538 u64 64),Z2475,Z2475⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5115 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6678,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z7558,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,(R (R Z4138 u14 14) u78 78),Z178,Z178⟩,⟨Z1042,(R Z5473 u103 103),Z1042,Z1042⟩,⟨Z1945,Z6896,Z1945,Z1945⟩,⟨(R Z2786 u120 120),(R (R Z7786 u52 52) u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4733 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1205 56),Z6022,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2176,Z7181,Z2176,Z2176⟩,Z3158⟩,⟨⟨Z522,(R (R Z4912 u14 14) u78 78),Z522,Z522⟩,⟨Z1400,Z6370,Z1400,Z1400⟩,⟨(R u109 Z2317 109),Z7493,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5160 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z6753,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z7581,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,(R (R Z4170 u14 14) u78 78),Z263,Z263⟩,⟨Z1118,Z5552,Z1118,Z1118⟩,⟨Z1975,Z6974,Z1975,Z1975⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),Z7825,(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z380,(R (R Z4759 u14 14) u78 78),Z380,Z380⟩,⟨(R u29 Z1267 29),Z6094,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2209,Z7243,Z2209,Z2209⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨Z550,Z4970,Z550,Z550⟩,⟨(R u96 Z1440 96),Z6430,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2357 109),Z7509,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),Z5217,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1853 100),Z6806,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2605 113),(R Z7637 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4336,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1142,Z5638,Z1142,Z1142⟩,⟨Z2039,Z7054,Z2039,Z2039⟩,Z2978⟩,⟨⟨Z406,Z4807,Z406,Z406⟩,⟨Z1336,Z6186,Z1336,Z1336⟩,⟨Z2242,Z7312,Z2242,Z2242⟩,Z3339⟩,⟨⟨(R u16 Z571 16),(R Z5031 u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1486 93),Z6506,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7526,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z986 u84 84),Z5283,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1869 100),(R Z6833 u52 52),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2748 56),Z7683,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z331,(R Z4592 u103 103),Z331,Z331⟩,⟨Z1175,Z5954,Z1175,Z1175⟩,⟨(R u109 Z2128 109),Z7096,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 Z3037 127)⟩,⟨⟨Z488,(R Z4868 u103 103),Z488,Z488⟩,⟨Z1358,Z6254,Z1358,Z1358⟩,⟨(R u100 Z2277 100),(R Z7347 u52 52),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3413⟩,⟨⟨Z595,(R (R Z5089 u14 14) u78 78),Z595,Z595⟩,⟨(R u29 Z1564 29),(R Z6599 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2484 u80 80),Z7542,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z5121 u14 14) u78 78),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z7564,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4144 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1070 93),(R Z5483 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,Z6946,Z1960,Z1960⟩,⟨(R u56 Z2797 56),(R Z7803 u52 52),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z362 16),Z4739,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u20 Z1213 20),Z6038,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2183,Z7204,Z2183,Z2183⟩,(R Z3182 u64 64)⟩,⟨⟨Z534,(R (R Z4916 u14 14) u78 78),Z534,Z534⟩,⟨(R Z1408 u95 95),Z6386,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2322 109),Z7497,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3856,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u36 36),Z6761,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2555 113),Z7586,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4183 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1125,(R Z5561 u103 103),Z1125,Z1125⟩,⟨Z1987,Z6979,Z1987,Z1987⟩,⟨(R u113 Z2927 113),(R (R Z7836 u52 52) u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z386,(R (R Z4763 u14 14) u78 78),Z386,Z386⟩,⟨(R u93 Z1292 93),Z6122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2213,Z7275,Z2213,Z2213⟩,(R u127 Z3293 127)⟩,⟨⟨Z557,(R Z4983 u103 103),Z557,Z557⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6447 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2363 109),Z7513,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z936,Z5230,Z936,Z936⟩,⟨(R u100 Z1857 100),(R Z6812 u52 52),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2615 113),(R Z7661 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z309,Z4349,Z309,Z309⟩,⟨Z1146,(R Z5682 u103 103),Z1146,Z1146⟩,⟨(R u56 Z2050 56),Z7084,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z2991⟩,⟨⟨(R u65 Z434 65),(R Z4818 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6206,Z1343,Z1343⟩,⟨(R u60 Z2248 60),Z7316,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3353⟩,⟨⟨Z575,Z5042,Z575,Z575⟩,⟨(R u93 Z1496 93),Z6538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2448 16),(R Z7530 u64 64),(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z992 20),Z5292,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1894,Z6858,Z1894,Z1894⟩,⟨Z2754,(R Z7718 u52 52),Z2754,Z2754⟩⟩,⟨⟨Z343,Z4614,Z343,Z343⟩,⟨Z1184,Z5974,Z1184,Z1184⟩,⟨Z2151,(R Z7122 u52 52),Z2151,Z2151⟩,(R u127 Z3044 127)⟩,⟨⟨Z500,Z4874,Z500,Z500⟩,⟨Z1380,(R Z6270 u52 52),Z1380,Z1380⟩,⟨(R u100 Z2286 100),(R Z7376 u64 64),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3460⟩,⟨⟨Z605,(R (R Z5095 u14 14) u78 78),Z605,Z605⟩,⟨(R u96 Z1645 96),Z6610,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2490 49),(R Z7546 u52 52),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z782 16),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1736 u36 36),Z6734,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2522,Z7571,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1083 93),Z5509,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,Z6951,Z1966,Z1966⟩,⟨(R u56 Z2843 56),Z7809,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z366,Z4745,Z366,Z366⟩,⟨(R u96 Z1229 96),Z6058,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2187,Z7208,Z2187,Z2187⟩,(R Z3207 u125 125)⟩,⟨⟨Z541,Z4928,Z541,Z541⟩,⟨Z1413,(R Z6399 u64 64),Z1413,Z1413⟩,⟨Z2329,Z7501,Z2329,Z2329⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z894 20),(R (R Z5176 u14 14) u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1817 u103 103),(R Z6778 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,(R Z7617 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z285,Z4198,Z285,Z285⟩,⟨Z1132,Z5579,Z1132,Z1132⟩,⟨Z2000,(R Z7015 u64 64),Z2000,Z2000⟩,⟨(R u113 Z2939 113),(R (R Z7842 u52 52) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z395,Z4771,Z395,Z395⟩,⟨Z1316,Z6138,Z1316,Z1316⟩,⟨Z2231,Z7285,Z2231,Z2231⟩,Z3317⟩,⟨⟨Z562,Z4996,Z562,Z562⟩,⟨(R u29 Z1473 29),Z6462,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),Z7517,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z953,Z5240,Z953,Z953⟩,⟨(R u100 Z1861 100),Z6821,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2708 113),Z7671,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z317,(R Z4392 u103 103),Z317,Z317⟩,⟨Z1155,Z5797,Z1155,Z1155⟩,⟨Z2071,Z7088,Z2071,Z2071⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z452 65),(R Z4830 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,Z6223,Z1348,Z1348⟩,⟨(R u60 Z2258 60),Z7320,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3375⟩,⟨⟨Z579,(R (R Z5061 u14 14) u78 78),Z579,Z579⟩,⟨(R u29 Z1507 29),Z6554,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,Z7534,Z2467,Z2467⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4123 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1000 20),Z5422,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1920 u103 103),(R Z6869 u52 52),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R (R Z7722 u52 52) u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z350 u103 103),(R Z4627 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1195 u95 95),Z5990,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2158,(R Z7152 u52 52),Z2158,Z2158⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z507 u78 78),Z4884,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1384,(R Z6290 u64 64),Z1384,Z1384⟩,⟨(R u45 Z2299 45),Z7390,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3467⟩,⟨⟨(R Z612 u80 80),(R (R Z5102 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z6634,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R u49 Z2505 49),Z7550,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5109 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6666 u52 52),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R Z7555 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,(R (R Z4134 u14 14) u78 78),Z172,Z172⟩,⟨(R (R u20 Z1013 20) u52 52),Z5438,(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1937,(R Z6880 u64 64),Z1937,Z1937⟩,⟨(R Z2782 u120 120),Z7761,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4668,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1201,Z6010,Z1201,Z1201⟩,⟨Z2171,(R Z7166 u64 64),Z2171,Z2171⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨Z513,(R (R Z4907 u14 14) u78 78),Z513,Z513⟩,⟨Z1394,Z6358,Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z7490,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u16 Z802 16) u32 32),(R (R (R Z5157 u14 14) u78 78) u103 103),(R (R u16 Z802 16) u32 32),(R (R u16 Z802 16) u32 32)⟩,⟨(R u100 Z1753 100),Z6745,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2532 49),(R Z7577 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4167 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,Z5519,Z1111,Z1111⟩,⟨Z1972,Z6960,Z1972,Z1972⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z7821 u52 52),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4754 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1254,(R Z6078 u52 52),Z1254,Z1254⟩,⟨Z2197,Z7233,Z2197,Z2197⟩,(R u127 Z3245 127)⟩,⟨⟨Z546,Z4957,Z546,Z546⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6418,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2335 45),(R Z7506 u52 52),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R Z5214 u103 103),Z928,Z928⟩,⟨(R u100 Z1850 100),Z6801,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2602 113),(R Z7626 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4316,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1139,(R Z5627 u103 103),Z1139,Z1139⟩,⟨(R u56 Z2033 56),Z7029,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z403 u80 80),Z4801,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1330,Z6170,Z1330,Z1330⟩,⟨Z2239,Z7309,Z2239,Z2239⟩,Z3331⟩,⟨⟨Z567,Z5027,Z567,Z567⟩,⟨(R u29 Z1481 29),Z6486,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2409 109),Z7523,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4020 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z983 u84 84),(R Z5250 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1866 100),(R Z6828 u64 64),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2731 u125 125),Z7679,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z325,Z4464,Z325,Z325⟩,⟨Z1171,(R Z5830 u103 103),Z1171,Z1171⟩,⟨(R u109 Z2115 109),Z7093,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3007 60)⟩,⟨⟨Z479,Z4843,Z479,Z479⟩,⟨Z1355,Z6242,Z1355,Z1355⟩,⟨Z2272,(R Z7337 u52 52),Z2272,Z2272⟩,Z3385⟩,⟨⟨Z585,(R (R Z5068 u14 14) u78 78),Z585,Z585⟩,⟨(R u93 Z1531 93),(R Z6578 u52 52),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2478,Z7539,Z2478,Z2478⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,(R (R Z5118 u14 14) u78 78),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6682,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z7559,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4139 u14 14) u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u29 Z1044 29),Z5474,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,Z6914,Z1948,Z1948⟩,⟨Z2787,Z7789,Z2787,Z2787⟩⟩,⟨⟨Z359,Z4734,Z359,Z359⟩,⟨(R u20 Z1207 20),(R Z6026 u64 64),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2178,Z7183,Z2178,Z2178⟩,(R Z3179 u64 64)⟩,⟨⟨Z525,(R (R (R Z4913 u14 14) u78 78) u103 103),Z525,Z525⟩,⟨Z1402,Z6374,Z1402,Z1402⟩,⟨(R u109 Z2318 109),Z7494,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5163 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z6757,Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R Z7582 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4171 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1119,Z5554,Z1119,Z1119⟩,⟨Z1976,Z6975,Z1976,Z1976⟩,⟨Z2893,(R Z7826 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z382,(R (R (R Z4760 u14 14) u78 78) u103 103),Z382,Z382⟩,⟨(R u93 Z1281 93),Z6106,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z7245,Z2210,Z2210⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨Z551,Z4973,Z551,Z551⟩,⟨Z1442,Z6434,Z1442,Z1442⟩,⟨(R u109 Z2358 109),Z7510,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),Z5220,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1854 100),Z6807,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2612 113),Z7638,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4338 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1143,Z5645,Z1143,Z1143⟩,⟨(R u56 Z2040 56),(R Z7067 u64 64),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z2979⟩,⟨⟨(R u1 Z408 1),Z4808,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,Z6190,Z1337,Z1337⟩,⟨Z2243,Z7313,Z2243,Z2243⟩,Z3341⟩,⟨⟨(R u16 Z572 16),(R Z5034 u103 103),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1487 93),(R Z6510 u52 52),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z7527,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,(R Z5286 u103 103),Z988,Z988⟩,⟨(R u100 Z1870 100),Z6834,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u56 Z2749 56),(R Z7686 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z332,Z4595,Z332,Z332⟩,⟨Z1177,Z5958,Z1177,Z1177⟩,⟨Z2133,(R Z7101 u52 52),Z2133,Z2133⟩,(R u127 Z3038 127)⟩,⟨⟨Z489,Z4869,Z489,Z489⟩,⟨Z1359,Z6258,Z1359,Z1359⟩,⟨(R u100 Z2279 100),(R Z7361 u64 64),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3417⟩,⟨⟨Z599,(R (R Z5090 u14 14) u78 78),Z599,Z599⟩,⟨(R u29 Z1565 29),Z6601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2485 u80 80),Z7543,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z773 u80 80) u95 95),(R (R Z5122 u14 14) u78 78),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1733 u36 36),Z6723,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2518 113),(R Z7565 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,(R (R Z4155 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1076 93),Z5489,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z6947,Z1962,Z1962⟩,⟨(R u127 Z2828 127),(R Z7804 u52 52),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z363,Z4742,Z363,Z363⟩,⟨(R u56 (R u20 Z1214 20) 56),Z6046,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2184,Z7205,Z2184,Z2184⟩,Z3183⟩,⟨⟨Z536,(R (R Z4919 u14 14) u78 78),Z536,Z536⟩,⟨(R Z1409 u95 95),Z6390,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2324 109),Z7498,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u36 36),(R Z6763 u64 64),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2556 113),(R Z7611 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,(R (R Z4184 u14 14) u78 78),Z276,Z276⟩,⟨Z1127,(R Z5564 u103 103),Z1127,Z1127⟩,⟨Z1996,Z6984,Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R (R Z7839 u52 52) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z389,(R (R Z4766 u14 14) u78 78),Z389,Z389⟩,⟨(R u93 Z1293 93),Z6126,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,(R Z7277 u64 64),Z2223,Z2223⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z559,Z4985,Z559,Z559⟩,⟨(R u29 Z1468 29),Z6450,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2381 u78 78),Z7514,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3978 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z941 20),Z5233,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1858 100),Z6813,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2616 113),Z7665,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z310,Z4362,Z310,Z310⟩,⟨Z1147,Z5693,Z1147,Z1147⟩,⟨(R Z2052 u36 36),Z7085,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2992⟩,⟨⟨(R u65 Z440 65),Z4819,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z6210 u52 52),Z1344,Z1344⟩,⟨Z2249,Z7317,Z2249,Z2249⟩,Z3355⟩,⟨⟨(R u16 Z576 16),(R (R Z5058 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z6542,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u16 Z2450 16),Z7531,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4094,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z994 20),Z5296,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u109 Z1905 109),(R Z6862 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R Z7719 u52 52),Z2768,Z2768⟩⟩,⟨⟨Z347,Z4615,Z347,Z347⟩,⟨Z1187,Z5978,Z1187,Z1187⟩,⟨Z2152,Z7124,Z2152,Z2152⟩,(R Z3049 u124 124)⟩,⟨⟨Z501,(R Z4877 u103 103),Z501,Z501⟩,⟨Z1381,Z6274,Z1381,Z1381⟩,⟨(R Z2291 u124 124),(R Z7377 u52 52),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3463⟩,⟨⟨Z606,(R (R Z5096 u14 14) u78 78),Z606,Z606⟩,⟨(R u96 Z1647 96),Z6614,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2494 49),Z7547,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z784 16),(R (R Z5131 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1737,Z6735,Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R Z7572 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,(R Z5513 u103 103),Z1091,Z1091⟩,⟨Z1967,Z6952,Z1967,Z1967⟩,⟨(R u56 Z2844 56),Z7810,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z367 16),Z4746,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1230,Z6062,Z1230,Z1230⟩,⟨Z2188,(R Z7209 u52 52),Z2188,Z2188⟩,(R Z3208 u125 125)⟩,⟨⟨Z542,(R Z4929 u103 103),Z542,Z542⟩,⟨(R u60 Z1417 60),Z6402,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2330 45),Z7502,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z896 20),(R (R Z5178 u14 14) u78 78),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u100 Z1845 100),Z6794,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2575,(R Z7618 u52 52),Z2575,Z2575⟩⟩,⟨⟨Z286,(R Z4222 u103 103),Z286,Z286⟩,⟨Z1133,Z5593,Z1133,Z1133⟩,⟨Z2001,Z7017,Z2001,Z2001⟩,⟨(R Z2942 u125 125),Z7844,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z398,(R Z4776 u103 103),Z398,Z398⟩,⟨Z1321,(R Z6146 u52 52),Z1321,Z1321⟩,⟨Z2235,(R Z7286 u64 64),Z2235,Z2235⟩,Z3319⟩,⟨⟨Z563,Z4997,Z563,Z563⟩,⟨(R u29 Z1474 29),Z6466,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z7518,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3990,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z954,Z5241,Z954,Z954⟩,⟨(R u100 Z1862 100),Z6822,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2714 113),(R Z7673 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,Z4396,Z320,Z320⟩,⟨Z1158,Z5802,Z1158,Z1158⟩,⟨(R u100 Z2074 100),(R Z7089 u52 52),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z2996 u124 124)⟩,⟨⟨Z455,Z4831,Z455,Z455⟩,⟨Z1349,(R Z6230 u64 64),Z1349,Z1349⟩,⟨(R u60 Z2261 60),Z7321,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3376⟩,⟨⟨Z580,(R (R Z5064 u14 14) u78 78),Z580,Z580⟩,⟨(R u29 Z1509 29),Z6558,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2469,Z7535,Z2469,Z2469⟩,Z3675⟩⟩,⟨⟨⟨Z139,(R (R Z4124 u14 14) u78 78),Z139,Z139⟩,⟨(R u20 Z1001 20),(R Z5423 u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1924,(R Z6871 u52 52),Z1924,Z1924⟩,⟨Z2778,Z7725,Z2778,Z2778⟩⟩,⟨⟨(R Z351 u103 103),(R Z4628 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1196 u95 95),Z5994,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2159,(R Z7159 u52 52),Z2159,Z2159⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z508 u78 78),Z4887,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1385,(R Z6291 u64 64),Z1385,Z1385⟩,⟨(R u45 Z2301 45),(R Z7391 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3471⟩,⟨⟨(R Z613 u80 80),(R (R Z5103 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z6651 u64 64),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2506 113),(R Z7551 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5110 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6670 u52 52) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7556 u52 52) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4135 u14 14) u78 78),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u20 Z1014 20) u52 52),Z5441,(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨Z1940,Z6887,Z1940,Z1940⟩,⟨(R Z2783 u120 120),(R Z7762 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z356,Z4687,Z356,Z356⟩,⟨(R u20 Z1202 20),Z6014,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2174,(R Z7171 u64 64),Z2174,Z2174⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨Z518,(R (R Z4908 u14 14) u78 78),Z518,Z518⟩,⟨Z1395,Z6362,Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z7491,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u16 (R Z803 u14 14) 16) u32 32),(R (R Z5158 u14 14) u78 78),(R (R u16 (R Z803 u14 14) 16) u32 32),(R (R u16 (R Z803 u14 14) 16) u32 32)⟩,⟨(R u100 Z1754 100),Z6748,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2549 113),Z7578,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,(R (R Z4168 u14 14) u78 78),Z244,Z244⟩,⟨Z1114,Z5526,Z1114,Z1114⟩,⟨Z1973,(R Z6965 u52 52),Z1973,Z1973⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7822 u52 52) u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z372,(R (R Z4755 u14 14) u78 78),Z372,Z372⟩,⟨(R u29 Z1255 29),Z6082,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z7235,Z2198,Z2198⟩,(R u127 Z3254 127)⟩,⟨⟨Z547,Z4960,Z547,Z547⟩,⟨(R u60 Z1429 60),Z6422,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2337 45),Z7507,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z5215,Z929,Z929⟩,⟨(R u100 Z1851 100),Z6803,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2603 113),(R Z7629 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨Z1140,Z5632,Z1140,Z1140⟩,⟨Z2034,(R Z7030 u64 64),Z2034,Z2034⟩,Z2963⟩,⟨⟨(R Z404 u80 80),Z4804,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1331,Z6178,Z1331,Z1331⟩,⟨Z2240,Z7310,Z2240,Z2240⟩,Z3333⟩,⟨⟨Z569,(R Z5029 u103 103),Z569,Z569⟩,⟨(R u29 Z1483 29),Z6494,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7524,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z984 u84 84),Z5253,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1867 100),Z6831,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2734,Z7680,Z2734,Z2734⟩⟩,⟨⟨Z328,(R Z4590 u103 103),Z328,Z328⟩,⟨Z1172,Z5838,Z1172,Z1172⟩,⟨(R u109 Z2116 109),(R Z7094 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z481 u14 14),Z4844,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1356,Z6246,Z1356,Z1356⟩,⟨(R u100 Z2273 100),Z7341,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3386⟩,⟨⟨Z593,(R (R Z5071 u14 14) u78 78),Z593,Z593⟩,⟨(R u93 Z1533 93),Z6582,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2482,(R Z7540 u52 52),Z2482,Z2482⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z729 16),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6686 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7560 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4140 u14 14) u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u29 Z1056 29),Z5475,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1953,Z6918,Z1953,Z1953⟩,⟨(R u56 Z2791 56),(R Z7797 u52 52),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z360,Z4736,Z360,Z360⟩,⟨(R u56 (R u20 Z1208 20) 56),Z6030,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z2180,(R Z7187 u64 64),Z2180,Z2180⟩,(R Z3180 u64 64)⟩,⟨⟨Z531,(R (R Z4914 u14 14) u78 78),Z531,Z531⟩,⟨Z1406,(R Z6378 u52 52),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z7495 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R Z6758 u52 52),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z7583,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4172 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1121,(R Z5559 u103 103),Z1121,Z1121⟩,⟨Z1983,(R Z6976 u52 52),Z1983,Z1983⟩,⟨(R u49 Z2901 49),(R Z7833 u52 52),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z383,(R (R Z4761 u14 14) u78 78),Z383,Z383⟩,⟨(R u93 Z1286 93),Z6114,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,Z7269,Z2211,Z2211⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z555,Z4977,Z555,Z555⟩,⟨(R u96 Z1445 96),Z6442,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2360 109),(R Z7511 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),Z5226,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1855 100),Z6810,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2613 113),Z7640,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,(R Z4340 u103 103),Z300,Z300⟩,⟨Z1144,Z5675,Z1144,Z1144⟩,⟨(R u56 Z2044 56),Z7082,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2989⟩,⟨⟨(R u1 Z420 1),Z4811,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,Z6194,Z1341,Z1341⟩,⟨(R u60 Z2245 60),(R Z7314 u52 52),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3351⟩,⟨⟨Z573,Z5036,Z573,Z573⟩,⟨(R u93 Z1493 93),Z6514,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7528,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4051 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z990 20),(R Z5287 u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1871,Z6836,Z1871,Z1871⟩,⟨(R u56 Z2750 56),(R Z7706 u52 52),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨Z1180,Z5962,Z1180,Z1180⟩,⟨Z2136,(R Z7112 u52 52),Z2136,Z2136⟩,(R u127 Z3042 127)⟩,⟨⟨Z495,Z4870,Z495,Z495⟩,⟨Z1360,Z6262,Z1360,Z1360⟩,⟨Z2281,Z7367,Z2281,Z2281⟩,Z3422⟩,⟨⟨Z600,(R (R Z5093 u14 14) u78 78),Z600,Z600⟩,⟨(R u29 Z1567 29),Z6603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2486 u80 80),Z7544,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z774 u80 80) u95 95),(R (R Z5125 u14 14) u78 78),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R Z1734 u36 36),(R Z6725 u52 52),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2519 113),Z7567,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4156 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z5494,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z6949,Z1963,Z1963⟩,⟨(R u127 Z2831 127),(R Z7806 u52 52),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4743 u103 103),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 Z1217 56),Z6050,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2185,Z7206,Z2185,Z2185⟩,Z3195⟩,⟨⟨Z537,Z4922,Z537,Z537⟩,⟨(R Z1411 u95 95),Z6394,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2326 109),Z7499,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5172 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1789 u36 36),Z6772,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2557 113),(R Z7612 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,Z4194,Z277,Z277⟩,⟨Z1128,Z5566,Z1128,Z1128⟩,⟨Z1998,(R Z6986 u52 52),Z1998,Z1998⟩,⟨(R u113 Z2933 113),(R Z7840 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z391,Z4769,Z391,Z391⟩,⟨Z1304,Z6130,Z1304,Z1304⟩,⟨Z2224,(R (R Z7282 u52 52) u64 64),Z2224,Z2224⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z560,Z4989,Z560,Z560⟩,⟨(R u29 Z1469 29),Z6454,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z7515,Z2382,Z2382⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3979 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z942 20),Z5238,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u100 Z1859 100),Z6815,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2617 113),(R Z7667 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z314,Z4364,Z314,Z314⟩,⟨Z1148,Z5700,Z1148,Z1148⟩,⟨(R u100 Z2067 100),Z7086,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z446 65),Z4820,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z6214,Z1345,Z1345⟩,⟨(R u60 Z2252 60),Z7318,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3359⟩,⟨⟨(R u16 Z577 16),(R (R Z5059 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1500,(R Z6546 u52 52),Z1500,Z1500⟩,⟨(R u16 Z2453 16),Z7532,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4096,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z995 20),Z5298,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u109 Z1906 109),(R Z6863 u52 52),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R Z7720 u52 52),Z2769,Z2769⟩⟩,⟨⟨(R Z348 u103 103),Z4616,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1190,Z5982,Z1190,Z1190⟩,⟨Z2156,Z7147,Z2156,Z2156⟩,(R u60 Z3055 60)⟩,⟨⟨Z505,(R Z4878 u103 103),Z505,Z505⟩,⟨Z1382,Z6278,Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R Z7382 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3464⟩,⟨⟨Z607,(R (R Z5097 u14 14) u78 78),Z607,Z607⟩,⟨(R u96 Z1650 96),Z6618,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2498 49),Z7548,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 Z786 16),(R (R Z5132 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u100 Z1749 100),Z6736,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2528 49),Z7573,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4162 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z5514,Z1095,Z1095⟩,⟨Z1969,(R Z6953 u52 52),Z1969,Z1969⟩,⟨(R u56 Z2850 56),(R Z7811 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z368 16),Z4749,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u96 Z1235 96),Z6066,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,Z7210,Z2189,Z2189⟩,(R Z3209 u125 125)⟩,⟨⟨Z543,Z4931,Z543,Z543⟩,⟨(R u20 Z1421 20),Z6406,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2331 45),Z7503,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R (R Z5181 u14 14) u78 78),Z908,Z908⟩,⟨(R u100 Z1847 100),Z6798,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2587 49),(R Z7620 u52 52),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z289,(R Z4224 u103 103),Z289,Z289⟩,⟨Z1134,Z5596,Z1134,Z1134⟩,⟨Z2003,(R Z7024 u52 52),Z2003,Z2003⟩,⟨Z2946,(R Z7845 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z400 u80 80),Z4778,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1322,Z6150,Z1322,Z1322⟩,⟨Z2236,(R Z7291 u64 64),Z2236,Z2236⟩,Z3320⟩,⟨⟨Z564,Z5000,Z564,Z564⟩,⟨(R u29 Z1475 29),(R Z6470 u52 52),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2393 45),Z7519,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,Z5242,Z962,Z962⟩,⟨(R u100 Z1863 100),(R Z6823 u52 52),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2719 113),(R Z7674 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z321,Z4402,Z321,Z321⟩,⟨Z1167,Z5809,Z1167,Z1167⟩,⟨(R (R Z2080 u103 103) u120 120),Z7090,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z2997⟩,⟨⟨Z459,Z4833,Z459,Z459⟩,⟨Z1350,Z6237,Z1350,Z1350⟩,⟨(R Z2264 u36 36),(R Z7326 u52 52),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3380⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6570,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2472,Z7536,Z2472,Z2472⟩,Z3677⟩⟩,⟨⟨⟨Z141,(R (R Z4130 u14 14) u78 78),Z141,Z141⟩,⟨(R u20 Z1003 20),Z5424,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1925,(R (R Z6873 u52 52) u64 64),Z1925,Z1925⟩,⟨Z2779,(R Z7726 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z352 u103 103),(R Z4630 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1198 u95 95),Z5998,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2165,(R Z7160 u52 52),Z2165,Z2165⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨(R Z510 u78 78),Z4896,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1388,Z6350,Z1388,Z1388⟩,⟨(R u45 Z2305 45),Z7392,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3472⟩,⟨⟨(R Z614 u80 80),(R (R Z5106 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R Z6654 u52 52),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R u113 Z2507 113),(R Z7552 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30320 ok30320)
