import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s40114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720444884563509310) (lf 8707610890496253411364) (lf 57349)) (node (lf 10773348923200854310916) (lf 864780749122306076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 9371756731943835041836) (lf 12953575599) (lf 12953575599)) (node (lf 679963) (lf 8707529810309797806088) (lf 679963) (lf 679963))) (node (node (lf 13356032135) (lf 3211559) (lf 1044942877501489220) (lf 13356032135)) (node (lf 59926403964941) (lf 963875879145463872) (lf 59926403964941) (lf 59926403964941)) (node (lf 963880284776317062) (lf 9371900864724097204300) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827427) (lf 1098953083654438920) (lf 827427) (lf 827427))) (node (node (lf 945853788350218387) (lf 3342681) (lf 936856480538820676) (lf 945853788350218387)) (node (lf 64324987412501) (lf 112161729380396) (lf 64324987412501) (lf 64324987412501)) (node (lf 112713566560397) (lf 1130537656955863062) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621353597059760200) (lf 7674584206371291693076) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 31338296188951) (lf 13087506460) (lf 9076861061328427384936) (lf 31338296188951)) (node (lf 12416639157) (lf 6715398552731947221016) (lf 12416639157) (lf 12416639157)) (node (lf 102762089264516544363790356) (lf 1130533261190987832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 90165859352608) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1204363) (lf 141304291655872) (lf 7674737337554715590692) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 864785697394393132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389105) (lf 7084369475098456277038) (lf 106115691389105) (lf 106115691389105)) (node (lf 794717) (lf 1107960283042938888) (lf 794717) (lf 794717))) (node (node (lf 13490135177) (lf 3424567) (lf 140751448440912) (lf 13490135177)) (node (lf 6936768500368374268044) (lf 954875284275494988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 1130512367248523272) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1153011673955860492) (lf 1990819) (lf 1990819))) (node (node (lf 117108525670547) (lf 3195235) (lf 1153051260133146692) (lf 117108525670547)) (node (lf 134702859493557) (lf 109963242962996) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376005703) (lf 129749620097051) (lf 6376005703) (lf 6376005703)) (node (lf 7315742765) (lf 8560181044298291658772) (lf 7315742765) (lf 7315742765))) (node (node (lf 84122774184073) (lf 13422362691) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581241) (lf 7822284261949826400280) (lf 1581241) (lf 1581241)) (node (lf 48934106587207) (lf 108857557303323) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975260727) (lf 17181311008) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 828759099599945766) (lf 4630814725)) (node (lf 15637880999) (lf 900818886352863267) (lf 15637880999) (lf 15637880999)) (node (lf 1630403) (lf 9371954891426951331886) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 1044931879700856840) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 7305793459875714990136) (lf 9887652997285959254020)) (node (lf 131403519221927) (lf 1144031961552699459) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 1130533258238197772) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 1062926485121859596) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957683957892) (lf 3195253) (lf 8781695123058330501190) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (node (lf 663625) (lf 1130538757407031332) (lf 663625) (lf 663625)) (node (lf 909419) (lf 82469277925398) (lf 909419) (lf 909419))) (node (node (lf 33537050976269) (lf 17046986878) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564843) (lf 9371720694350722990108) (lf 1564843) (lf 1564843)) (node (lf 135804653068487) (lf 140754334384208) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 1107993268392067104) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3326231) (lf 1044926379995103270) (lf 4764803079)) (node (lf 1044936280432230536) (lf 864791194952532022) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 117111747289221) (lf 7896107283534492270646) (lf 117111747289221) (lf 117111747289221)) (node (lf 106389051217826615441096736) (lf 7674737322161552801800) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1171471) (lf 3359055) (lf 1062950674377670712) (lf 1171471)) (node (lf 105564995961004) (lf 94568469331996) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535388921869) (lf 1130512368053829652) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798663) (lf 8560181040999756775438) (lf 7986798663) (lf 7986798663))) (node (node (lf 14429659287) (lf 3506557) (lf 9076861048134287851600) (lf 14429659287)) (node (lf 135801968320663) (lf 139652339056726) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 138001998282822) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 1153029266813255702) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 122058542596238) (lf 954846689523949592) (lf 122058542596238) (lf 122058542596238)) (node (lf 499741) (lf 7527136358968959959068) (lf 499741) (lf 499741)) (node (lf 53332287332377) (lf 1130538762238869612) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153056760913526968) (lf 127550328864800) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 548871) (lf 141304358887647) (lf 96768029818916) (lf 548871)) (node (lf 15369347237) (lf 918820090991370268) (lf 15369347237) (lf 15369347237)) (node (lf 1564855) (lf 7822284272944942678060) (lf 1564855) (lf 1564855)) (node (lf 1810635) (lf 675614716802023432) (lf 1810635) (lf 1810635))) (node (node (lf 1188963496369373188) (lf 3326247) (lf 936857585956028486) (lf 1188963496369373188)) (node (lf 11068532865973856059428) (lf 1008913531800387648) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1646665) (lf 16845766683) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 8781695088973470040072) (lf 1925349) (lf 1925349))) (node (node (lf 46731190542357) (lf 3473755) (lf 1044942872669519940) (lf 46731190542357)) (node (lf 64325255864341) (lf 139649520484396) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960662733) (lf 11811422235) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908965) (lf 936845489449074708) (lf 1908965) (lf 1908965))) (node (node (lf 48932092846103) (lf 11678277678) (lf 1153055660864077932) (lf 48932092846103)) (node (lf 106115288719513) (lf 7895990173451506008088) (lf 106115288719513) (lf 106115288719513)) (node (lf 117112149942421) (lf 140749836845083) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 936839987327189024) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1153030367264423972) (lf 1597587)) (node (lf 15503515783) (lf 954857689941966892) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 9371765740242601426990) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820701) (lf 7674584199774221926408) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033271307) (lf 3359035) (lf 134152230699096) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 1008918479804039244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 1062946278478807052) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525703317) (lf 3211625) (lf 8707800060372300988486) (lf 117108525703317)) (node (lf 134702859460773) (lf 123157382692916) (lf 134702859460773) (lf 134702859460773)) (node (lf 7449698375) (lf 17181925408) (lf 7449698375) (lf 7449698375)) (node (lf 7315497005) (lf 1044916484390453268) (lf 7315497005) (lf 7315497005))) (node (node (lf 828746454143238280) (lf 13690830915) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 7822320290746845429784) (lf 499755) (lf 499755)) (node (lf 65426915254295) (lf 1130534361642156102) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390070) (lf 101160975794208) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 140749300875302) (lf 13221568645)) (node (lf 15637815461) (lf 918833290969448500) (lf 15637815461) (lf 15637815461)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 828737104132898824) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049483) (lf 3293509) (lf 1153029269094957112) (lf 95118293049483)) (node (lf 131403384971407) (lf 85772107743256) (lf 131403384971407) (lf 131403384971407)) (node (lf 936859236700815496) (lf 1130493675953225742) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676901) (lf 1153051256375050252) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830433718291) (lf 3252619) (lf 9003074066341757288518) (lf 47830433718291)) (node (lf 65425170161703) (lf 116561655005256) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510223437) (lf 1130511269750145062) (lf 6510223437) (lf 6510223437)) (node (lf 909359) (lf 828759098526203926) (lf 909359) (lf 909359))) (node (node (lf 103914386137229) (lf 774708756306296856) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 7822203199355556839452) (lf 2056363) (lf 2056363)) (node (lf 999917328870719638) (lf 138004682096728) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372058511608756486326) (lf 1044943972181000224) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 8781713119864653971494) (lf 2617434119)) (node (lf 7181017131) (lf 900827140072210486) (lf 7181017131) (lf 7181017131)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944727638820388896) (lf 8781541966586139164680) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 11745222791) (lf 3539279) (lf 9076861034940148318264) (lf 11745222791)) (node (lf 7717969971) (lf 105563585773596) (lf 7717969971) (lf 7717969971)) (node (lf 59928820162573) (lf 1130533258775068692) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 9076861011850404134926) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159251) (lf 3408255) (lf 1062977062656868440) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 6715317487938654404632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8929188018558074372242) (lf 138004548419692) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7315726417) (lf 1153035863883120662) (lf 7315726417) (lf 7315726417))) (node (node (lf 53330676293657) (lf 1008895936929988632) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685058221) (lf 7822320292945868685340) (lf 12685058221) (lf 12685058221)) (node (lf 12691792317210438565912) (lf 1130538762373087342) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140753864818872) (lf 135247849783328) (lf 140753864818872) (lf 140753864818872))))) (node (node (node (node (lf 1138821) (lf 9445881521099734106302) (lf 7674674287159932289060) (lf 1138821)) (node (lf 99517413499013) (lf 1008895937198424092) (lf 99517413499013) (lf 99517413499013)) (node (lf 2089151) (lf 9371846803936382615596) (lf 2089151) (lf 2089151)) (node (lf 2056415) (lf 828737101985218568) (lf 2056415) (lf 2056415))) (node (node (lf 1188989885655097350) (lf 3359023) (lf 1071965574777389126) (lf 1188989885655097350)) (node (lf 97318390292645) (lf 954873085252239432) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 1130480481410842632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1153051256106614792) (lf 1925351) (lf 1925351))) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 1107993268392230980) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 109962840309806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 138001863180320) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 7674674278363839266836) (lf 7315742795) (lf 7315742795))) (node (node (lf 31337759285257) (lf 12080930868) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 7527082313574408159256) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 138001863344196) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 107763951239200) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8781587017975575740452) (lf 1409359877)) (node (lf 11879637157) (lf 1144008874291871788) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231119024) (lf 9371810776238875213870) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305045) (lf 7305658325498614562824) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3522875) (lf 1071986465498316908) (lf 11476787339)) (node (lf 61026049810471) (lf 963886874261880899) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745161) (lf 1130538755527983112) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 882782498684698636) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339626117) (lf 3285391) (lf 1153035867104346182) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 112162400469046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12322920481182422974478) (lf 1130511269615927332) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 130307497500845) (lf 8707908119275567382548) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101165338640520) (lf 14228676692) (lf 101165338640520) (lf 101165338640520)) (node (lf 516123) (lf 9371864807339775852568) (lf 516123) (lf 516123)) (node (lf 103366625961301253300994070) (lf 114355115524123) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783987) (lf 140749836845088) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074183301) (lf 3260685) (lf 8707745999584586399782) (lf 11074183301)) (node (lf 12416589961) (lf 963869282075697204) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115941660810297348) (lf 8265042163909842763828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 7305793433487435923464) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093893) (lf 3227975) (lf 8707755016679445807160) (lf 112710479093893)) (node (lf 8781442908838841073806) (lf 100065759117336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 1130531059349127182) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 1107963581577822222) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10256777027746147745798) (lf 3449251) (lf 1044949469739286608) (lf 10256777027746147745798)) (node (lf 93696104730988573316399126) (lf 116561923440716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14027423944) (lf 1130531060959739942) (lf 14027423944) (lf 14027423944)) (node (lf 8523735087) (lf 1107982275423682582) (lf 8523735087) (lf 8523735087))) (node (node (lf 120958896808076) (lf 819744752580083736) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362575917) (lf 7084360458003596869660) (lf 4362575917) (lf 4362575917)) (node (lf 9076798001593970114710) (lf 1130533264412213352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001705) (lf 140750776483872) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10134560903) (lf 3244321) (lf 101166881636408) (lf 10134560903)) (node (lf 15772000427) (lf 954870335600754742) (lf 15772000427) (lf 15772000427)) (node (lf 5839069255) (lf 8265096213702441074752) (lf 5839069255) (lf 5839069255)) (node (lf 123709958095056) (lf 936823495189987336) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5570207763) (lf 3359063) (lf 7674737355146901635140) (lf 5570207763)) (node (lf 12282388627) (lf 117658213859356) (lf 12282388627) (lf 12282388627)) (node (lf 100344827885064449117683724) (lf 140754333892628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 828743699054985236) (lf 16040911047) (lf 16040911047))) (node (node (lf 14429905047) (lf 3539327) (lf 140753058463832) (lf 14429905047)) (node (lf 35737953558581) (lf 6420241640352802766872) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135158293) (lf 17181311003) (lf 64327135158293) (lf 64327135158293)) (node (lf 202317522337872) (lf 140747555405846) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 319523) (lf 1144021517937393688) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 6715398563727063498796) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 140754334695542) (lf 778333) (lf 778333)) (node (lf 208914994790492) (lf 140753058463776) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1138823) (lf 17249067233) (lf 7674728330355460833316) (lf 1138823)) (node (lf 10846928735012479320070) (lf 783720904101576748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11806208975238779568160) (lf 7084360467899201519662) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1126021967398977738) (lf 74772696530952) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 13490004103) (lf 3375413) (lf 1044949474571255888) (lf 13490004103)) (node (lf 130304007577765) (lf 1144024264971190339) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745223) (lf 1130494775062216712) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 936825693675978764) (lf 1990891) (lf 1990891))) (node (node (lf 86321931657363) (lf 3490145) (lf 1153049061109858372) (lf 86321931657363)) (node (lf 134702322573477) (lf 123156980039726) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132620) (lf 138002668584992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 7305793440084505690132) (lf 16040943787) (lf 16040943787))) (node (node (lf 48930482233353) (lf 12886237248) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622745) (lf 7822239225953552613400) (lf 12416622745) (lf 12416622745)) (node (lf 1098995421161226388) (lf 1130537660042870852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547829) (lf 127555160834080) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1044925280483475492) (lf 2483134469)) (node (lf 12416589991) (lf 819754099167117364) (lf 12416589991) (lf 12416589991)) (node (lf 581699) (lf 8265060175009817395246) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 828759097586679816) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740957888523) (lf 3440961) (lf 140753461706862) (lf 24740957888523)) (node (lf 11142328850567594852390) (lf 1144030862041055299) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035271) (lf 1130494775330652172) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1153030365653811212) (lf 7852564517) (lf 7852564517))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 1098987168514900038) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 139650191573046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 1130531060825522212) (lf 1712209) (lf 1712209)) (node (lf 130307833036972) (lf 1153051256911921172) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 221195) (lf 14362894422) (lf 221195) (lf 221195)) (node (lf 1548467) (lf 6641602571436743295004) (lf 1548467) (lf 1548467)) (node (lf 103367511432038389123694614) (lf 1130533262801600592) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 1044942872669356064) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3195157) (lf 8560181054193896308774) (lf 1105927)) (node (lf 828759099600830600) (lf 1008913530995081268) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713432342661) (lf 7379562420672666271798) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 8707745983091911983112) (lf 1843297) (lf 1843297))) (node (node (lf 918820095354028164) (lf 3375437) (lf 8707800052675719594040) (lf 918820095354028164)) (node (lf 11879702701) (lf 116558433779736) (lf 11879702701) (lf 11879702701)) (node (lf 13758980235) (lf 96766955577364) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 7305793436785970806798) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615582834835) (lf 3391869) (lf 140751447720016) (lf 100615582834835)) (node (lf 135802102669463) (lf 117661971955796) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 1130538757541249062) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 7305793441184017317910) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12751913102) (lf 900803493190197272) (lf 12751913102) (lf 12751913102)) (node (lf 4094074909) (lf 7084369465202851627036) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348809) (lf 140754334580840) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248985273) (lf 1071971067906097184) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 140749837828152) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 900825483422752832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 7896161336625625464904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140752589652176) (lf 1153035862943596552) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 14161191059) (lf 3490135) (lf 8781541999571487998020) (lf 14161191059)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 114912724082885) (lf 82469277884438) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 81369766297620) (lf 15503777959) (lf 15503777959))) (node (node (lf 13745439023113) (lf 10201096216) (lf 140753326932056) (lf 13745439023113)) (node (lf 1405154423445291032) (lf 7527046284777389129752) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48933972254741) (lf 1130512370469748792) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103080490516530) (lf 96768029392928) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1466531) (lf 810733699330375708) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 7084360466799689891884) (lf 4228309039) (lf 4228309039)) (node (lf 778323) (lf 5534689829625983565832) (lf 778323) (lf 778323)) (node (lf 1711431637323710524) (lf 140753461166112) (lf 1711431637323710524) (lf 1711431637323710524)))))) (node (node (node (node (node (lf 155653) (lf 1720444884026638398) (lf 828759099465728036) (lf 155653)) (node (lf 10773348927598900822020) (lf 864776894858919964) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581247) (lf 7084369473998944649260) (lf 1581247) (lf 1581247)) (node (lf 12765570287955020955674) (lf 8781316786604770230280) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 1122313) (lf 3227943) (lf 1098986073030033476) (lf 1122313)) (node (lf 33538124849165) (lf 963877535526600768) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035937878814244998) (lf 137997836312584) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942183) (lf 1107960283043397640) (lf 942183) (lf 942183))) (node (node (lf 1220629) (lf 3359067) (lf 8560226106682844512324) (lf 1220629)) (node (lf 33538930286629) (lf 116559775957036) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510062301381) (lf 140754333909014) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 8707601874500905631764) (lf 15638257865) (lf 15638257865))) (node (node (lf 48930482233367) (lf 11544059948) (lf 9076870070726705397868) (lf 48930482233367)) (node (lf 101717107974297) (lf 7084333434206809341976) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762974726248130400632852) (lf 1130534360702631992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1107975676205760544) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335435) (lf 3162371) (lf 891802892078989348) (lf 1335435)) (node (lf 12282355879) (lf 864785690951942188) (lf 12282355879) (lf 12282355879)) (node (lf 141300197744817) (lf 7527091332868290822190) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321693) (lf 140746615422984) (lf 6510321693) (lf 6510321693))) (node (node (lf 900803497552822404) (lf 3178809) (lf 127555160834136) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 963882476215304259) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 1130517864806744072) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 1153012773467504652) (lf 1597603) (lf 1597603))) (node (node (lf 117110136283283) (lf 3260771) (lf 1153055658179723332) (lf 117110136283283)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449747527) (lf 138004547862560) (lf 7449747527) (lf 7449747527)) (node (lf 59930564993069) (lf 8707754996888236507156) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 101715094462613) (lf 13423370312) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 7896071238244798824472) (lf 12953526425) (lf 12953526425)) (node (lf 65426915254355) (lf 138001997561926) (lf 65426915254355) (lf 65426915254355)) (node (lf 65428660084791) (lf 882806686598234144) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 882802295128490022) (lf 9463472261)) (node (lf 15637733513) (lf 900818892459933748) (lf 15637733513) (lf 15637733513)) (node (lf 1663171) (lf 7379517383576880857140) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 140749300629512) (lf 794719) (lf 794719))) (node (node (lf 9887797112474035109892) (lf 3178821) (lf 7674728341350577111096) (lf 9887797112474035109892)) (node (lf 105015240155279) (lf 1144031966183538774) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 1130537656284774412) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 1071933684510818316) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957885309060) (lf 3277173) (lf 9003056051943247773766) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 123158187999296) (lf 65424767508519) (lf 65424767508519)) (node (lf 794705) (lf 140754334023716) (lf 794705) (lf 794705)) (node (lf 7449960495) (lf 1107967979624333334) (lf 7449960495) (lf 7449960495))) (node (node (lf 85837127663781805736280084) (lf 17046683715) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2056383) (lf 6715398554930970476572) (lf 2056383) (lf 2056383)) (node (lf 122609976533143) (lf 127550328864795) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421719) (lf 140750642249760) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1543626759) (lf 3424537) (lf 1062940778773020710) (lf 1543626759)) (node (lf 1044936280432214152) (lf 864791188510081078) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125907840311429) (lf 9371846809433940754486) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517664) (lf 891787498916200456) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 3154239495) (lf 3408207) (lf 1071957873766629432) (lf 3154239495)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 1130517865612050452) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 1044913185855569934) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834823) (lf 3539325) (lf 1153051260938453072) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 138002669371472) (lf 16309215443) (lf 16309215443)) (node (lf 7449976937) (lf 891795195497594902) (lf 7449976937) (lf 7449976937))) (node (node (lf 35736342732825) (lf 954870333587488792) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559221) (lf 7822284264148849655836) (lf 12953559221) (lf 12953559221)) (node (lf 48933972287513) (lf 140753326931995) (lf 48933972287513) (lf 48933972287513)) (node (lf 140753999134904) (lf 129749620555808) (lf 140753999134904) (lf 140753999134904))))) (node (node (node (node (lf 155659) (lf 140204310388959) (lf 1062946280089419812) (lf 155659)) (node (lf 12148056197) (lf 918841536836894748) (lf 12148056197) (lf 12148056197)) (node (lf 17114325175) (lf 9371810775139363586092) (lf 17114325175) (lf 17114325175)) (node (lf 2056413) (lf 8707538817509052563464) (lf 2056413) (lf 2056413))) (node (node (lf 9740205143286557491204) (lf 3375405) (lf 108863463030854) (lf 9740205143286557491204)) (node (lf 11068532857727317475340) (lf 1144019866924638272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120453701) (lf 138004682096667) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 9076842994153359736840) (lf 1990885) (lf 1990885))) (node (node (lf 46732801155093) (lf 3490139) (lf 1062957271447437380) (lf 46732801155093)) (node (lf 64325524299813) (lf 98967723868206) (lf 64325524299813) (lf 64325524299813)) (node (lf 130306155323533) (lf 16845766688) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908937) (lf 96766956077076) (lf 1908937) (lf 1908937))) (node (node (lf 18143619751945) (lf 11677491246) (lf 1153056760375722092) (lf 18143619751945)) (node (lf 12953526455) (lf 9371729699350954491928) (lf 12953526455) (lf 12953526455)) (node (lf 134704470319253) (lf 140754334187576) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679253) (lf 91265370996768) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 936838888352776228) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 954857684640227372) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 7527136368864564609070) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 761933) (lf 8707601867903835865096) (lf 761933) (lf 761933))) (node (node (lf 9597722763) (lf 3391803) (lf 135251742343256) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1144026463994478659) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 1130533257969762312) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 140749300662284) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516071190661) (lf 3260777) (lf 8781587036667273412678) (lf 99516071190661)) (node (lf 134702859460757) (lf 139650057355316) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449665551) (lf 1130494776941264932) (lf 7449665551) (lf 7449665551)) (node (lf 7315693613) (lf 1062930883168370708) (lf 7315693613) (lf 7315693613))) (node (node (lf 84122707067016) (lf 13691805772) (lf 84122707067016) (lf 84122707067016)) (node (lf 499739) (lf 8265042148516679974936) (lf 499739) (lf 499739)) (node (lf 65426781003847) (lf 1130537660177088582) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798732086116386258998) (lf 1062950674377408544) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 1153022670817132582) (lf 10000375941)) (node (lf 12416491657) (lf 918841538447507508) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115943860034904130) (lf 7896071253637961613364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1040479) (lf 8707691939896383438856) (lf 1040479) (lf 1040479))) (node (node (lf 112710479093899) (lf 3342661) (lf 7674737348549831868472) (lf 112710479093899)) (node (lf 131403384938639) (lf 94568200896536) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 1130494775464869902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547845) (lf 1153055654421626892) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447000599) (lf 3277175) (lf 9076861042636729712710) (lf 47832447000599)) (node (lf 65424633159703) (lf 117661166649416) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223433) (lf 1130512369261789222) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324271) (lf 891809493309505558) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 103364630315148) (lf 774702703288090648) (lf 103364630315148) (lf 103364630315148)) (node (lf 1126004373065187498) (lf 7895990175650529263644) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1108007568553951382) (lf 138005084799064) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001717) (lf 1071965570347876384) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 9076861025044543668262) (lf 4764917767)) (node (lf 7181033515) (lf 918834384642531382) (lf 7181033515) (lf 7181033515)) (node (lf 8412670170696942895236) (lf 7822338327135587500096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490641) (lf 9002902895471056437256) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 95667109314694) (lf 3375445) (lf 1153051259327840312) (lf 95667109314694)) (node (lf 12282405043) (lf 109961632350236) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 1130534358286712852) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 675621310113693716) (lf 15638257863) (lf 15638257863))) (node (node (lf 14429642899) (lf 3441023) (lf 1071984262045827160) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 7379400274593406222360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 138004682637422) (lf 1744981) (lf 1744981)) (node (lf 1657385143260479568) (lf 1044917583902081046) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1297071879269613592) (lf 1008889885857701912) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12685058205) (lf 7896125283639350624284) (lf 12685058205) (lf 12685058205)) (node (lf 12691760790363645214744) (lf 140754334629998) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089211) (lf 17180590112) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 9445881521099733975230) (lf 8707691955289546227748) (lf 1204357)) (node (lf 125906229502117) (lf 1008892084880957468) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7896125292435443646508) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 882780298318970888) (lf 1728715) (lf 1728715))) (node (node (lf 1188989885655097348) (lf 3408175) (lf 1107994371796418630) (lf 1188989885655097348)) (node (lf 97318390292621) (lf 963880277192015939) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852103) (lf 1130481580922486792) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887))) (node (node (lf 83418980840616371656237074) (lf 3408225) (lf 140750642413636) (lf 83418980840616371656237074)) (node (lf 101716973740197) (lf 112161863598126) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132676) (lf 108856349032475) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 828743701202665492) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945329673) (lf 12080144436) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 7822230218754297856024) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653364932) (lf 1130531062973005892) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662549) (lf 108863462883360) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 9002947946860493013028) (lf 2483101701)) (node (lf 12416508069) (lf 819750800632234030) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620096901296) (lf 7896107279136445759534) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101305037) (lf 747672310840082440) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624270987) (lf 3350935) (lf 1099008063262589036) (lf 13624270987)) (node (lf 34637770711055) (lf 963886881576763476) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614661) (lf 140754333794312) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 8560172032700990390284) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525670533) (lf 3375473) (lf 1044943972181147718) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 116560447045686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12322920488879407054862) (lf 1130512369127571492) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130307833233612) (lf 8781695095570539806740) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 101165338624136) (lf 14362001443) (lf 101165338624136) (lf 101165338624136)) (node (lf 417835) (lf 9371900836136794882072) (lf 417835) (lf 417835)) (node (lf 103367511432038939215151126) (lf 138002668650576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 891820483057057824) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 3244303) (lf 1153029267886997542) (lf 13221666949)) (node (lf 15637881009) (lf 963877534721294388) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115943859833552900) (lf 9371846808334429126708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114587351) (lf 7674728314962298044424) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552835717) (lf 3260743) (lf 8781541992974418231352) (lf 112711552835717)) (node (lf 8781505959783715651726) (lf 105563317338136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 630859) (lf 140754333843470) (lf 630859) (lf 630859)) (node (lf 1892455) (lf 7674584203072756809742) (lf 1892455) (lf 1892455))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 1062963868517204048) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 117661435084876) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034097868) (lf 1130533259983028262) (lf 15034097868) (lf 15034097868)) (node (lf 140203773485231) (lf 140749300744214) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 990895282651824268) (lf 819738699561877528) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362575901) (lf 7379508363183486566428) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348821) (lf 1130534363923857512) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001657) (lf 114355115524128) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 1062950678941237304) (lf 11208302727)) (node (lf 11745452171) (lf 1144014371850010678) (lf 11745452171) (lf 11745452171)) (node (lf 6912811079) (lf 9371900858127027437632) (lf 6912811079) (lf 6912811079)) (node (lf 140752589668572) (lf 8560226073697495678984) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 891820484265033796) (lf 82814444134824463330082835)) (node (lf 16308953267) (lf 123155772080156) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947084) (lf 1130493676490096662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 882786895388737556) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026202252887867526) (lf 117660831105059) (lf 1071986461069115480) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 6715389545532692463640) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133264076869) (lf 17181925552) (lf 51133264076869) (lf 51133264076869)) (node (lf 202317388120144) (lf 8707908120375079010326) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1351843) (lf 774708756574732316) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7527055302971760164908) (lf 4362592311) (lf 4362592311)) (node (lf 761939) (lf 1152998479547695112) (lf 761939) (lf 761939)) (node (lf 208914994790460) (lf 1108015258624950304) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 882795692824231972) (lf 1204359)) (node (lf 10847144912193109418018) (lf 810742501865848876) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1441187619047702560) (lf 7527082325669036064814) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810525) (lf 1044909887320227848) (lf 1810525) (lf 1810525))) (node (node (lf 10268778629) (lf 3424565) (lf 1062963873080770640) (lf 10268778629)) (node (lf 103915728511117) (lf 1144024269602144328) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 138000521560072) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 1062926485121400844) (lf 1925315) (lf 1925315))) (node (node (lf 99516071190675) (lf 3514795) (lf 8781713136357328388164) (lf 99516071190675)) (node (lf 134702322573461) (lf 139649654702126) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854107422429315212) (lf 5905842203) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 882786896731209748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48932092911641) (lf 12885450816) (lf 48932092911641) (lf 48932092911641)) (node (lf 1515701) (lf 9371765728147973521432) (lf 1515701) (lf 1515701)) (node (lf 9003002017000365523092) (lf 1130538759554515012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 129754184122400) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 140748494929956) (lf 4630618117)) (node (lf 11879637129) (lf 878301994975412276) (lf 11879637129) (lf 11879637129)) (node (lf 614467) (lf 9371864819434403758126) (lf 614467) (lf 614467)) (node (lf 14832738461) (lf 882802293115224072) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932939) (lf 3473729) (lf 1108019660563857524) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 1144030866671910996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614601) (lf 1130504670935449612) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 8707800028486463782924) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822122132367603810436) (lf 3506545) (lf 1107994367903858758) (lf 7822122132367603810436)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1130533259848810532) (lf 6510223437) (lf 6510223437)) (node (lf 1067481769849749676) (lf 1153055654958497812) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1286173) (lf 15033720928) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 6715389547731715719196) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 1130534362313244752) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 1062957271447273504) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 8707755006783841157158) (lf 1006706695)) (node (lf 1044936280432230564) (lf 1144013272338382900) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377215173) (lf 7527136373262611120182) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018337) (lf 9002893888271801679880) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828891447050372) (lf 3391821) (lf 9076734934150581715000) (lf 918828891447050372)) (node (lf 106114751783085) (lf 117657945423896) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772246155) (lf 138000521658388) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 882783598196326414) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879251) (lf 3416479) (lf 8707908152260916215888) (lf 118207768879251)) (node (lf 100617327796375) (lf 123159530176596) (lf 100617327796375) (lf 100617327796375)) (node (lf 7718232147) (lf 140754334040102) (lf 7718232147) (lf 7718232147)) (node (lf 131407344877742) (lf 882787996242837526) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14899396750) (lf 900827138058944536) (lf 14899396750) (lf 14899396750)) (node (lf 499765) (lf 7527091322972686172188) (lf 499765) (lf 499765)) (node (lf 53332287348761) (lf 1130534364192292972) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443580601) (lf 1098992666072973344) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 891820490170613828) (lf 13355835527)) (node (lf 1417261) (lf 900827140743299136) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8265105225299742343240) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 1044909887320686600) (lf 843877) (lf 843877))) (node (node (lf 12013723795) (lf 3178841) (lf 9002902928456405270596) (lf 12013723795)) (node (lf 31339638579237) (lf 100067101294636) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323595) (lf 137998776336406) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266164902) (lf 1062930883167911956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31337759301653) (lf 13087473688) (lf 140753863868504) (lf 31337759301653)) (node (lf 1405158271937331224) (lf 7895981166252251250712) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 64327403610133) (lf 1130517868027969592) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 828752495148040224) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 878300893853155356) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 7379508371979579588652) (lf 8523341879) (lf 8523341879)) (node (lf 778315) (lf 666607513789169672) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 1108019656671526944) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90119) (lf 14093884494345342271550) (lf 882802294994272292) (lf 90119)) (node (lf 12148121765) (lf 878307490923020316) (lf 12148121765) (lf 12148121765)) (node (lf 17114341567) (lf 7822239236948668891180) (lf 17114341567) (lf 17114341567)) (node (lf 1827037) (lf 1153002877594271752) (lf 1827037) (lf 1827037))) (node (node (lf 40133852209159) (lf 3260711) (lf 1107993272284790852) (lf 40133852209159)) (node (lf 59926403915789) (lf 1008911880586788928) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 137998641618964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 140746615881736) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004465171) (lf 3391835) (lf 8707800059272789360708) (lf 29139004465171)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323589) (lf 137999715434528) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908967) (lf 828759098391986196) (lf 1908967) (lf 1908967))) (node (node (lf 31337759301641) (lf 11543273516) (lf 1153052362329145452) (lf 31337759301641)) (node (lf 12416639157) (lf 7379481339386699038744) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726246480931749908) (lf 1130537659237564472) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 96768163627040) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597579) (lf 3187075) (lf 8560181053094384680996) (lf 1597579)) (node (lf 15503581351) (lf 900827139401121836) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 7822239238048180518958) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241820749) (lf 7231862342004387381256) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3211577) (lf 129754184122456) (lf 1138699)) (node (lf 8707655931444491223180) (lf 963882483530252364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 74772696489992) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 936845488912203788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321931657349) (lf 3309923) (lf 936857580050448454) (lf 86321931657349)) (node (lf 134702591025317) (lf 116560312827956) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436399631) (lf 138004682096672) (lf 5436399631) (lf 5436399631)) (node (lf 893005) (lf 9002947938064399990804) (lf 893005) (lf 893005))) (node (node (lf 101715094462601) (lf 13690830883) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515673) (lf 8265006119719660945432) (lf 1515673) (lf 1515673)) (node (lf 65426915254343) (lf 1130531063107223622) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 891813885987192864) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 96768164036646) (lf 10000343173)) (node (lf 12416589989) (lf 900818886352986164) (lf 12416589989) (lf 12416589989)) (node (lf 1728707) (lf 7527091336166825705524) (lf 1728707) (lf 1728707)) (node (lf 8523620447) (lf 7231952413996934955016) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 882806687940509752) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 1144037459110920259) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 140754333827084) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 140746884317196) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3162487) (lf 9076843028238220197958) (lf 1237015)) (node (lf 65424767508503) (lf 139650862661696) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395977) (lf 138000521805862) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040495) (lf 7674584207470803320854) (lf 1040495) (lf 1040495))) (node (node (lf 85837127663781805736280076) (lf 17047249022) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1466539) (lf 7084333436405832597532) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 138004279394392) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323415) (lf 936857579513495584) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 140748629147686) (lf 2617368583)) (node (lf 1400875) (lf 900819991971561526) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 9371864823832450269238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600452128) (lf 8560181037701221892104) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1215997189164187654) (lf 3457359) (lf 140749837107256) (lf 1215997189164187654)) (node (lf 3691421747) (lf 98966515908636) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 137998642118676) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 1062927584633487374) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879239) (lf 3359103) (lf 1153052360450097232) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 6420169582758764707864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 16845766744) (lf 14430134419) (lf 14430134419)) (node (lf 7449976913) (lf 8560181045397803286550) (lf 7449976913) (lf 7449976913))) (node (node (lf 53328528777241) (lf 963859940656201752) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559213) (lf 7896071240443822080028) (lf 12953559213) (lf 12953559213)) (node (lf 53332287234073) (lf 140754334613612) (lf 53332287234073) (lf 53332287234073)) (node (lf 135256306679992) (lf 130849266401312) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310388927) (lf 1107982276363206692) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 954852741669879836) (lf 15369412773) (lf 15369412773)) (node (lf 1564847) (lf 7527172396562072010796) (lf 1564847) (lf 1564847)) (node (lf 1827027) (lf 8781325793804024987656) (lf 1827027) (lf 1827027))) (node (node (lf 1188989884648439812) (lf 3391789) (lf 1044943977013116998) (lf 1188989884648439812)) (node (lf 11068532865973856059404) (lf 1144021520621748288) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964805) (lf 138005084799003) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 9003074032256896827400) (lf 1876163) (lf 1876163))) (node (node (lf 46732801187861) (lf 3539291) (lf 1071964470836396100) (lf 46732801187861)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 138001057775648) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 1044931880506163220) (lf 1925227) (lf 1925227))) (node (node (lf 31338296188949) (lf 13087653934) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416639129) (lf 6715425574329711493144) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206597) (lf 1130512371275055172) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679221) (lf 1107976775717404704) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1089541) (lf 3285391) (lf 8560226089090658467876) (lf 1089541)) (node (lf 127005875364007) (lf 963864889196724268) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 7822284274044454305838) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241755165) (lf 1153011673687425032) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476770955) (lf 3440955) (lf 17181311064) (lf 11476770955)) (node (lf 1433647) (lf 1144026468625399884) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 1153022669072302092) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108257235077) (lf 3309929) (lf 9002947965552190685254) (lf 117108257235077)) (node (lf 134702322458773) (lf 105565330604086) (lf 134702322458773) (lf 134702322458773)) (node (lf 12322920488879407054918) (lf 138000521789476) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315497005) (lf 1071938082557329428) (lf 7315497005) (lf 7315497005))) (node (node (lf 101165338640532) (lf 14228414548) (lf 101165338640532) (lf 101165338640532)) (node (lf 516147) (lf 7822338305145354944536) (lf 516147) (lf 516147)) (node (lf 65426780905495) (lf 1130538759688732742) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 1071957873766367264) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 7305793449980110340134) (lf 11074117765)) (node (lf 15637880997) (lf 954862087988478004) (lf 15637880997) (lf 15637880997)) (node (lf 97926090784102505085681668) (lf 7822320306140008218676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 8781478916191355863048) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552835723) (lf 3162439) (lf 891813887195267128) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 95667712540696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249747592) (lf 138000521609230) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443547813) (lf 936826793187606542) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832446984211) (lf 3309943) (lf 1153051260267364422) (lf 47832446984211)) (node (lf 93694038668630720082395158) (lf 123158724870216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 1130517866820010022) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449960495) (lf 936845489583292438) (lf 7449960495) (lf 7449960495))) (node (node (lf 120956816359564) (lf 810737553325326360) (lf 120956816359564) (lf 120956816359564)) (node (lf 1548349) (lf 9371729701549977747484) (lf 1548349) (lf 1548349)) (node (lf 1108003719927611542) (lf 138005219033176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896681) (lf 1098987168514752544) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 891813893100847160) (lf 4765048839)) (node (lf 11745468587) (lf 954863187500105782) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 9371864829330008408128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345474257) (lf 9076689871766028861448) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1204243) (lf 3391829) (lf 1153052358839484472) (lf 1204243)) (node (lf 12148170899) (lf 112160655638556) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 1130537656821645332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 675621313871790100) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282159239) (lf 3473791) (lf 1099005860212703320) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 7895909108658213191704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610195) (lf 138005085290612) (lf 64327403610195) (lf 64327403610195)) (node (lf 202317522370664) (lf 1062931982679998486) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1297089471455658008) (lf 1144003925751349272) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12684992669) (lf 9371909845535072895004) (lf 12684992669) (lf 12684992669)) (node (lf 12691792317210438467608) (lf 1130538762775740532) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056435) (lf 1071984262045827104) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335429) (lf 9445881521099197104318) (lf 1153022670682914852) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1144000075715338268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568160) (lf 8265060173910305767468) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2056403) (lf 891787497707929608) (lf 2056403) (lf 2056403))) (node (node (lf 10268778631) (lf 3457327) (lf 140750777352262) (lf 10268778631)) (node (lf 103915728511141) (lf 963880284506996808) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 1130484879457419272) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 1153003977374351372) (lf 1892547) (lf 1892547))) (node (node (lf 83418980840614172431630340) (lf 3440993) (lf 8707908145663846449220) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 116559910174766) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117504253868195217548) (lf 138001997414432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 8707691946493453205524) (lf 15906726059) (lf 15906726059))) (node (node (lf 48932092846101) (lf 12215148598) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288703129) (lf 7084369463003828371480) (lf 106115288703129) (lf 106115288703129)) (node (lf 990909030104334484) (lf 1130533261996294212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662517) (lf 114361021104160) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 9076734923155465437220) (lf 4630585349)) (node (lf 11208532105) (lf 900827139535339566) (lf 11208532105) (lf 11208532105)) (node (lf 1597507) (lf 8265042160611307880494) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 8707610875103090622472) (lf 15101304989) (lf 15101304989))) (node (node (lf 909820592747806859) (lf 3375425) (lf 1108015262517346412) (lf 909820592747806859)) (node (lf 61026049777679) (lf 1008922877850550356) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 1130484879725854732) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 891789697939456012) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136348821) (lf 3408241) (lf 1062958370959065158) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 117659958689846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12322920488879407022094) (lf 1130517866685792292) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 130307833233580) (lf 9003074038853966594068) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 237595) (lf 14362632278) (lf 237595) (lf 237595)) (node (lf 11584834534455200006170) (lf 9371909843336049639448) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 103367511405016791359471638) (lf 1130531063778312272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880247) (lf 936856480001851424) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 3424531) (lf 7674737338654227218470) (lf 13221798021)) (node (lf 15637815433) (lf 1008905283517022260) (lf 15637815433) (lf 15637815433)) (node (lf 117111747322053) (lf 7896125296833490157620) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827031) (lf 882780299661443080) (lf 1827031) (lf 1827031))) (node (node (lf 112711552966797) (lf 3293511) (lf 1153030368606601272) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 109961363914776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 876619) (lf 1130493676355878932) (lf 876619) (lf 876619)) (node (lf 7449944167) (lf 96766553423886) (lf 7449944167) (lf 7449944167))) (node (node (lf 10256777044238889312262) (lf 3219847) (lf 1071971067906162768) (lf 10256777044238889312262)) (node (lf 105015777091751) (lf 123158993305676) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034097864) (lf 1130534359494672422) (lf 15034097864) (lf 15034097864)) (node (lf 140203773452463) (lf 8781478923887937257494) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12819030159) (lf 864780748853870616) (lf 12819030159) (lf 12819030159)) (node (lf 532541) (lf 7527082315773431414812) (lf 532541) (lf 532541)) (node (lf 48934106603593) (lf 1130537662458789992) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577798329) (lf 1044949469739221024) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 1098979475960266808) (lf 13355786375)) (node (lf 15772016811) (lf 1144014369366499382) (lf 15772016811) (lf 15772016811)) (node (lf 6912925767) (lf 8265105220901695832128) (lf 6912925767) (lf 6912925767)) (node (lf 1153045214564942032) (lf 8707800026287440527368) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10134659219) (lf 3424599) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 16308920467) (lf 139648446742556) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939107644646129676) (lf 138000521674774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 891794094777696276) (lf 16577781959) (lf 16577781959))) (node (node (lf 1253401) (lf 139651063988259) (lf 1099008059235991640) (lf 1253401)) (node (lf 35737953558553) (lf 7084324427007554584600) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327672078421) (lf 1130511270958104632) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986913395) (lf 9076843001849941131286) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 878296495806578716) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 761931) (lf 639585919782993928) (lf 761931) (lf 761931)) (node (lf 208914994659388) (lf 140753326932000) (lf 208914994659388) (lf 208914994659388))))) (node (node (node (node (lf 1335431) (lf 141304358772929) (lf 8560172045895129923620) (lf 1335431)) (node (lf 10847144907794593103878) (lf 878300894926897196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047669792) (lf 8264952088618760306734) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6510321749) (lf 1062924286098145288) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3359031) (lf 1071971072335528016) (lf 110511187370117)) (node (lf 130304007577741) (lf 954875282128011340) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 1130504670667014152) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1107962482066194444) (lf 1925283) (lf 1925283))) (node (node (lf 117108257235091) (lf 3539297) (lf 9003074065242245660740) (lf 117108257235091)) (node (lf 103916265447589) (lf 100067638165556) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898083468) (lf 16845045792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 8560172037099036901396) (lf 1941613) (lf 1941613))) (node (node (lf 48932092846089) (lf 13087801408) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416622745) (lf 7379562404179991855128) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269653250196) (lf 140754334285892) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1103514964915290292) (lf 134152230699040) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 9076861023945032040484) (lf 2483200005)) (node (lf 15637815463) (lf 864790095440904244) (lf 15637815463) (lf 15637815463)) (node (lf 680003) (lf 9371900848231422787630) (lf 680003) (lf 680003)) (node (lf 1008927826794610844) (lf 891809492369981448) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 24740957888517) (lf 3506497) (lf 140753864360052) (lf 24740957888517)) (node (lf 97318524510351) (lf 1008923970718318659) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 1130512367516958732) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 9002947933666353479692) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957885309074) (lf 3424627) (lf 140750776631366) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 112163071557696) (lf 31339772796967) (lf 31339772796967)) (node (lf 663629) (lf 1130534359360454692) (lf 663629) (lf 663629)) (node (lf 130307430383788) (lf 96767089836054) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 18143888187405) (lf 15033172035) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056381) (lf 7084324429206577840156) (lf 2056381) (lf 2056381)) (node (lf 118211661586583) (lf 1130537660848177232) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1071964470836232224) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 1153030367398641702) (lf 1543577607)) (node (lf 1044931881714614408) (lf 1144013269854871604) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111478853765) (lf 7822284278442500816950) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332287299617) (lf 9076680864566774104072) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707914) (lf 3457357) (lf 1153035866164822072) (lf 918828892453707914)) (node (lf 12953460911) (lf 123155503644696) (lf 12953460911) (lf 12953460911)) (node (lf 1053954476615417994) (lf 1130504671472320532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986864231) (lf 8560172033800502018062) (lf 7986864231) (lf 7986864231))) (node (node (lf 10268893319) (lf 3441021) (lf 8781713142954398154832) (lf 10268893319)) (node (lf 135801968418967) (lf 139652204838996) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430150867) (lf 138001058758712) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663150) (lf 8560172038198548529174) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14899724438) (lf 918817891968114712) (lf 14899724438) (lf 14899724438)) (node (lf 4094009373) (lf 9371765730346996776988) (lf 4094009373) (lf 4094009373)) (node (lf 48934106505241) (lf 1130537662727225452) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248886969) (lf 1107999865461932064) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 936856486444400708) (lf 11208417415)) (node (lf 24741897609229) (lf 954868679756505152) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 9371909869724328706120) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 1062924286098604040) (lf 942181) (lf 942181))) (node (node (lf 14161207443) (lf 3211609) (lf 9076689904751377694788) (lf 14161207443)) (node (lf 29140480991253) (lf 105564659515436) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724082829) (lf 1130531059885998102) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 1098959680723746836) (lf 1908841) (lf 1908841))) (node (node (lf 48929945346069) (lf 10940022812) (lf 8781713156148537688168) (lf 48929945346069)) (node (lf 1405158271937314840) (lf 9371720692151699734552) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 64327135043605) (lf 138001058037816) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 891802890870751264) (lf 16443662547) (lf 16443662547))) (node (node (lf 10773132750418740527108) (lf 819740898585133084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341871) (lf 7527082324569524437036) (lf 8523341871) (lf 8523341871)) (node (lf 778267) (lf 6789068426640514777096) (lf 778267) (lf 778267)) (node (lf 1720444884563640414) (lf 140753998102560) (lf 1720444884563640414) (lf 1720444884563640414)))))) (node (node (node (node (node (lf 155655) (lf 141304358953199) (lf 936845490522816548) (lf 155655)) (node (lf 11611185285) (lf 900827138327379996) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 7527136367765052981292) (lf 12819292335) (lf 12819292335)) (node (lf 1810643) (lf 675614713043927048) (lf 1810643) (lf 1810643))) (node (node (lf 40133852209157) (lf 3309863) (lf 140750643134532) (lf 40133852209157)) (node (lf 11068316684945203691532) (lf 1008911876090257472) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035945575395639430) (lf 137999849668635) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892581) (lf 8707908112678497615880) (lf 1892581) (lf 1892581))) (node (node (lf 29139004497941) (lf 3440987) (lf 1153035866970128452) (lf 29139004497941)) (node (lf 64325255864357) (lf 123156845821996) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724033677) (lf 137999849668640) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 882802293920530452) (lf 15638241481) (lf 15638241481))) (node (node (lf 48929945346057) (lf 13087637548) (lf 9076897092324469669996) (lf 48929945346057)) (node (lf 12953526455) (lf 7527055291976643887128) (lf 12953526455) (lf 12953526455)) (node (lf 134704470319301) (lf 1130538758749208632) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 882796790993436704) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 3195139) (lf 8707755005684329529380) (lf 1335443)) (node (lf 15503646887) (lf 918841537910636588) (lf 15503646887) (lf 15503646887)) (node (lf 141300197728433) (lf 8264961095818015064110) (lf 141300197728433) (lf 141300197728433)) (node (lf 761941) (lf 7305649318299359805448) (lf 761941) (lf 761941))) (node (node (lf 1006739467) (lf 3277113) (lf 130853695766616) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 1008918473160097859) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 137997836812296) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 96766419206156) (lf 1876069) (lf 1876069))) (node (node (lf 99516339658901) (lf 3178857) (lf 8560226107782356140102) (lf 99516339658901)) (node (lf 134702591025301) (lf 117659824472116) (lf 134702591025301) (lf 134702591025301)) (node (lf 6376005647) (lf 135247849324571) (lf 6376005647) (lf 6376005647)) (node (lf 892973) (lf 1153035863748902932) (lf 892973) (lf 892973))) (node (node (lf 101715094446217) (lf 13691543628) (lf 101715094446217) (lf 101715094446217)) (node (lf 516157) (lf 9371810764144247308312) (lf 516157) (lf 516157)) (node (lf 48934106488855) (lf 1130533262130511942) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390102) (lf 936849882931986464) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 1107982276497424422) (lf 11074084997)) (node (lf 11879620745) (lf 900827139937992756) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 778327) (lf 7305739390291907379208) (lf 778327) (lf 778327))) (node (node (lf 81000834017453136196747268) (lf 3260741) (lf 8560172056890246201400) (lf 81000834017453136196747268)) (node (lf 96218744414351) (lf 1144037463741677664) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747652) (lf 1130484879860072462) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676933) (lf 9076861010750892507148) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238247673875) (lf 3211639) (lf 1153049061244076102) (lf 30238247673875)) (node (lf 65424633258023) (lf 112163608428616) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436448841) (lf 1130504672680280102) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 792724803948953622) (lf 8523735087) (lf 8523735087))) (node (node (lf 85837127663780156267462668) (lf 734172511369134104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 7527055294175667142684) (lf 2056371) (lf 2056371)) (node (lf 1108007568553951430) (lf 138004547862616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310192311) (lf 108857557303328) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 8707908129171172032550) (lf 4764852231)) (node (lf 3154485291) (lf 900819985864613942) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738332016672) (lf 8707754990291166740488) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11745222795) (lf 3490127) (lf 8781713129760258621496) (lf 11745222795)) (node (lf 3691405331) (lf 100066027552796) (lf 3691405331) (lf 3691405331)) (node (lf 51132727140365) (lf 1130531059751780372) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040927463) (lf 8781713106670514438158) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782161559) (lf 3383707) (lf 1153055658985029712) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 6641530511643681980440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309182611) (lf 138004279984232) (lf 16309182611) (lf 16309182611)) (node (lf 7449944145) (lf 1153030366324899862) (lf 7449944145) (lf 7449944145))) (node (node (lf 53330676293661) (lf 963853888912908312) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559197) (lf 9371810766343270563868) (lf 12953559197) (lf 12953559197)) (node (lf 12691792317210438565960) (lf 1130537662861443182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140753999036600) (lf 134148203937824) (lf 140753999036600) (lf 140753999036600))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 140749300858916) (lf 1106053)) (node (lf 15369281669) (lf 963856087936163868) (lf 15369281669) (lf 15369281669)) (node (lf 17114325167) (lf 8265042159511796252716) (lf 17114325167) (lf 17114325167)) (node (lf 1827019) (lf 1153003977105915912) (lf 1827019) (lf 1827019))) (node (node (lf 9740205143286557491204) (lf 3457325) (lf 1062958375522631750) (lf 9740205143286557491204)) (node (lf 11068532865973856010252) (lf 918844288233209928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259987013) (lf 138005219033115) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 9076861008551869251592) (lf 1876131) (lf 1876131))) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 1098986069003272260) (lf 83417800140907063963435012)) (node (lf 93089501971846011145191444) (lf 105564793733166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121509793800333) (lf 107756703186971) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 140749300727828) (lf 7449976939) (lf 7449976939))) (node (node (lf 48930482233365) (lf 12080021539) (lf 48930482233365) (lf 48930482233365)) (node (lf 1515703) (lf 7379508360984463310872) (lf 1515703) (lf 1515703)) (node (lf 121510330671253) (lf 107758045659163) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 101166881374240) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 3293443) (lf 8707800041680603316260) (lf 872488965)) (node (lf 8486322024707295297670) (lf 963864884029186092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151792) (lf 8265006131814288850990) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 761885) (lf 7231871349203642138632) (lf 761885) (lf 761885))) (node (node (lf 13624254603) (lf 3506491) (lf 140753059053672) (lf 13624254603)) (node (lf 25841409253391) (lf 963886879429279828) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 1130537656016338952) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 7305793435686459179020) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136316053) (lf 3342697) (lf 9076734941847163109446) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 109963377180726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12322848423588385046542) (lf 1130504672546062372) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 130307900154029) (lf 140747421188116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 828746454143238280) (lf 14227767363) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 7896125281440327368728) (lf 516139) (lf 516139)) (node (lf 103367511432038939215151174) (lf 140754334302278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086115580952630) (lf 1107986671322202144) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 882796792335859750) (lf 13221601413)) (node (lf 15637717129) (lf 963869287243235380) (lf 15637717129) (lf 15637717129)) (node (lf 97926681079912863791333380) (lf 7896107282434980642868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 1153022668803866632) (lf 17114603743) (lf 17114603743))) (node (node (lf 95118293049477) (lf 3211591) (lf 8560181064089500958776) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 98966247473176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249731208) (lf 137998239465486) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15369543845) (lf 78071231414286) (lf 15369543845) (lf 15369543845))) (node (node (lf 10256632912558071889926) (lf 3342711) (lf 1153055658313941062) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 139651399532616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 137999850078246) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523735143) (lf 96767090294806) (lf 8523735143) (lf 8523735143))) (node (node (lf 120958896808084) (lf 810731500307120152) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362575925) (lf 6715425576528734748700) (lf 4362575925) (lf 4362575925)) (node (lf 1108007568553853078) (lf 17181925464) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896633) (lf 1107994367903711264) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 936849889374634040) (lf 9597689991)) (node (lf 11611234443) (lf 954863182198366262) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942032) (lf 1153030365385375752) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1543675923) (lf 3424597) (lf 1153055657374416952) (lf 1543675923)) (node (lf 16308936883) (lf 116558702215196) (lf 16308936883) (lf 16308936883)) (node (lf 100344237589254090412032012) (lf 1130538756333289492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 96766955618324) (lf 16577847527) (lf 16577847527))) (node (node (lf 14429642887) (lf 3506559) (lf 1108013059601662040) (lf 14429642887)) (node (lf 1515577) (lf 9371648634557661675544) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 138005219508342) (lf 64327135158341) (lf 64327135158341)) (node (lf 202317522370640) (lf 1071939182068957206) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 303139) (lf 1143997876692082712) (lf 303139) (lf 303139)) (node (lf 864795044384964764) (lf 6641611587432091074604) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 12691792317210304249880) (lf 140754334679156) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056427) (lf 1108013059601661984) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597573) (lf 9408965512754617893054) (lf 7305793448880598712356) (lf 1597573)) (node (lf 1368103) (lf 1144021518205829148) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 9371864818334892130348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056395) (lf 936823494652723208) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3522863) (lf 114361021169744) (lf 110511187370119)) (node (lf 97318390243469) (lf 1008916280780783688) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 1130493675550572552) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 882782497342226444) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840616371656237060) (lf 3473761) (lf 9076843027138708570180) (lf 83418980840616371656237060)) (node (lf 99517816152213) (lf 117659421818926) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 114354578259995) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1153022669609173012) (lf 16040943819) (lf 16040943819))) (node (node (lf 31338296188937) (lf 12214362166) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526453) (lf 7527091320773662916632) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653364884) (lf 1130534361507938372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 11811880992) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1153035864822644772) (lf 1409392645)) (node (lf 15637733541) (lf 1144021519413788718) (lf 15637733541) (lf 15637733541)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1153012773199069192) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3408193) (lf 140753327489132) (lf 1155085)) (node (lf 11142112669538808283150) (lf 1144030864524427348) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 110514274869385) (lf 1130493675819008012) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 8560181039900245147660) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283269) (lf 3457393) (lf 1071965570348023878) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 123157516910646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12322920488879004368910) (lf 137999715860516) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1067481769849749676) (lf 9076861015148939018260) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 221203) (lf 14362001475) (lf 221203) (lf 221203)) (node (lf 1564861) (lf 6420241642551826022428) (lf 1564861) (lf 1564861)) (node (lf 103367511432038939215052822) (lf 1062963868517138459) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 107758045659168) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7231862348606289805445) (lf 3522835) (lf 891803991590617126) (lf 7231862348606289805445)) (node (lf 15637880969) (lf 1008905279020490804) (lf 15637880969) (lf 15637880969)) (node (lf 125907840344261) (lf 9371900851529957670964) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 8560172030501967134728) (lf 2089183) (lf 2089183))) (node (node (lf 774704907278172292) (lf 3342663) (lf 936849883469054008) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 112160387203096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 1130494775867523092) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 1153022669206519822) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268893331) (lf 3375485) (lf 1098992666073038928) (lf 10268893331)) (node (lf 135802102669479) (lf 139651667968076) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159329734856) (lf 1130537658029604902) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 1153022669743390742) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14966513807) (lf 864774695835664408) (lf 14966513807) (lf 14966513807)) (node (lf 4094074925) (lf 9371756723147742019612) (lf 4094074925) (lf 4094074925)) (node (lf 48934106603545) (lf 1130538761970434152) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248985321) (lf 1062963868517138464) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 1107986675215024184) (lf 10134610055)) (node (lf 15771984011) (lf 1144021519950659638) (lf 15771984011) (lf 15771984011)) (node (lf 5839052807) (lf 9371909865326282195008) (lf 5839052807) (lf 5839052807)) (node (lf 140752589668560) (lf 9002947931467330224136) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 12013707411) (lf 3473751) (lf 8707755023276515573828) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 95669054717996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114897932) (lf 1130504671606538262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 936830091722489876) (lf 16577781927) (lf 16577781927))) (node (node (lf 18143619768341) (lf 10939990040) (lf 1108015258624950360) (lf 18143619768341)) (node (lf 35737953542169) (lf 7379472332187444281368) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327403610181) (lf 891813885987192859) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 9076861016248450646038) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400995) (lf 810737553593761820) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 6715425585324827770924) (lf 8523358271) (lf 8523358271)) (node (lf 761883) (lf 1152999579059339272) (lf 761883) (lf 761883)) (node (lf 208914457788476) (lf 1108016358136594464) (lf 208914457788476) (lf 208914457788476))))) (node (node (node (node (lf 1597575) (lf 17248821441) (lf 1153029267752779812) (lf 1597575)) (node (lf 10847144912192639614982) (lf 819749701120606252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187618913452064) (lf 9371756733043346669614) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6510321741) (lf 1071931485487104008) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490004101) (lf 3408183) (lf 1107999869354557520) (lf 13490004101)) (node (lf 103915460010125) (lf 954875276826345539) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852101) (lf 1130511267736879112) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 7674584201973245181964) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626131) (lf 3162467) (lf 9076861041537218084932) (lf 99516339626131)) (node (lf 103916265447573) (lf 105565196386356) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436432455) (lf 138004279394336) (lf 5436432455) (lf 5436432455)) (node (lf 893035) (lf 891794095985967124) (lf 893035) (lf 893035))) (node (node (lf 84628054252200188107210772) (lf 13423108168) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953526425) (lf 7527136356769936703512) (lf 12953526425) (lf 12953526425)) (node (lf 1761367) (lf 1130517868967493702) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 135251742343200) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 1153051257985663012) (lf 4630683653)) (node (lf 12416508041) (lf 864790088998453300) (lf 12416508041) (lf 12416508041)) (node (lf 1614019) (lf 9371909855430677545006) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 96766150770696) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3522881) (lf 140753998577782) (lf 42334217805837)) (node (lf 97318524477583) (lf 1008923977362178134) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 1130531059214909452) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 1044912086343942156) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230218758660702340) (lf 3539315) (lf 8707908146763358076998) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 116561118134336) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223433) (lf 1130537657895387172) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 828744798566613014) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477261) (lf 15033983072) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564851) (lf 7527046286976412385308) (lf 1564851) (lf 1564851)) (node (lf 135804116164759) (lf 1130538760359821392) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 1098986069003108384) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 1153035864956862502) (lf 2617319431)) (node (lf 1044936279761125512) (lf 1144021519816441908) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125908377247941) (lf 9371810780636921724982) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 1153029265873731592) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828892453707908) (lf 3490125) (lf 1044936275599753272) (lf 918828892453707908)) (node (lf 12953460909) (lf 139648178307096) (lf 12953460909) (lf 12953460909)) (node (lf 1679437) (lf 1130511268542185492) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 891790797451083790) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282175639) (lf 3473789) (lf 9003074071839315427408) (lf 12282175639)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309199059) (lf 138001864065092) (lf 16309199059) (lf 16309199059)) (node (lf 139654017630382) (lf 8707745990788493377558) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14899724430) (lf 954852741401444376) (lf 14899724430) (lf 14899724430)) (node (lf 499757) (lf 7379562406379015110684) (lf 499757) (lf 499757)) (node (lf 53332287332425) (lf 1108015258624950299) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753999134952) (lf 140751447654432) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 107763951403076) (lf 13355901063)) (node (lf 59926403964965) (lf 954870336271843392) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789314) (lf 9371954905720602493000) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 827459) (lf 1071931485487562760) (lf 827459) (lf 827459))) (node (node (lf 14161436819) (lf 3277145) (lf 1153030369411907652) (lf 14161436819)) (node (lf 64324987412517) (lf 109962706092076) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886871749) (lf 1130533258909286422) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274569) (lf 1107966880112705556) (lf 7047274569) (lf 7047274569))) (node (node (lf 18143619768329) (lf 10469531676) (lf 9003074085033454960744) (lf 18143619768329)) (node (lf 106115288719541) (lf 6641611576436974796824) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726248130400632900) (lf 1130531062167699512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 936838887815544864) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348927599370608674) (lf 878301993364799516) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 7822230229749414133804) (lf 12953575607) (lf 12953575607)) (node (lf 680011) (lf 666607517547266056) (lf 680011) (lf 680011)) (node (lf 1720444884563640382) (lf 7674593222366639472676) (lf 1720444884563640382) (lf 1720444884563640382)))))))
set_option maxRecDepth 524288 in
private def p40114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a207ec0fd0c314c5e0909316a65b07d4995c6f7045d4ca640f8676a64f1d24960532581d609bc05582a8a64310fc9905323880610aa990c6310c6611b233cc3a1086119de33c86050ced4c7e4b888b1876a2304458531d8caa171a98dc34f263325ac450c95111414c5e31c81cea62b1fac8ff5313874210aa988c6510ce14c3e05580d8928325544a0530d862a04e2985c1f704de00aa984c343043d4c1e156875aa60b00743525303887201b423c530190f2250e4988942a5ff0bac1e552fd83ea1bcc35252fb843e4be63af883ea5ef20243ae52f5811a21d643a92f392aa2102978c75f124d4bbe4668953107d33b66c2830519d915fe2bf895d11df254447752ed809211aa975c6a50fda1e0430c52e980a611aa973c3b5116a259c45452e587ea105a419c9591066244c33152e387aa1fca3f8c6210fe1113e21b844ea5c3254c46652df83de080296ec07101454b6e1ed87f28efb1fb43be52d9886e1ab4250844e8efb1df430c52d7860a1abc01e8202a5ab1ab42528700a5a70de443f895311454b4607a813aa59f0774208840d0eb9037e32b84111029037606e801101bd470620491c0a58b4b1433152cd8c6e115428a52cb880a1fac3d8881b10254a661fa9298a5930f7c39687f6a58f1994962c41b257f246448d88bc89ef193c95f44f189e217d427b52c38c3a177c32f52c18c561c948d752bf8fd6207495ec40510294aee30281dea57306d4331857b038510ce2a181438e8a459209ec13d0026050a218c433076e10c295bc05308cd20a62b280290036172c2e486f50905209e0068829104d4ad638b84dca56702bc27e80daa55b01fc95652b18cca4abe4019227a3562442902c2db2409218e4a88862801300240009226a55b11042e286f5090d4aae2078816a5531b0423252a7812617ac9318844a54b1abc10052a3859648fc37c858d888205c424345878b0e163430c482d8ad611aa412c8a3114e2094416894512564a863d6867d0e014996004800124c94a7e3cd87e4a53b0bac1b2529b80a604fa94cc3d508354a5e0298591027d4a5693688a4a527254c4935291905a23fc2f55281800e00049408378a51f09ec170528d81ea05ca945c3d12335205e3f58816a51324c445352878bda19642a95285887e07cc02a802aa507157430c5281822a2164452527f8ad617aa93ec4b524d149ee363850d08d949e62828550a4ef49cc380485992aa216293ac5bd0c3149ce9368928a4e31b3c02a8468a4df243c464526d92aa21d2935c4b924d31bac92f526781ee0f2a43ec051065a04fa418c83110f94996356870124421142913c5eb244e1142931c93111fd49862208480a4bf110424152558882495218cc3190d9a1dfc3ce525d840e00aa8ddc6450e8a14d440188e5a376239292dc7130ead496691e8956a4af1fac11786f30dee205a92ac6f90905494e0fa822ea1231d8c84852518a9a19c2927c635232949361f6841e91c323844b38910a49704cc090802aa4930474096802a883f18e420f52478c6e1652922c441090d490e9188664a483110437c8486a47f07d437c822e909f2524427523d92ce238242dc93110b548ee3198514a47325544625237922223c64b388f0a46b219c4894837906e2392919c95b111948c68d6891291f3246c47c4835906a23d2917c63b245b0f9c0e8522b9192243c43d522987ca47ea913c8c512aa23f28cbc63b232d20463f58810a44b002400086ad089e488e3809221918a2554494521f8e261cd290ec2dd240525964b2876ea437226c4a8895ca43309b416752178d261a643ab52158d0e1a243ab521390722582908c0b70e3a47ea3b9c9590e4e20cc49a877292cb25944b38932a41f1d14905520d826e11842ce520ba3b61c9c4af876f126f20dc49b51db87ba476a904d1ab12ad481e32587450ff948161f2842aa4070e7c215519f872a467a900c0d103a147fe0fb81f9079547f632583f70e8a47de8fb8418a3f709b415351f981c2077a8fbd1991005466e3a2919aa3eb136430c51c987e647228f9d1a3083147c645b886792b6219a8f7d1a3082d47b61f4826d05b208148f5850b054547ae10283e9054147a607481de81fb03f40ee51e78886111430c51e58ab216ca8f1c0d304220aa28f0c1030f12165a8efc07f09054776393828ca3b718bc39387f6a3b30bac8ebc26d07d20f2a8eac1b50c5e070a8d1d1ad116d20f61ef87270ede24cc49a883d106623844ac87f70be2468a8e9c3eb23a3049c0e751cf840a0aa28e6cad503c62baa8e5c1d1039a0fac09f51c985ca0d3a8e3c38d0361471631787f4a38704bc0d951c182be07728dfc6cb08d546f6439875f92a621fa3aec75d0d221d7a45fc971082e20ee41d88be912f20ec44b491f904a247c34251b7a36e200a8ddc93912d946e604a8163036146de4b68895927222528dac74904ce1dbc15d89331123259c44851b381ea00aa8d8c55d0b2d46be3b787f7126a46b64ad8958a357259c4b251a98856469e1dc8364a34b25944b6883d106e255c47287f7234717d429951a18726467e1f1842aa33b0fa4151519b87ee192c401841b233325944b388b4a32f03548cac3ed03a120e641c886ca327150c8c8c6430cc9107e09481ce883b107c1d3841ca31f06d431183d303ce070a334c0a10365199e33485f10ccd46361ba83f30839) (ReplayFast.packedGroup 6 0x1224220847f282701d4241447fa8263ffc80892e908821674244902d1c52017ca0a800f00fe3d141a0847f206a1b8c81585a9094e4fa49be901920663c0436085bb8b2211aa23fd415003a003c714902d25d21bac220859d091234d481584a720321b0423584690c6e11fc2dd85c10f66186426b86a488ff4ba4220902d0b3a122423f53e980be1b8c9f45415a5d2167424492692059504e81692e90dd611042ce84892811504622094098102120a97dc191061222a2974d0210b3a40b4815849b1c52095480348a986864b4c984480d8c9e19d2405c96711520ed22ced02d0b3a0164974808100fe01d47ff8f451c52202c3ea87db205640d4819818706961b8c2d487750f5a253c459886102a9202e0408fff03e201d4714807f1e8a016480881850682202c10c887f12a620fc048480b80fe01d40408fff1c52404402c807b1e8a4bec37190350dbe40c4156875d101620340f0447f8dd611fa9ccc7090d494ba6816859d25d24e62a00c1930af617aa9ccd02108720164808939900e201cc7a28fff06821b94815818928014e66808902100b238a4815819d27323ffc9df8f4500ee4084372902b1c5210e402c80911092211c459890f11ae221c23c93c30b3e0cec9d893aea77f169ca045399a02201f47a29021205638a49cc93bea81f1af4049540d8d321d6aa04c4392811502e20181d8a7330d149cc54098dca4e14a03c3412785501602280a2a54f1c2c051459da54e38a4816859d2807110437584bd09054fa6984877527ab1eb49ea8888929b1f041b4459da54e38a481692e9129916662cc86070b3925364a69020a7a301b49f4494da02240ac1218fff277e1b9403685a506864f0446a890f129a1eb43ba93d0a803169c23c88d31262217c0aa53ff8f8217327bfcf01031e3dfa9fec1831efd4fee406880b03bd214e4a4885301c94fe621f846aa76b066c7bf5385a76a11e2468d38511a14fde31c81cca7eb1a243ad53f387ce072a9f8c95310b91a06340867b27df0d0410f53e3887e013c9f153ed857a0f2a9f5c31f062a0f2a9f4d3c1276a4c260f89308a7970d0c1a093cb20694f9e0778152a7cb0ab407553b5a76a23529f1c51108d1143e28785010c314f862dd8618a7bf059c0d853dd89fe18629edc7b10d494f6603093c0a733061c3709398a7af167c24353d59166253a490c95512421a124a2c95312894e6603084390b4e11e446688d312a624c441f885f27314f4e0018152a7a340cc3eb9036a79f07c402f93098dc64c22049c7130e6d0246048800101254f3621b803508a14ea6389875aa51b068c94652a7a05a4a9c9d453cb8b8a3d12953d2a720224ba63ee9036a54f40ac3758441033a1c2438584850b3e4a9c000802d006a024480c884908d622cc2b589010bd54a9e0ce92a70ad640dc3eb90330aee15ec80c92e91e014bce13a83ca8f5f4bcc46247ab8f5e1a0c3d553c9806a4bb29e3c1f10dc60d2c10f53a9a75240b29e2d0310a563b4a9e1c1f10dca087a97dc1f1030a0d0497d8090a7534f0c3ea90212056018481a93c1119a254c41f93a8a78740ac81080612022067404888491166235c9e093bfa77e40d29e0c4390dc2169423c53bf8fa240da9dec4110cae07729ddc34b0fa640d29dcc92d0e010a6e969938885270a6c14983caa76f0c9c09f414f83e206041a0814f26f6087a9dac90f110d4ece3548700a75f07c4372849b08723b4c7bf81df0332195c0488849108e22cc48788d7110e11e410e852b0b4a0ab49d753b180fa3ffc03f90210dca01c4714849b087201dc769816f00b210342088f7f0332024442488b311ae11e429585a5275f40c481a93ad8dde1f2434c8760a7574b8449353a981224e9e0cc8f7ea74b07c436d8684a5db10dc35b857708a1173e22084b725d917362e6860d0b9d4e8e0409254a74315742e5539f8ef61b2c352539d8af211428dfc43f237d4e6e02e939982a6000c047539786964e2274fc033005e3a7a9cac43908f205449bc88d2a7274d7c0309391925a4e3e047938d921e211a1b5c6f500ea12121b4c369077e0daa9c5c04326694b5e0f792d6a71307c49c05387855a1d72441c0e511064e164a48852a70707c410e92f9011d4e0636d8069043d4dfe220847ea6fb07c4077817b0682087c0a9937b910a4de6498885ea6ef01ec2414339841604dc19ac33907720cd29bac63126e71934338537182c219542e5536f825218e42cb49478a9a4d9a3d3c6850f4e24844aa8946a6db0f541ef8bf89de34dac77881931f514dae0c8819d1df13cfe79f8ef91f5205ec7a04f3f9e7e3bc40c48eea9e7f06540be8f3ea6d303d409c53678c6219c239ec0210196472a39cc73d0d121ce29b2c28d26c7257c447c939111d4d860e680f523954d7e36c8700a6bb40dc3e59032a6b71f2c81b53598f96165a9abc26705754d563678214a6a70a145ff53518b1218624acc2bb12b2256c449534f8156035a9a6c74525814d2e1db93498ca2077a9a3c409081a08ba9a2c63526214d0e39391aea683101c1b1533f8d8e144439e533da2aa45443b19152a36f46dc15d532f916624ba446d32f11194cee363921e840307bc01c828504014ce607a813ea66f02ac07553358156036a999c74521714cc60ef80f5015600aa84ec6110795426684d909d0ec64262989c2df07ca100c989532f92b6)) (q (ReplayFast.packedGroup 6 0x1b1c9f151d9880e4762436c86d076a22be48d88aea73b1bcc3ab539185f204fa9bec8b311114cfe15687fb0ea21d7481848fb91f611fc81086d9087205448158499267e069c0d090111e8a169c23c88d5121e221c3d493ef1ffd4cfe9ad847f204240ac24c86d908724df499f8f450b4e11e4469893110be05549dd9036a70b181c2e3537da6b611fc810902b09321b6421c9011267e3d142d3938527dd4cfe810902b08fe12649ad815111f6011436c807101ea401c4668953124e4b5497493b3203240cc817843f267e164493d91cb25a123360f8843910fe233410f847906764d762cf8172a6b71ea47ff52b185864fb2714c1bd018523ee810902b1c523c0447d9035252f1f4c81b48fb88fe12642d293c1119a254c47d85eb0af6508a769c653255538a681087a91c523ffa74fc41306f938a6714847f202240ac24c93d1206a3c04334935b20660cd41848b209c5340ac8088f0108fe1b643d48fff1c523d142d3937c9c5340ac23f849920221ea47ff93d1206a38a44a9892725d24d72714c15100e207c423f86d9087221fc466821f043a11e419d82ad0b3e05cc0108e2901d63b4a714c0e10a5640c49fd93ac9a6b1bbc38986a491db00fc96a92210cf9217632292b0908f4c24416d2f10e011ea60a8873d8476401a2ddc63b0e790546714847f02a212c4815422f92b623b20a8ce290f523ffc02f847f0f523ffc36d85bb088220b48158e29273a3c040a88f450b7a170c11790191a6a24b44878847274e0242117c47f274e4e420a8ce29205608bc3d48fff08fe1b6c8038187272240640a8870127661aac8179033267e3a7c94b808e82a338a4815882d030e167c493892d12a6243c42e8847011e000c0a8539d9c5240ac416822f0b3e509442488b312025004a115297908e243c44393970f9e40d23d4d42f045d19f621b86ad273916ee416859f205638a423f86fd2042133421c86d900c211e446a88cd121e254c496883f25d250948198f0126be4b543539019087e014c2dd422f905a401c7149011252e19f402c805f00ba016c7ff8f451da607d437c82bf02e208ba33ed011252e11048158e29033a11fc416867d0f5216f42e285c3206a1b5c9c89019275e34d6029847f1a6a1c049d986a70d5640bc819859108da49ec9ee47a9a0224a5c23f86fd0f52020412f47a9905a11fc8159011252e38a47a29429206a1ea437a900727624f1436a86db20623ffc160822f0f8e1d729d8ce29205606749d7c92d2543243c42380908f5311fc37e81f504bd19f68089297205638a40ce847f105a167c8038f01284a212442388b3121e2404497894f110e17b432c93af0b8a170c03f90350dae4c24950870127663ffc19d867d205e07d437c822f0f520b749558821206d4ebe416859f205638a4808819d1e02509441f895310ba3d140778150a52f40ac714819d08fe20b42cf86fd2042133421c86d900c211e49c888d5119a40644878953125a20fc38093b3011e1a9c81793e31d3d20b681590071c5211fc4169435275e40d436b93b1034603d4a13807f04724a347ff833b03e2017c10f8889116624bc94b5427a76211fc9d790350dae50d4416902b1c521bf481084cd00c24f042d288d5152a243c1c7892d251a4b5438092e9001e406435385bb20654ec641690071c5208e47ff805f1c5240ac9d790351e0211fc36b882d284a21244599426a75f50d4416902b1c520d64a1b8f01251a016403f807d00ee4ec481093af1ffd50de416902b200e38a423f87cf047240cc7ff86ab0db640b602f8701205a5092a1acf451c5240ac0c3882d286a3ffca1b8090a87347c420a543788fe1b6c42488471166243c49788870e024e5c35590350f9e40caa1ac82d285f08e48035421887250829c8c03527224b52940cd350ad64a04184858720651ea60fa82c10e2608bc3ac833b0ff61ea299fc29d267d20b623f86fd105a097aa14c5a9285150b615f9336905b20b4920c0812481507e07c8618a6a3163c9a853c588fe507c380482da05638a4808819d08fe1bf481084cd00c250bc7a2882d206a4f147ff942d012120b6030847f0db206749e085a511aa233454a890f12a624b441f88fb0e024b5404785eb0d4e4064016882ca78b40849e29006a85f38a4810902b033a169ca175429868a061495088b328514a8636b92a0a86707c415a821c88a310dc228543183e2087a9f7c1f10db64fbaa17c47f0db210e4714806108f223344a9883f011e000c9ca542d83e211fc36c8849108e22cc487892f110e087415693b3205e1d2481886ef27514f169e2932b80fa07d41b0932aa78b0afc16093c4a8571b6c0f8821f111222cc950c92f129e4a82a14c84910c24e6aa13c92f0e021aaca115297a5aa1c0480c86ab20660c9c94b54258062064c0475423a0661f6481b54218b4e11e2a0fc6ab26b923d630188f512a2241aa04c0af0c314cbe2c088ed12b6244c32f52e98d564d7a8efc7130e6540b699788488b3b1ebc047447fa5d21674244902d0dd611048ef847f205a1f6c81987d5206a1dd4a0486e3205607c403485a906961eb44a58931110a087a0a9c0ef02fa054a9f0c5c127c15076244925ea3bf477c7a2541b888201fc2e28484a81340b497486eb0882167424494091ffd5066034937ca82f18dc2cb54158dd6504e220941288ff4ba481686eb0b3a) (q (ReplayFast.packedGroup 6 0x49129c1c6310b294e06208937b8cae077a9bbc6ad0e014dae19d821ea6b7249c9af5355a47224a496a5347867605ca99fc12302014c363558700a3d300ec8f452fb8d6e114296cc3e7039d4af646992630bd94ae61768100a56f0bc408052b58c760732954c637254b16543098514a52f183c338529386822cba940c6ad00ca211a93fc46908ce1b2c2cb527b8ca2076a938c591237d495e03a9260a4ab01d4810523f8cae0782906c4d9016948166998618a403139422751e989ca4b628eec6c708d147264b491c5a35a476a8ddc81f086140de40c8676a06b18d40e650338c6619d2818c60d0b2d40ae37c8484a0431bac242446b80da11aa80cc623257140460359394829f1b6c0a7500780be4e0a7ffc49d2725211e36d884692cf017c454495b80da4efa4aac5432375254e0fa925692a30f7c8ee4481887e12024a5c49925d125261a193e8927f017c97d468180d21a0249ec43f273d24e60369406926303dc986492583de4a92491c19726d5246e31b920c838706d40e149198c7648020ffc1ef03fd07f60f781fc840707bc10141c5836a07120e3c1b5038d112e21b844a889b10dc2264453886e114a487c371239108860f88220843307c410c4479887211e210ec1f10439086e0f8821a921b10348f448c1894a49ea079c8c101e521be460886e9157246c45548e79236246246fc91b11cd22ce48d88de909322cc424482f921e20ba46ac90f11a9237649c88dc92132544484482b92a220aa44dc9511135215e4ad885690ab256c42a48db92b6236a456c967115922764b3889c921724c44a54871929221c2426c9551099208e4a988228ef324fc3bc4909927a1de2342c9250d09241e49186848c0724343014905920e180a481c9090c0522b648186029157242c3014857920a180a1dac8ad0769215645583b481e7215c079482b90aa03ca006c82b0019208e411800c905f20bc0064f018d321cd24a7c6f126fd23fe03693c286d711041b548fd89364f6247dc44126ed23b60fa9346918b07cc9aa42018d6a0802453c4432569222621f92b690ff1004902485f8fd64af240ac43f25511e1e3f6878684f307dc13c480f8fd6203a409c7eb10251eae3f5881489bb110c26e421583e60852233c43f08cd11b621f846c8e371fbc38d44858882121217bc1f905ed15a622285688f470f848e24469887e11a2232c43f08c9170e37a941a81bf1fac06f4487810248fa241c43f24e111ae21f84992786087c44486a7116611ac480856b0bdd1206283846888ff0f141e0836482a3054481088fb00da4d6a155c55d0b8d05560ab802a82a3054481593b509010546155815102aa01c492a847f0903404442f815088ff0554155815100e240ac23f8fff0db61e8c3d58fff055611040a8815500e212049e5847f2056121c0aa815103423c04155844100e212040ad84830d0e1a5c2e180490b9e11a401584d925011eae7ff82ab088205440aa807109024f2c23f848320561a1c2cf92ad206a4c24a15888910fe12944598953203224044a788a30b9e1eac1bd856b0ff6104c2f49037104b196441047a38146012402290191e021cf625288ec890f4064252873c855705440aa902b05563ffc11f9011114e068407a80450df21e8c23f84b720321ab4244844100e24ab424390350b3e1b5c380882512560de449882f911fe49fc09f48a782a240ac1558fff0df211fc25b9019091211040aa80711e0215e493d88c512aa23f494942ab88fe1b6c3d18151096e4064356902b0912055439e92ad206a0aac02280f5200e229c2cf80090ad615dc09f903305f20c9c808882506f1229e0aa80f502a201143d1847f096e4064356848900e205cc3809265125615ac498813f114e0be41c083792021401e23f8f458d5a087a155c47f0db6054425b901920561224155421f8db607c4416821e8f4711fc0a884b7203240ac244844102aa01c419d87a31ffe07d437c923f013e4ab424390350b861b5c4768f0101ea00ac9a380e703bd232618d83ca90c303d49db47a38912054481584b7203211fc0aa92ad206a1cf41a190110db60cec35680710f463c0402280f5251a167c380892b126223fc2f5856b0aee4dea3d1c155255a40d42448151205612dc80c847f0d5a10dc22080710af249ec46488c5121e255449288fd0bd6167c3d18487274a1bc43a0903090bf0944803473d88fe1b6c0aa815103420aae4768f0082ab054439e8154854b0a941dd82aa8f5312dc92f41559e8a40ac9fe92971e8a3ffc815806908fe1b6c0f887a9206a16a40aa885f10c224c44598885129e088499f87aaa52f3d147ff834b206a1ea694b87a8a6f74edc819492f80ea4912457c603076a22bc485415380d207c40a9937b270119f6252867c8f533d147ff806911f611fc80887a9068212249c488851262217c815818902aa11049d881508f5340ac7a288fb0882054423f901103121ea47ff81f10db60d049c088891166240449792d50e02406435384b70b9e15ac2f593b18b3e16a41b59034a5274f5c2f5527b807e19f2817c0751eff1bc492f48fb91f640ac7bf815127623d1423f88fb02ea011407a92930d4e1aac35486ad206640bc80c8591087e04ec236927b0a22472a949d3b11e8a03d40a8807108fe4084815849926b623ec0ba88cd8db22334949935ea76340ac9fe88faa74f) (ReplayFast.packedGroup 6 0x50a6a14808ea8fb018ca3e8e8ea903018c747944f28fa4602a3fc4f90c3151f62589176a7734e349dc547b856a4f72a3cc4b3090150dea1b808ea8ef16448bb894b230d51d6122944b21d1513ea2790b4a8e71b0425f8480a8e3014c9384481809e1202a37c063288e3a3aa36c6c1286951a60318e8f0066093481e5465810249f2a30c30728c9515e0318e8f28920222a27d18300c63a3ca2b944f1d8e00bc129823d21d241ac36f9461091251a477482b5043a221c9c680890a5606148a58f7728d701fc934546980c63a3ca1d914b287e511c8b05461847a41ac0318e8f289e3b1c017945728c1519e35d844ea8c3460c36f80631d1e023441f875f28c150fe375943ea8cb1ae41015463a8a2023a900c6bb240151863a4821ca8bf462c3eb9186a8bb135c38d545b85d60d9aa2cc203252b4a541bc545780c63a3c02f823d20d5515636f821ca4ef122493b545380c63a3c8bb945183323fcaa27c25321d2512c8c1823d20d61b7c0318e8f00be092481e825321d2514410e9423055a0ad47bb944f1dd151460318e8f0066221c9c68088a523018c74792910922013c88f544f80ee4cdaa26d28f03f9512e0318e8f2893065c7f95447895a45daa20c6b92881511636f805f056a023497c821ca887129c8bb54418fb6461aa1fc4b911f550f603194371d1d50ee0318e8f093645daa1bc19322ed50d625a8468a85f1f748c5529180c63a3c244849709224a42a15c0631d1e50a60bf8ff2a84f00fc1828202a84701a41a09430a84323bc48253e58082123c9f28202918f231c494541b8c0a172aa03c68724bd500e1f491faa803056c08053fd880246829f2d26d12524d7a9f1c65d1fe520c602086bb272a0c1446588310405018e03190b4a72b15e4228535b8f361662949c30525ae4a541be5291a2c2447c3608480a50f011c15252778d764b7c9158450a4e70f04153414da63e1ffa031c0630299044694888d280c704440318f3704aa0944123918121d240f436d92d724e65002467c8cf229547a6101903ca0231b6c0a7d2d70d5e49da088c48902223ba403280631e6e45dc12a918109321b6c8a5807504a2091c874903d25ae21cc3af821d056a3dfc8c14063a2ee01140888ee900c63ddc03881a101ea053c8a580670146122412a823b048e4604835903d0d5e2332467c52522c1053e038814e918f49b4101414f8222028c24484b7097a08ec8c093e320d5018e7f981450222231c8b080632302131493d855480c7018c8a585a7028a173446391610306126436c806b2022233c46980032472498c5a584c1223e1ab422784df250d018e463916102223ba403180450976095411d8251048e460483590e9207a4fbc1a0814f0d5e2204001821f24da1294101911f060e49c48c348c7918e46040888ee90a4a452c03a9402918f12ac32e8111030605149ca81a721d208ec050929320d50b0e20483ca822309548c088c7223e04442529176822347a4463911f048e40f412a918105863b1c01c86af04a243a408893e5008a458479b92d710f649bc227927589be15428f4c8c7223e122404f8110918f091c81e825523021abc463825121d208ec835806f23d2122405084b722965004036821f124e0d049ec8f77004223328f4c049048e40f412a918105863b1c01c86af04a243a411d906b00de028c8f48f3724e206848c38f77060e01a410191bd27dd47a612890e904aa4604037823b20d645dc02480a302ea091c81e88c71bc20c1496b887924da4a24494837928020d0425584991eee45848a585510aaa498428184f90c9a49d2088c11104aa4602088c11122ed231e36d814d847641aa088c14d05863b1c01d91e902ea03b49ad8f37118215e4463885b022206f47f9535ba3d2069c874823b27fa41aa8f4c06f0146095411d918120d60b0c0a686db1d8e0084a008929124e48e49ec91e9229612ec8b0414d85863b1c11d906b0db605348b091e9247224a4a00414d85863b1c11d8251048e40f401c86af20d643a40379407097602848a5806d26b605344668f76a80f1abc36d80a327fa3cdc93b92d6a7fb06847bb806906823d12949c36925250b0e16193fd22c14fb609383eb0c76073a9adc6ad26b50b0e055806f047641ac36d82c309124fb4260914b223e4f644939376858701bc055918b00861b6c05185550aa203ac3358507058645dc88f81dd03421cf479b5401848e40f43578700a7db01bc25d93ed22c14ff603793eca7f74fa485a53eda16a1d9c8c193e9858a4cda9f2c047008a010c81e8f371d8e47a44658831216a4b5c12890e8a7c7027c88f91771dd242d403286ad0db609448748f450e7a1c041a08f3712523ddc0d0923924da03d4123903d2723010422882030ad64e429eec6db04390bf6420883f24da1d7c10192df043a50c41eb82fd04ce0fe49a3c855113e0d3a28ec05f2849145e28b86090a39208e3af93d911fe00849a3414d8dca01b40f884390ebe4b849ec88ff08f202940a68822889b00fc22653d98dca01b43af93e504394f5e16586f324a501ae0359420a7970e2421553c58cc6215c48953c384ea1a929dfc5a90f594eee2c8846ca76f1a4439953b58e3202b413c53b1880610ba9d2c6e7275111362bc844ca73f102c1e552bda782169495e5217a42e1f229cad27b15b90d4e1a98172a72701a49f753898de2)))) (q (q (ReplayFast.packedGroup 6 0x50bc3579452a82303c49fd918286ab07ec078918300c61bc403d924528223b1c9f4826304ba4f5ca1e83550caa0772a14c0f100f6460c378924500c63a3ca148f7722ee50d402f906b287b05c49eb543580c6518c747542980c63a3c02e9428a823460c37880f100f650740318e8f006642d4a08887b271a0244a2590e9047241ac02f808ca823460c07890b523021bc403d941d0d5e018c747803304060be4141906b047243a4a30918728222114a17d177033a0242a08c23921d203c48c1807b058a1bc4a0e9492850746040318e8f0066249413e82830d5e080c8c180f101c21cfc6ef805f272a221ca06d38d01194e5636d805f27ba50c417283f911254e1e1fc82671127215444982baa60f193c40952fb80f63dfa2cec035033a1674976467d806250943d7867ca4e34f8c2f645a182f216828f4c57d25f53ba6a2490e8919f50f479b482b806a3ffa413c533106e240a33fc5a722ed1686a42808e8b1f2354a4143b58db61c020e0d387043903c68bb941120d603c488f81c100c63a3c774805b006a02349c6892d06fa4604420923925da517a1bec6db25a907060318e8f01e2510c88f40f1a2ee0704763837d230251cc8b0946f01e10df60318e8f096203c607880631d1e514404840f1a82241ac0318e8f1dd2016c41f938d0ebe24b407891810db612c41be9431216a52ac1da90e881e3211493181c11d8e03c40298ee92306018c74786e70d8251cc8b0946f0a4a452c25a93f90ad649a49bf807f0b3e3ddc0c385ea86fb4e34496941120d6018c74786db09621c020e0c0f100a650448358ee900c63a3c0e091810db60df493891870d5645dc25894908a4f4c1c10e437da82241ac0318e8f0382460436d8ee90912523c41f875f00b650c49c6892d076a0df487444e78d2650321dad41120d61b6c078805306823ddc38080f50d4e1abc355903d230e0cb42c88215293a465c0a0437da82241ac0318e8f1dd207048c086db291e42d49c6892d2959070677488cf01e245dc0318e8f0382452c24d941120d61b9421c86c11dd2029c0178053020607c402d8ddf08d2137ca478841107e2134413875f25c20314061821d11fe01ac23c83dd055e0acc17385a110560ed20e0c6c101e2460c3738053096a4fe42c481c10c1e49a49bf807f0b95070607886c100a612d49fc858f286a460c37380b71bc214649a8937f0c9a1552082c031094e4e52078d0b51e6e0414078841300c63a3ca1790e90322504483580311dd2016c0448845271a4a24496837d207a070488f824923021b6c25cc4a926ed070602a81c111890df6422928900c63a3c0c8830506f9070617c837c820b03c416f90b481e33cdc0318e8f285e43a40c8941120d600c4774805b23d219ec33f810522c20224420883f24da1d7c10e9431216a0ab415782b3067a0b8413d80f1288e40f2078c0631d1e3cdc018941120d650bc8748ee900b606440448841109a07c46ef827b052e3b1c05380c50182209c27084e7038203c445885270c0504168f4867f0cf63cdc0318e8f285e43a40c8941120d600c40f88ee900b6377c85a84b9011e401c420883f055a0abc159884d24da1d7c170943104f60cf4a23903d052e081476380a70182209c0e081bd020a202c58f88b50835511e18281fc897342d479b80631d1e50bc87480311dd251f48c09447108220fc124926d0ebe40f425c8305055a51328f4cf3700c63a3ca1790e9032200c4774805b0112504483591e923021b6c79b80631d1e50bc874819100623ba402d883f271a1d7c49693ef1eee515c7ff914aa8af460c378807f283a1c028f4d1e922c242d479b80631d1e50bc87480311dd2511c420883f24da1d7ca5882ad0971511e0318e8f00b6515a25cd41120d6018c7478ee900b6087410c86e50682452c7bb84b928d547a685a80631d1e511ca1790e9282241ac0318e8f1e6e00c4774805b0322022441f875f108249b4a57918129620ab410c92390a4a452c8bb9395223e12d459d824906e247a2a58c2e1049209ec96f903ca95f018c7478f3700625044835942f21d23ba402d819101124e3449686db095e1c02a17c0631d1e3cdc018941120d63ba402d942f230242d48bb84b10a3a210441f926d0ebe4f74156918b08520b84122827b124a40f2a56c70129571abc122903ca90f1b3ca435411a82242d29c8c6bb272152a632a81de919f12d425f88cea94f0f2c3bfc77f05ed5296025843f0b2200ac23680cb0281528e420926d28c2517aa50c8f30b5d527e0278466a93b1b3c02a846ca93709e41e554958e3209e2a08d411047a4602a08d1830de63ba40318e8f292a526c244849d2822452aa4dc0631d1e016c118903d293300cc0465497806a023aa4ad495046240f2a4ad1830de61abca29914b010250748c182c100c63a3c37986af00662104936820305f208e48749461230e514c8a58081108a524e9319480a91703e42b45481a306018c74792450eb6167c34c868922ee06742f5856b0f39514e9c6892d00c63a3ca27c49d26bd460e8c1948100c63a3c496938d28a5460e8c19481289e4604a45903d0d5e1b543805491a772523e017805b0119522e0318e8f23065234835805f291620fc3af944f23021d249ee548d846242d2a45d48100c63a3ca29d45301215226017808ca90f01549fc5485907e4b84a41c06b22ed) (q (ReplayFast.packedGroup 6 0xf6c3c787f4a8d321c42d9546385d60ccaa2fc6c727f1515e4558960a8a747bc3fa545185ca50daa26c4172897468c3fb54498e8a2592a21c7f72883210c276543d869e4c6698c8800a877134c27654378f1e41aaa1ac12f0b2d50a631a924f039e012c064811900555076172906b87b641ac3fa54118d9611a29fdc957247a14ca9f7d1ab10054f8e2b08100a7af1d14401539b824e0cca9bec20506614bde49b87709bc30f9416d8de0a5df15742e452a38f120cca948c4d30a6549c60818334a4ab1d1c4b242fd8d160bf2915c3a30861486e2a88676a34b4694401521792c2239c32f51b58f1e41ac3fb51b3903610ba4b2c9651005462e3779216a30f0ffc1c5842aa30719448e05181a6c60a228bbc3ff071610b28b0c6f526fd2396472852ca297192c88fc4d3207943a63a88802a16b041c0e1506ba4360c4281ec80311ca14ca7f9c3c505453dde2ae85929e6f02dc0e34ee9880a20742174ec7826a073a747c8ab12dd3786200842e9bbf192c23887a50baa15642d748f98c6a4b62474c7a51001235e40f88b291a7193433948cf87ae189405f810d038d22ce3188672912f48244004893912e23a2438c8f912dd216637a9412908722cc4b046e792be237427945a1888e13b22c7c05323b912f602880f885fb1a64399429184460b32141c63503a109f603f92608483017c24d86e5011e4bbc23c41eb897a4952078d461060e4a52060c04128c248ac9764063a30603c4060829125f6452c03186e520d608f485a406380c63ddc85a918301e20a4497d914b018208f4129824120d643a441f875f1271018e03186e70b1e460c078829125f6452c0f580c101c21cfc6ef80770506210441f926d0ebe4b7c10183d7216a08f412993e920d643a476388ff043a0bec13e833f1125018e0318f370dce0a4435d86b9223e51c48c34283a16a0906421858f0182094c14190e880c71b9c2c7918301e20a4497d914b03d603040318e8f1bbe210c42c90e9048241ac37285a110e20bf4a1b487190b243a43739441018116868c180f105224bec8a580c110b243a4120906b0dca210c2c781eb00c61684747485990861b9c2c781eb0182018c74781912946023a421d18301e20a4497d943b22951b9e060903d049242d233fc1d726a1163e8c180f105224bec8a580c100c63a3c0168033006a00c40179469207a447c79b8ec721d207cc11b843f01564a44835917712b63ddc2c6c07723650d56372821c85231c2c060428383d6018c747944b011d07ae8c180c10dce03c40318e8f00b2017402f80611eee41ac0f5914a818303c48c180631d1e030402c805d00be01847bb906b2546452a0f5c2cb0b1a121a060d0b5050640f4060914b2302460c37880f100f650740318e8f03d63cdc0189429271a24b44229263248a167c97d8245046243a4835944b0db61c04356911f22ee12cc2f693e322c107ae060914b23061bc4078807b283a018c74783551d8e00bc0f5938d285107ae8c08291223e1ab4060914b23061bc4078807b283a0a0c81e892d0e021b6c0f5429180c63a3c060914b06aa3b1c0178291050640f4028918123061bc4078807b283a4bec6f084b3011a20fc3af90b523160b1412282310eb64bdc874906b0e2e4fbc9a88f77293a4b4431d851886ab460c078807b27f50a5607b82f685234604060914b23061bc4078807b283a018c747817522ee0a4488f80350d5a023c4208845271a48e4931892d25da461c141903d065a46048c186f101e201eca0e87010db641ac1658233290243a2148c0631d1e460c078807b0de250740ba8091108a498c97d84b322c249148bb859f24e10306141903d2302018c747846f018200b401a8031005e447c79b8ec70d9e0a44a3b93f9293a141c2664291a3021b640318e8f093a03040178ec705220ab407880ab125a03ac03b858f1eed0a4607880631d1e03040178ec7015600d488f843f00623cdc0169181093a1b64141903d03e6460c148847911a6235c9bc937d10924f748358079046607b401590e9067603d47bb818527350a4607880631d1e03040178ec723064fec07880770cfe3dda0f6c07927ad0306141903d018207aea46906a818346040318e8f093a0a0c81e8355107e03043af893903d503068c086d900c63a3c24e8283207a0d5441f92e108f23ddc3af8ee920d64f74420884d10b2210c438938d125a233c06081eba1d2091485a40c18ebe41ac47f833b01e201dc0318e8f2302127436c8283207a03848c18de106de4c34130918727d21b34763941103aa3fcc0608f3700a20cb410a8291052a529a060c3f9037a07ac0f68371021e002c2a191b501815046078807700424f62774c283291a40f2467c59f050640f40318e8f282250d47bb88cf04663ba2467c283207a018ca3a906b04c223fc19d928d119d50d60318e8f030a052c87488ff046641aaa08c0f100f201dc8358f77029623fa1aac0631d1e023ca3a90b481f303e409c4283a30203c407091830e7e018c7478ddf00660d548a58061093a0a0c03c906b285e5044047542f8d5e00cc420883f24da1d7c492820327ba50ae1eb826727295046078807728563dda141c0631d1e46041aa914b093a1b6403080f128223b1ca17906b050621cc43d875f25c24e3447f84790122167c0ba814b10463ddaa17c0631d1e127485a823921d2) (ReplayFast.packedGroup 6 0x1e242cc55ffa37a50c2afec3ed01aa0a9aafdc0e126f557e63a9945cabef1eecad555f5911e5412af9c36f083957c61f58ec6abdf184c28955ed87d204d406a81d2a99b1c94a6655eb825e1662af4c1352bc9579e1068262abcb11542cc422d8d4a1ed41168364abc70f1415455e1862e0aa2aefc70b0fd11efe3c589208f6b1ed43df86a4abbb0fac0e755db87fa4952a52c6cb2949568624795a0ab3300f4acc553587aa54d2aa3c05f2a8d552624d95488cfb129433e53e58d764f927a2c4a51e8916ee00885baaabf1e6caaf550f8d96543aaecc3fd21d156ee31c95baab5f1904ad7559f8102567aaebc6ab2a9d564635c9590a9a7102ca6955d58aba53caa91c53b2a4554b60f2952caa7f00c4a9f539b87d64e6a85ac3d921694df61f4937c8a3b12c428e5447807a511aa3dc05f28f5480601c920086a703ec1a940f3836e03caae9c3dd2a7123a61fd88e8ab4b0f84ad2542d80f250b2a33c04128cd0d560368354a8df189ca3753c9894e4f228f4c03f23d152e61ef94b89d8f18e476355d188064d2296dd1ef25b54eee1f3841ea0571b2c9dd4d35810240aa462c0551189217e202885f1a6a204aae7c4032a29573630f95cb8a921992a9cc62d2a7157263288672a89319142a19448ab8f073c0e880ab2495571609981d2aabf0bac09a955ea5470f843178867235a070c95187a2ab87189c08483e103854d06111934091d3192447455c18c9e102c40955bf9252553aa87c4650c76543aadec6450cc556ee09a879b0b2d50a61f69428ab731024175815f070656de3dd8366ab6b19043118662ab67150cad945fda356200c3ff85fd068e202aad9c1e90bb6199aad8c663244e2002ad7c5d323c90a462038290ab5b0fdc92a55ab8cae1044409460389a6189430154358c0a18343cd9434ab534afc33255a782be10241b14ff387d20e6c1028ff326f9569631781c4ab47014c9a8945ea7b718ec0e847b78f6e4f6a91fc411247d14363a88c3289ff13fc2868618ab4300d43568fff0db21ab49af80351252249c91c92e108a2175caab559f8df2491432a88ed91da0772acec3ab1205546632385592a3216c2acdc0330d5e3ffaaccc57b061a04529eec05f27b94e4691c926d27214eee02993baa82b130ca0a559780821aec228559580e203d40d08172ab271bc43ab5591861a080aac7c00f24bd56362828738ab171d5c3dc9160ab130d0410f55878a0a1cca293c6e500da1d7c293558580821aec96f5305803e4c12aa8c4bf2aa1560ea138191271f4e3c43d54278d76509aac0d581159e04245725581821a042c564557f8d5a113aabec4b32aa155ee2599578a487490c3fb55798a0a120aabbc29d0a160372abac6f305824ea2ab9c6ef0eb555562c89554a5eb4bd496f55718c5e0f843fb556f8de24ea2ab6c7b90b8d55ae0c385a70481552e36380490982552aab4c68d0d361cdaab3c7c106cd559625b92faaac706441828b8eaac34afc8c9555f870a0ccaa93c0512a4d26e64dc85d31361557605f8af6a6ef4e344969376aab31b1caac555b80a64da2aacc5050125555e0308478aaab0cb40a05553887e110426555518d8e552aaa7c6d70e01553610882a0aa971414234554980c2551e0ce808eaa8b1a4439d55438b4a0902aa0c87501114a869508200aa7f01740bc8088aa7b13ac254844ea5434a8443d53e780ba05e49f3553b896e12d412e41118b4a04449e05539817e0712a9bc44508821722a9ac62123e61fdaa99c6550f8205c42e555318fde1c5c30c552f8c7202cc0558619077a0742a96c62321694d6e09b935aaa57079c0f48ac8aa5305ac0b7802aaa4f0cb4a7f5525887e110c28955238c3e528aa90c4090caa05c40ee4c778c82191463b551f899e13243759244aa3b10240af81d8aa3719540b081daaa3314bca8bc83711ed545632a816103b9544e1fe8751236d5446204816d03b1543e365947127f2543606881d2851f184c30785ca85170a3c1d4828aaa1715642eb8582aa1318ac37394b8aa0f049c19a550587a252eaa81c6c50e6a540634c879ca9ff1b3410a54fd881e0b563dc865310250b4616a83c105a153ee09493f6a99f0faca6752c98c3e485c96454f98ab222b2a7bc22306d153d6a2b87f6a9a71f1ca6954f382521652a78c165036153be39494ed8a7a524aa75c64f1032103c3d554e98c6a474aa73c96b100146668cc8800903b101440e94d49133227444c54e5816e072aa71c78f062153862b28100a43b100490e54dfa96a19dca6ec6330aa1536e1d1881f085952f61d194bca9b30b7421554d7903e19caa6ac3e3072a10b2a46d48d12b9534e0b38366a9a3193c33951a58e8a4692a67c12703952596392854912c9224e15d88930a654a8e08192a2919f0f74467878f10de258ca5c54cd8c561fdaa65c7810ad1203640e880ca9930e5c21654c78c62234aa62d1db2987255ca60d1ab297f0fec9eb54bd87ce10b2a5dc267051952e6396862b0ff152de3939492a96b193c40c8672a96718ac96454b18fa61732a57c417075a0c42a56c9612957239ca53c5430cbd528e26984f2a9270fdc3a2864b12c9520ea418956a923040ca1b548d91de160aa42c417116a520e8d593d6845708ac9a054818f121e8aa3ec3f710014f5e32593d6a7970ffc9e551bb874646eaa3bc96f11ce51d629d865ea8df))) (q (ReplayFast.packedGroup 6 0xf648ea83010f455e0e12a87e4af030e3c1b242818502202abbfc49b0dca401abbec4890aa95dee06f82c527015de637586a4aeef1d2429956eb87720d9a66cccd910a954e620496ea90d752ec4359538aeeb102c3dd97739036204ab8ec789236121a6b8e8868aecf0f84bb3577185e24d02bb7c2c505c15db62b0855f05ed5dae1e59495859252528d4c22305ba100c8d4531b87f61e9498d88e8aed31b0c152576790ce46b48ea83090f45538e08694e2aecb1e5c3c99608aec70c343d157618f2e1fa2bafc3d90c5204340e154378c5e0434a1b521187c218bc43391ad24215d760228138a423569490887f6aeb7055c17b575980de03aababc7970d495b2631783e12d925692baac023002a0362ba9c445087e164aba8c3f727ad58263a99608ad675d2cb5980da851b0f44146574f801e04eaba6c33300a20cc2ba5c019001e036aba4c025002e035aba2d381081a5d1421757478c6e146c309859a958f1d145635745858a037aba1c3e3081a5362ba0d38b036513c6278884329655cfe13980cb241910561f98414a4e31e24938573d8d861afc19a573b8aba5ce622a9246ae6f05b411557358d8a1cd23f9d3630fe55cce3648734ae631e94402422d85d61e643ca822ca5e71fbc979572f8aba18dc22a8592ae5b1a4439a572b82da05a401557298c6e46c2026c04b009a0cd2941c63725055c9e208965cae4b003c075549581625252a86c63b07d65432b91c3eb2d0b04c4b42572187a2106ab8fc21706c55c76431819eac5b57c41f5863b27da24642dd962d2bb95c6e0f981f906615c663a38ddaad431024b5057178c921e9447485d70ab2052ca34570b8f3618e4b855715865e1b34199571388120d92b88c3eb02620cd402681caae1f01fc0b9570d87be0a349b187f885870bac161570b826a46c2b15d62b07955c26022813aae0f21ac14656edadda1fdab33c3fd1122599ab41c12b2d055c161fb841aae07099c1435701903657dab7fc3f910155bf6323923d11e214cc2ff85b2adf7101440d94d4adf3468c20d56f785c220847d056f5a3461e8ab79c4e328cd5bc620181deaddf18dc28956ed8be2200ab75c65502e20782b64c86f2d915ba632b91e6adcf0e6c9be56e584da0b6415156df8c525b7a81ec64b20795b8e175840707955b8631483d32dbf04240e156dd80de01cc16656db8aa63e520b1c16304555b66201842cadaf1bcc3ac56d58c1e032405a56d387c24752177c5630f661e5417756d181be1f4cb0756cf8e8a3fe2b66c2eb06c55b2e2249100ad330f84b4c56bd816e5af2b64c9630ff15b1e0ee807703bd5b161f48131019e072ab61c957235623a2b60d33703b1053619e814cad7f010c05155ed8c7257b2157c06f266d05361fc8343055e0532b5ec8392b495aee0c28e84ad730bac3dd8364ad6f1c2c12f56b580e205cab59c01302e5596632b9658ad630b7c8d056af85be10c2b56d0a721461d8c85256ab89121c02b54c26304b601cc99656a7808a0cd2b52c40d23ad5a8e06782a0a3cb175c8f256a18f8205c41b3569f883622d48d590e8ad3b18ac27487f6ad1b0bacb3491d90fda5a32b4dc3d323355a668ea87a32c63040cb185697a6021e42b4ac2c51da5254e32b841112a55a4e17680f5065d5a461ea87f4ad1f1924aec568d85d6476420387ef04595a2e0b081acad131e6c0978334abc70fa4af1832eac7b0f44b1e56878f32083419a568584160cbab41c20b06695a06207865723ce1a94b22875505ad59fe05b82a8acfb0f04154567b8e7e1e7cb0750e98c9643a2b3cc04f0b29597e20886572cbd59de03780770355045e08b92bb813606ca8e8d60312e1045e1f5840d27da533c8e893352575044e0b2847d0b99000e08b8003022559d630386130a3559ce09782ed27c559c60fc92f6acdf0fa420694cf23a2032406786050c162434b32802aacdb484cad2566b87aa466a8e7c71d239d592e3f7964aacd30fa410987990661599e2fe82b882ab05740aa563381aa58caafdc4112bf54f8e0ab93e2a6df15749b7566585da475ab30c62f07c259840e1564581d25912b31c21102560cd2a86c1312a19598690987a290d7223c435565fa99e59760ef80ab2c3d596e32b91c0acb30f2c0ef96578162587ab2ac11f026200aab29d1f10835594605b9504a6f71364b0f495392a601e49bd53f58d0e4fd2b27c07d03c1593605b95a4ac9709c41e55649878a0eec9e15647878a0eec198564581ce00aab21c4cd0a0a132ab20c1dd01fa05ca177c2ef0f0d58d63839634ac7f1c2c3f2563d87e6106ab1dc2eb2c73088c1b24c158e4e3052b1bc20506693b4e3dc8ed2a5ef0bb401548bba5ee22eab1ac7990fc957be31b84552bde164ab19c63b03a558c63c48336ac5f04bcaf24ec78c760fac7638919039e24342dd962d823e00aab15c4d709b209e29e1d1ff27860f2ab12c3f52c4958a60e881cf00964cd2b13d1f1083958961f98c26ac47578c19b5621879647fc13886a4ac3f07740ef807701d5586e992961b00f61332b0ec6470a65586e0379324ac33013c2365617804205cab0ad1bd04051e063c086a4ac27142c2a9492f899e24bc2635611ab5655cc06f431386260f2ab07c6570822205ab06d1ad2c170f54a6656098eaa1a92ae3c6392b8d581e138945cac0b0fcc8f9560390761062b00c7a30206) (q (ReplayFast.packedGroup 6 0xb94bc258a98c8a0f541fb86651222244c48e91ab235a20eca3e87f508321e7c3c4836f0fc9629e16f83e5279562962068657270207740ab9644b1470f54393944b2e4162863b78937122d627e1fb9484b13b0dc420b4811881e2042c4dc6eb26fd6266a908ae6a63f099c98f95d8a91b51bc3c7948cb12f0f640e1589587fa56c2b5cc83b083946a61c391a8abd30e14b5c55df874a577aa79c63929e555263cd95e8871b00ccaa44159871a0562b41c3992d054f8e08e93e2abf309d4afc50e987fa43a2aafc3eb2abd564631895c8aa5b00f4ac8456787b254b217ac2f50acd233603688cc904701dc41145fd87f617f2a7ac3d529e9490e310924297430facb2a9671066d2e765d08c670bc22e725d0c5e50bbe2e82c49c3fb184162061e99880aa6b0fcca9a58918f82171a957c645255e198ac47c5db0bca178463c588d87ee0fd41f98c28b11739542508e7aa14f51c41974ed59daa429c822588987be1fd2c43c3dd03894ffe0b393feb10b620c54a85d315215a261ce9688b10717642ef8ab2b10350e40e2540182365002c3fd213296561f6a598afcb0f7244c33258518032003c06b584b8df21a92606c51118196056c258ad50bb62d2a38dd851302909de13b871ab047608c2335857b0aa3954c2b8e7a890b1a1c24258798c2618242cb581bb03625bac3bc3bf076e0cc2c3ac64507ee4b1ac39d2bf083961c62758e98b0df1e6c2cd585b83e6616ac36c97b03d22672c35c3f710b90136026930eb0971794c25586981620f2ac33c4eb151d61962c8851485db1584176586383ca2602c30c4a922016056c0a8ad4b0bf59540e7585d87a60712c2ad85522121244899585b83ee0a8ac2cd8551caa615e2478e62b0ab127425490f298d7187c30e8c6ab0a7170c3f2570587aa5c12c28c5e50bbe2b62c27c04d2669613656985e1167d612e2ec8adaa8031594a0058498c3e18745a85837b06e3f52c23c48308ca22243658334a6331b049fc4351a6320d42637d8471742176c63758478bc2174c5d1584587ee5be2c21c48704bd608e02a9822ab631914ad8584190e216c2c1fc3eb2ce20ccc19881f32ca960f631d8512b0770e640978668b0730fcc96248ed8dee4cac476582d83e660b2b86c469002a1a9299fc72d04ce5c32176c2ed267d50061769400aa8b1a1caa258379c2e12a47da58359676079c5755833ac1e1044c18c5c303b958861f49620b05f0efc080582d83ea0962c15d12522a2127473856198d8e1192606c6c72c310c762758c0c86270c74189539f8fd60bac9cf58298c82198ac13c0692b1160960d081dcaa5754ac57481e515a5608e1f4804f00a6588ac10c6930ad1607e0b085c8ad9b01dc03c96ccafa35f442ca581d87d64bde8ff92f70795606e4738664b033468c20e50a7856a429ab7cc3d52df25a42a9ac3752a693a9e75382852011605e82283411e9d60562f08b48b02719042d756178032585aa84c72d07be5422babc7932ead6046ae991f12e412236a5d888d2bb121ae05f872910d5603ebfe81e0a76349240d9428b8e5202fc145429385264ec2c06d5d930174824a665809a4121fdaa80c6c52a021ccac03c2e52f95575631c95d4ab0700d4ac158058c7207421c9c38707260bdac01c38f044611fc14858018d920852bffc8c5042a1b2428957fdafe20f2ab43c39b2d0d5a8e10396a2aff718e42ca57f9819e04940e557f7882257dc16a8172afe30d74bf84293ab560f9cb6c84110cae07741ac96c72702037c3f597f10796525414981cb05aa4a32b92c0112e491e068f387810c315fd62658554afe75dec17057f181f61e0e3c182f6afdf5dec91556afaef619e21cfc39f2d5d5fb61e89484afd70f54a4257db8d8a1e72bb8c63b024a5f6a0acc1592ee122fe45f88e8a23f0fec3258745223d5fa61ea837128de5f9e8d192e4afcb059403781b0afc7010c0d4563387da58caae2c63907da033cae257e187465b62b98c3fb2e615f7e2888598afbb569c15f951c86230f3c18857db81a20732178c2f12f915f660af81acafaf22d4bead1ab2ea15f4e1ea87f6afa3013c99a57cf8f66158c2e357cdae965afa975c6f525d54dee307937aaf97099c1eb8854a7630f9c9d847f987b61fe2be4c38f26815f1e3ae86faaf8b46b4a6657c3a466215417f8288af8317dc3fb51658aa61c948b29215a2c648548ef4c158e4a3052b13c3772c4e42d2bdfc2232f7b0e34ad357bba82e184cbda576381665ed27bdcf7b23ab5d8c8ea57b58c6e146cbda8518aedb0a8438986c90e655c7e08381391ddd0ecebb683ca856f0ecc171971f056d5ee6010801b01d55ede3dc93a0902f1eec40b57b588aa1552bd9c373069d5eb61f282df2f595ec631b86190a02166abd7c2090e620a923e3c7c727415eb620291b2af571e142b282f685e70bcc1b257a985b2088c2039218a3ef0fdc8fb47878976028a2b3c5670f0d5e9e2ca85970f2e11a2bd2c5551fbd4a9e9538258af470bd41e557a18042004c06c579f80420362bcec78f0c4e042c83557318c925cc2b8ed1d50f46040cb8e579b87b65332bccd75f242651babcbc65527415e4e1f09792af2b0ddca1c90b4af2725a44b89791aece580abc7c1f303ea096abc6c75d21715e2e3a2874918815e2610380d305495e1e02180d8a407100c901578582964c6a180c95710ca) (ReplayFast.packedGroup 6 0x12242e18df701161c2437494150d063a1481d818503e6521c241856b0d020c242e08f2e8d071f443e6867f0e1a229401684890b8637dc04587090dd2062434184ad02a207cca4384830ad61a041848f270b834dfc21f85c08d071c34a0a87d10f9a19fc452802d0912170c6fb843f01161c243748e2d03e6521c241856b0d020c24702937f0b831ecc2e08a190d491a061a0837911461a0c3af8680914b45ec8b384ad282a3a4a016c08b0fa219fc24485c31bee0d0438483070d72505401693f90ad61a0c1bc81892d751a0e45288a312821d7c3414df79ed23dc425694151c1d286626b9350805b00b40298ead01e11c3633f843f0912022c38487d50f9a1ba43e883bd0fda1fbc6e78def1b821a94256849303e607d4b8d8cb31b5e350c6ad81eb0b860c1c3e08d03068228e233fc43f09121c2437487d128e619fca1f8df70e1a0f0c1de87ed07921fbc669958b0d4a5c346f581f303ea14141548d431ab60b5c6f28285056a2862386c4890cfe1c3433f84890dd2563a6fbc67f28e61f446fb94651d4537dea3987d11d8a022c244867f0b863a540c487cd1d9633141a0870d005a01540788ea08e1b37cc38487cd0dd24fe4234850309f24d443864df38b82458233fd4730fa219fc12a8eab0cfe09543e88f3b209219fc12a808b0fa237cc856819b1f4137ce33f824f04aa1f446f98039201d37ce38484890cfe01249fc94732a96093c12a87d10f9a022c6f990bd054a0c1c0788341216e3d4c142807101465a2457c4df3849e09543e8900e8cff19fc3e894731bee3d5c79d8df30fa21f3476b808b00be00bc044802f108249b4a308e4f04923c5a6fbcec509363ae26f9d0650936417233fcf570fa21f3476b870901163ceca3984891d0a37cc71b8e6f1c86092472783070d7200e47d88203068221dc43c8e0f109e216c33f881508d215ac0298e05000606f4711467f8072137c2828e91050a19fc05380c48cff1414748828509f2137c6598df7202a3814029867f27f1405601c9599001603127d8d2d311fd3d5e3e88f5701153cee121823d1e753d5e7ab8e850336388a7abc19d032e3faa79dce431e2f425424d90ac9daf45ec749849b229d39e673c8ed7227a125c8ac4ed7893612b48984e799d0a39e42498e6e9d5b3ab474281951c093ab60ce81911e5d393e716903b093640a22b6c56d226243fc24f913c9b130c141838f3a920342b484a848d210d1efe25390ac8bd743fc253913c8b13162472f8e85093e39e22c4c589095a129c8834589a226128c8ac45758aea3a1424891128aeb123424d8e5e8adb15b4889848b22b115b6237849331b11406c57903a89ff505484a408b8116122486487d50f9a1f4487790e50e1213fc029805500923c5c80a8e4f2a5a126c43d90d5271a170ca9f8f5689ff1224c6d8e4f095a126c86e90d528f255f4a1f85c31d5a43ac76b8f57005e016c0c38089108249b4100850081171f543e8808b31b6393a25fc06f0145022e3e887d52192439425f8f57011643540c387cd21de1c24385856d0bd62404424809081171f443ea90c90f9a020c25f90e51eae061c25a857528da137c02e870909fe4374a3c957d287e3ab48758ed7005e029c0458841109a03141428501a02a092483c44ff8fa21ba43e687d50e12432425f84b5010643947ab81870aea51b429c87bf27f2362c27f85011f624d4227fd0c90e1212d43e887cd0faa020c25f90e51eae061c2ba93f90dd251b43df85890c6e362c6c484ff1f6317049bf4d898e121ba428c916124d2135c3d993048f7f020c8728f57030e15d49fc86370e1b46c49bf4575a1de014c02a8335035e3c5c80a830d171d15b62b5857b27f2014c78b44bfa1921f543e884bf21aa12d42e144bfa1921f543e687d121de439438486fd31be412cc6e856b0af63c5c02993f9097e4fa486e8ead21ca15d42b686e503e2018421c8d891f620664c628523108243b429085250a3e3b5c456893320f21db416286b12ae61c343df58dd8fa21f5403090c921ca637448088491f620664c628ead28e64fa686e85250a463b5c876807727d241e2c6fc7d50fa208f483c58dda1921f443ea90e51f6206642f786590cba437425f8554b18b00bc04550c98faa1f4486490788bd7061c2d385ea91eb23d42dc50c98fa21f5486490e50f9a43bcc6e8e4f2792232c4248035318a08f4825805f011e06647d858dd8fa21f54c6dc25520f14c0e3729302b18b1f543e890c921ca1ba424498c4b1b3441c2469130b1af4324891901f1ec2414c0c48341060e0de2341c7910d06508a980d301040563562388e629e230c3478858d3a19a43042538e46b1a301d493558cf88220772b29d18f03ce594ac66c8671226464ac65c5d32b6946668cc9704b19318cca5a58c78c6619cac62c48d094e6312c0dd81b28f96316727941321a9396e31885929c4f396c1838e449c4b38942468e26b1870f9cc0258c18c2618242c958b18c1a19ba8afd15322be15dc8825189b1624622c5fc19b1c3962f631b8592b177152c5a358b982a2459c18390dcb16f066c7eb574f80365d3ac5ad8b5033a129c86458b59cbe393c24681891cde170c70758b38922061489e85c31ee162c68bc857722413dde3188f76b15f40a4246901ea5b70f3c39392dab15b18c48d8562387d20814b1158ab8022003c04e93b0af0b))))) (q (q (q (ReplayFast.packedGroup 6 0x393c35486ab1986377414b85112a893d9e0e0821b0dfa09846608e43196a331c24e93af0769331e7278d4f198e00bc65c8297118a549c6ab894b124e4b8447e8d590dde3554295852319963534283984e998f353c0ce8f671ffe0a6435595271aad32d665a8cd700623b147b34cb59ee2127472786d30fd632d480a849d0062339467193d119de1bbc2918cea996b3dc424e8e4f0da6015480c8031196a339414b850727a24cd46778cc70dde14ac6755019893a1fac80acfff200e1aa43a482ad0eba3b146ed4f69893a01842378e4f0da61b3c02a86fd04361fb423694870f3a133417c8205065a141c2828cb51ece3da47b8c19d032233927b4c08f200e211415692891d3f3a7c1704f679a9e354c0ce86a91ffd32d601780311969390e660821b0dfa09840e08c990436393c653849927a232c43778e429e4f0154aaa4cc19c9e086c37e82611982328476bc6f11c873b2c6564cc18382086c37e82611c9e111c7628cc11a96369c02f86a90ec636a43778e431b59330672786cf087e1fbc30b86110c1607cc97586f1198237a66f4876300c5330672786f1088e33046ed8d550d52017c721c84709623b5a660c6cf088e1d8c3b38f271b724f3ca3c888719824e340178dc7097312c4aa341c1843612e46ba8e4f038235e437586f104c2390c6bf4f61833234320e0c4b91aea393c0e087051afd070625c8d751c9e086c64e8d4700be1bf424e82610da61fac7628d810ec6360c9d989270ebe070225cc4b91af23d846bf821b193a56846be4f61849235727abc745186d12e63f787ed03e6110425c8d7f0d865de225ccd4703e6333410d8c9d00be3d5c6c384410dfa098425c86f11c87360c3b18ec51b0112e635686e30436327421b805f03e21fbc3f687eb03e61a9436486cd1b02361425c87751252249c490875f0e1e08747218d829eaf11043f786170fda184430587eb0b86171437a92eb09121f2435387090676087c6bf4f539e2e1d8c6c14f3b805e1aa4a9e4f2f89d6113a793cd4d1a92352cabd8d529d8b1fbc7624f178fde1facac94ed79b4636446e486f11c9d3b2e3f7876319563b1614c97329d7312a4a4b4ead893a12a46c6482b8d5a20aa755cdc5093a329a751cd9d092232ca750cea1194e368c2488d909d433a8464f849b1b193a8624684a719413a4e6be84991af1086e6668ea104363a4c1238d5f094a3592750c2471aca0f241238ea10436122402386cf0b9e092c2e18e93049e0ef42558d632a961204153929f04293a86123821b1d26358424c8d649d2b3a5424784991b213a566d184a51b193a4e12782471acd086e12782470436359a742ce431ba539be25d88fa999b18441e181dc843708d4123824b04363a12460c6f50b8a1f22225c3c303bd086e3af83c3078e35146ae86db272633d473789292472112c1b28d6f06864c2447f821b00ca358466687eb1aca23046af84b72aca318c3a88d6a91830004023873d24ca4bb466d856b1ada0cb40d0933888971d7c6ae8e6f125248e49c98cf525c21fbc30b86110c1607cc6b288c11ac2110437a85c325d6393c25d86c90d9a357c6b18d69089635b2460cd5d272633d43f5835511fe4c0c156833b0b3e4eb4aca8d6b19b61d4429188c11ac6357c2608b4e9cdf07cc7374e858496091c11a824f03e6249c6b38d451aba39be7378d6f1aca1b6c9868d6d0fde0df46af93b3127a35a4377954b1cf335ac3b38d629cdf1b6c38093b30d5a35a46af8e4f2a9635946b193d11cbf1d9c6b086f11ad51d8637787609c9f1fbc3f681f3087e1b3c352444b8d6215dc271844a9c870ab43b04e378db21b6c6a54d7b9b02552c6bd4db39b8e552c6d94e2d9b4a364c2488ca89b331ab43558d989c47521c2a6949c9c1f1b2cc564e05ac2e587a6fbc13b29aa050250cc5490e4a490a4a0c6ad091e4d7a452c5770d6e1e42451c5a50dc21eb23eac31705291efe08488692dbd1c363a3885c8d070f7c39392428d0322dc45e867f90ce46b447390190f4517ae08481e52da648d4c6545c1880a5dca2c4c65108060772280c0350d66114227fc3e923ae592c3ad402d8fa213fc016825504864122016c7d1005a13fc2808589047a41942538e368aeb15d42f58e6e8b131f4401684ff0a021efc7214501a0a608f484344ff8fa21f343ea808b005a12242c484ff2246421c12a82490aea62d472f901f21fe00cc2e180f106823d8227fc7d10f9a022c01685890912129c24684ff0b8639bc12a890089ff1f443e6808b005a162425384ff0a02093c1248e4289ff1f443e6808b005a1f5427f8589091a129c8a7916731a23a4a280c7d10f9a022c0168589091a15dc33f85011ece0c1c2e0467f8fa21f34045802d0b1215dc253867f060e170470782551ea519fe3e884890dd2504c71645898912444c8bd856d0aea3a1489e80353166170c7b883410f7e03c4124903a8adb095485644ff891214e42c4856d049e095412181eb0b86167c27f90ad093e448c80f98d71ec2228c1a0806903124fc49e980f089ff414c24f9064805b1f4433f802d0d0213fc83246818d02124c3418e7904864172341d415095a519471b4681a0be13fe12194651cf100b633f87d1005a39e412a84ff214117060c4868089ff1f4433f802d1cf20954856867f0fa200b473c8255092613fa016c7d10f9a19fc38688a5005a) (ReplayFast.packedGroup 6 0x341a052c21b00aa091464d80a500aa06dc4409239041e0824052820f1b3202940db875f124e513c082420f814a041424e81b70ebe249c443938d00aa091410792e91ad9083e36787ed064a1e742c887d90646373a082c1b70ebe249c443938d110248e40528055048a0414107829686471474678420f841e393a082c105052f08246af8d65279235b2104c7ed064a1b343ce856b0fb236740dcc6ad09524f32082c539020a08240dc410584121b6c14b81050966358214bd6ab2af1041636783c9077a182c30a94870902165c1538104841f397c6b141b7814a015412281b7096235920dcc6a90d5637746de957b1b5506de02a8245014a06dc36d805f1abe00d435681b91ada1c043568929125a48e49c693cd23d23ae42b58cdb02ea0144191813f01ea33d40bf8d0a83731ab43f683250d9a1e742b5845124420ed20dbc0a500aa093412287ef0c2e184430581f3087e1b3c0dc81b725d635bcaeb8d6d0fb235ca0dbc1b91c9e4f741568d6125d235b43e781b684131b3c3f683250f3a164466d851d1ac907066b788fd1ac906e6496938d012235940cc8d0a836f1facbe3410586462312052c055049a09146b3405584360f0c1e38ccd038202940db81b904c2354408283651bae083c6d2820900aa0a5c227844d19cd0a5e6eb93cf110e4e3402f8297197e00bc6e2819d0111082622081051bae0d0c3f786170fda182c3f581f31b2612e41048299052e0b643528dd10a3632fc37884eb1846374c3a38c64897300d46eb93cf110e4e3402f844f19ce064404784a71b89113ea9387e4889b064449f89671baa0be4a7f420f838202940dc8d51036e333410d8261020a375c9e78887271a017c237820f1b2638b401a84b8841f06e405281b7199a070410d82611aa2041423787eb1c9e1bec10782d90eb9083e6eb88c505f20cf44b341058c22083c0f9860b0fde185c0828d93087e4bac6d2844d09363712226c1051b26393c3778dd30c22083c0f9860b0fde185c21f92eb1b4a1ef43da821b089a14ac668807701ea4a140b980ab02ea32fc6e2802f0e925dfa226cdc50a56334402f8ce7284a20fc0d98822820b083c10d8447006a14442808dc52a8e210491c844d1ba21acc22781052a4e339a226c7ef05321ceca9384df089a339a280c21b088e1404288c4890b8638b2280cdd5006a14049e48dc48a03017c280444f806a017c14b8cbf09d6113c280c8cb109212e6047833d832e347a107c05f04361fb43f586870d921b3410786cf041a37446ea8d93006a12e46d28e2d0dca0cf4a18833b0f92167c6e2819d048112e66c98dd500be1fbc3f687eb0b86171424487c906760cf4a1882190dbe3a1219ec0351102221c91c938d23d214040478ce70ad605d499c41b98e0a07cc36180f3049206dc0e087ef0fda393c3528d610c220f0c3f583c70c2a06e4248833d06ca35bc3858a9b14d21e942e38a94867b06e4248860b0c2a1f443e6870b0b262a446e785771bdd06e60dc8d9b0fa236720dccd49279e221c46a88fd1b2106de052821b1952092464d40f38fde1fb42209778814b0704666821b0dfa098428881b71932327c35680a5194203cc000806519264ab4658834303720ed42448ecb25f632b20dcc21b19621ab436d87ed1252249c91c89450372167c3d68ca70eea129439e8caf08a232543668cc6837301fc10d8ed7248903ce10d80a519421b6c3f687eb01e6249c3af9309286232c419d88c081e7086c1be8ca6814b086c4a086ad091e01b44238cb1086e1b6c0f88c83028a1fac4948927125a48e43af92e1043a50c423c82ad06760cf42cf8647275a32b429585290e9a324c4908077266e4f642ad8c91014a00ec4178451089e1894301890501e647a448441b78a22086c37e8261038233340a284b908721b64030849d196a00d435695a112823ffc4948927125a065c91c875f25c24f3422784790c4a15642698647036e241441a85b3279e341a0dbc1b70372321c0f8882e996b127436c8cb9093a24b49c68d11032e024225cc51104361bf413081c1199a07cc25c8d4900be32d49e7875f124e33042588d9099831b6c65cd3b31d8a365265acd8d0fda1fac6cd8cb50b8a1bd42e186a70f9212249b544b98382333435684a91972330c25c923912521c041da8e37255a356225cc1c1197212a435684b9271a24b41da8cc08973070465c84a90972332c6ab91e919ad332e02f8f711d7112e6356803509524f342b58ccd038232e466181f300a203d4660805f09723ae40ba8197027e083468a87ef0c2e1844305844125d63732661c4a90d5a1b5c3808929124e48e43af93cf1983355c9e48d4e997312a435680350fde1fb43668cc10dae1c044948927125a48e43af938d279a113c9e7856b09be1e741058205065a1cec66b8d5303223cec0478cb900b64cd46654cc18d9a12a435687ef0c2e1fb4308860b03e6330c22086a525d61b4c3808929125a48e49c693cd1982331e2b5832d0f39330e25486ad006a352c1da892d271a12e46d14cc19ab233bc02f81911d7132d63f786170c22182c6cd8d8d08824baa288c1c104361bf41308cc11c86330c6668cb501ea331c2888f670d521aac7628ddc9ecf00bc24e83b51ffe24b40ba819d271a2334a478077199d330e65a85911ed114460e0821b0dfa098472185111ece06740cb8d1c8a23)) (q (ReplayFast.packedGroup 6 0x1a545568c850eae5b3a556c8a3108e13ac503863519962a6c34d86951905228e275869b0d2a15344518a0b0c6a332c6838aad19071d5c3a28d249147153434d868d0e661c944514c658ca21862451cff51a463212423cc65108e110468a848f1146347a423cc83190a11044518846990b110c222866b0cda1862641cc6508823f442468fea98cb3214220843f18c913ae641843f08823ecc27588a31f7212647db4c8389d6228c641848d091e3f82641c4eb0882228c7e484a51f8d228e22088a319063f443eb802d0fba3f347e78fc71f4a1dd42538e15049e3df418388a49907228c2468c831fd5321e8de94609907228c2468491005a1f5c3ee8e191fce3fa47d486e1049e090c7c08f8b008201b41a195ff28c1228e220843f1f863ecc3eb802d0fba3efc7e08fb71f461dd4370849b1c26090c7c3806d0686228ca184c659f66124c7db48a3910a242c4514a6994d2110421f8c651ca2124c7294c65893e12347304a69894e29a2550ccc32da52a36c3f95d28afb4a6454645218c5e5104ab844eb89d626fc2be852119062a846328c87136131967e9866d1fd52a862908aa1190e34746834aa1936215f6668857c901310340ee457d89d626fa294c441088a55b2275cc830c5e464427585290a4210fc4898867235a15f4b6995a50f4655c408180b70f121c74ba389b089d71484404891310ce46b4ad284eb2ae12026641862f232114a6641862f1012199431f85289013148421f89130afa319455045298882111433286410c8a2a94ab68aac8a43320c642862f087e14846328913232226fa290c5211012320c6428d11156914864048c83190a148431784450a521e8c4b0883911ce5b4c081973923222ad2294c43f1f86320c64288090f12366455a85290c5e464c48988672da63304220843f088a36a40ca85db15663e8c3e985c69b5320243c48d990a42354c4f14d998c6e5d4a6a9c441087e1c2c05084ca9013320c642862f137e190c332891310ce46b4b6987a30af63302294cc830c5e06d431f8d530cca24444898867235a5b4c3d18d990ae215ec456869b0d2a110421f911321e614a488688090ead3666221843f0c7e320c31786051aa6199448991ad2ae21c7443395a5016e146c6328d119a222a826a9cc83190a26fa688c3e10c5e2864a6687250bf65102642cd53190a10fc335866d1a22479a6a9c43f1f69331e4898cb8885f0f8c2174cb98c86198a65ac3f70831320e29c8543190632d431989be990706ec34d868d002e009439980d91356331c21f8c8309d313a47dd4c83887e3a5a632c867235a5804b6945219aa62a5c3178cb91522148463289130c86199429c8c830a762a3a663c4e509c63242661d2132ae11486220843f1f6e3f1c290891310ce46b466395a52ae218dcc3345219aa62a5c31786670a42198a65ccd53152e18bc0dd843f0ad632e47db8d1d0afa244c33386630a7218fc661863d23cd15f643391ad2da615f43d14cb99aa62a5c2a18cb89aa7354c3198a8f19a22a4434d868d087e1ccc3928fe3190e3eea6a9c69b0d2a52d454d87570e8a3494683c65123cd334621f84450c6233442ca8ceb8f12040cb304cd1887e111472d4ccb8fd6193c8f34cc7887e111443391ad2da61e8c08187890b35330e65a86330c862a5a660c43f1f6d32e62b5862118ca1784c42891313b6199431f81612a6d32d6221843f2a4a145438e8c93816e3246b369570990f15dc2bc9660990b10fc7e14c83888610fc22286370b265bbc28a87890e3a02dcb644c65a35a219c21f87a32da61e24081857b0b322a42534c441087e12b424d90f0800706f40c68002928b42ac2d68f4e8e271c4c38a82d2914b1ae402093011149023602d84af0119241602e89049213018401992f4920b00cc0c2808e91970f7c39386210fed23061f395c68d6706541bc45838d66160a423c8471fc23f4c24a8fc69093212477985771df921262bd85791f7d211e4238fd509323f12423c4ab09263f22228c04108a120ae37b87e4904701ac67b47ad8ec637923a6c3e123e655c2367c67110411b366b08d6f0b4a3592364c7631b511b0e97d81de8c074d54976458380763cba2adc7451bb50446674876319d500262d280090221144603080310322023a280c529115912e6036884689031fbc3f582c12dad113e01a81971ffd113639289aa86c31fbc39943259952369424d8eaa86473ab4650848f193d0a5ea958add1686078c579421b8956124c6d240a59b46371424a8db280ab0154052821b0462358210dc1f300aa083c36486f9046208dc6b38d690fde1fac3b187571ad5083e3f787ed0882612a104c6213151029610d80a500aa08c464d40a580aa08c411b80a51acd07063f787eb2739029602a82310fde1fb436c849d014a10fc36792fd03824ecc10487ef1ad2561c6b142098ece35aa0e0c055014a393c37b8231124e4b840e040a580aa08cc1188d5d014a127436c8209006a56841078c8d1056064414b420f8d5a00d4107832d1ffe568401a849d0db206446428297928224a4493923925c206e4abf95570c4a15642c184d30c8e5082107c6cd0fda1e742b58941244206e2104c0550462357a0dbc7ed0fd61bdc1b087c8814b01541188d5f00aa08cc24e806104624ba4496938d1d72357402a8231032e342a02ac055048a02946a241058332) (q (ReplayFast.packedGroup 6 0x5a2a4d5c64528f9261e913865e92eb1f44b0749498eb25c62279c4f3206e13ccc6484f30fd632144ba8949270125d6279869b0d1a1ccc2268ccb0c62005c49d802501b21fac64289b1135626049c0801f004a03ac4ba8987017e3aa24bac68d0d3e10fca01879d2311252600f80252ef603aa49dc6351995237e16d92288ab7237c49d44f38d361a34279873312921a543ab855b0cda27143a2844d2309156e328869b0d1a13cc399894906c2110c222855b0c3113ce4a4869b0d2a1d5c2798361088610fc22286330a9a2a6c3a286510ce618643eb87dd00aa365c6e48de71b06030469e4949a62218cc994899d1356271422694ec908f13ac503455b92921a6c34a8757138a11342ad44f386c2268c4ba869b0d1a110421f84cb098e15343998539133a26ac226862b09a60f5442394cd12ae257c8d588dd09e65d444e287eb0c9e332c64286351302078c0de841112f63ce40ee951523065652513c53d0e4a524a4bac3a10d1a1a7c40f8651080619cc216863107c61e743f449738e4a1c9c51349498a9a268a4a2c9452115240632685c888e7100ca54443589be114a1b0c36114d2124c4ba890108e610fc21a825520f92406480843f129225d41b08a690932364c642977c9293005c244801f086a028c0ba8a6912ea240421f825512e6093c12187d70fa22a0c6ba89489507410c8029083210a0d0c1838fb094d312244808975087e11046c68949087e25d4220843506c211cc12a907a92eb25d41b0849f094a123448084350912110412a8da51292449a4bac90106c2123424f8489088242246b0894892e7095c21a490186c210d4220843f120209544b9848d093244624b9c441087e43fc25291468aeb19442b6c6350ce511ce220843f08e643d425590f088e71264249910286c310fc21a897306c211cc12a857486c325d421a856d06c125d621a836104ae090c127825512e610fc3eb87d120fe41c48049045215242ac020806d190e4c221b0c361087e25cc2448975091e3b6c34d8695087e29a43ab852b221929a62a885550c66332a1b0c36112eb25d4244894922e11a8e3e580de86c3007c01280eb12e6123c4ba843f09120d8488682cb0d450d861b0843f12e6123c3b1910a8a131034a8a436189121424285836093c718140e7450994d2278c28484350912110c2228a83154a1862554c8211fd52a96328855495071a6c34683bd079201546e2873504aa0a82534c9730912110421f848f1d2a10fc2aa8c85222525d6220843f1d2a37121b0c68d06c225d24f1c69b0d1a1cca4bac557190a486a4b9c441087e43cc21a8973224a1284899825521151a8e351869b0d2a1a34014801f002e1a7c01285550aa203ac3ab863305925a024b9c4411b46122489e8949990a15522bad097091641fa239c4732202123c8a84473892a122c8844435887e110421a87410aea25cc2398435088210fc8668491218915d6239843f088210d43a08575092225248888975047a0924827901b279e00cc440926d28c2348c887497588e610d42ba8491087e41fa4a4c435087e110401687408aeb10fc22084350e8200b421f8441086a1d0423985751a4644e22bac44108e644ec21a843f21e600d43a0908b047a092482b9023190e4f3a239c43f088210d43a08a690d361a3424d84a712ea634c2ba802d0fae43f487d894913c634946cc873308e643da4f1c69b0d2a110421f8529158e1d5c87c49498eea129c24d8441087e17642ef8949209a08dc80b80330d725184183969692eb10fc22084350e8225ce3ee85748e83615424d84b1094e43d2388c6530c311ade24684991cad10d6220843f086a1adcc2c8d231cf51ade21a8d15087e110424684a51a463992239c725155110d668a8a690d361a3422084350b3e11cc24685d91a4a366455487330e4a399a239c44131aa10d668a8a690882278c7318e810d6e2a943a08abf156615bc4ba864308e61fec5348abf0c3a25cc6418539087e1104c2c8e7b194a10d42ba802d2586206c741891112262a0c3ba87a7115a46b41ea87110fed25d6561869b0d2a33023a0c69513c611047408e631a2a1a6c2228ab51d06171c32987571cfe1dd437086b7086a1d144ba87410f4d2ad64f1843f088261640168e7a954b1a344f1843f0882616473d869b088a36642c986050e6639f455a8aa493c73454534869b0d1a110424689e31a4a36643998aa51ccd278e2208d15091a12947328e6b087e11144f185930c0a2ad601685c693c7110468a848d0aee29a455a85e513c60e949ff8e4714e236cc6d48a7e9b67110424684a51cca10fc1b8802d1cda1dd41a188a51c6208dc7124da99a2a15dc5348ab50bca573c4f14d25b1062afc2ea8ab49a471f5c2ba4aa58e4a2a9268ac43f1a2a38ea294c6530a51345621f8e13087e39542208e510932395c1248e25047a38bc1298e45033615d401687d71cba389c668c3431f61330e2528e6494d33344534843f08823a846614d118e4e261a683c50b053a036a668c43f08823a846418cc3990a15d2660c7570e8a39fa641c441087e320c72a8e63091639c2641c441087e320c24b84a321e5320e220843f220212448924aad88821114c484a0b8af23bea451c4eb1301211e275869b0d1a211c45186330c6a1ccc50587250a7a3f5a451d311108f228c42384eb140e18d46658a9b0d36) (ReplayFast.packedGroup 6 0x110421f84c70a7262a251ac96111ce464a4f8c789140e26742948a3513e21884c224a358a52281c4ce86212d2225844b188e71076463451a863f0c8a2a6c5568a76946b267455a457d8afa2676004986c8afb00242be899c940f00244ce457d8726002429489f1140e18841ea8cb912222474478883b0afa463420e841b146e29dc1b7837707e2297c55982eb04462aecbe496a1253a0514561879f2b5d276e8d590e8931b27c42f08aba89d7002474284ea91470f3c1bb84188d371f04722468d8c8a11362a583a7930e57621c9c62107ee1d1495740258c86188455a401f87a632d2004c01f08061a6c34680250e6600241c986052c3d0e4e00f869b0d1a1ccc004898d089a28d42798e25152e27143a3855322b9002600483e50725007e51a800909e626fc71291970c42260445183a70a52007cae789c513b62a6c4c695d912d225bc8d688e70cbe26e431b94812ea5228e0049197114527d61f282df24050e4e1c9887e8e1b1914aec469587fa1c3200fc00907ca48740048695003e629c92949db88020b6c90c40179f1a3fdc15a8ed08013005c54780090a7213cc4df83a709d627d44bdc6430d050e9ec31897a86c30e9c9eb427986c2276a014c2dd1c85005e5478ead002e09e4688802907ce18ec0e7813f08970e5cba142799d5a2a3c688844b1b3218ec1f3869b0052007c00b802504f203ac0e7813f0caa502c16181729d5b13cc2a980089a230f9c31c844b23ce18fc004853908062a5c1d0842b05ba27144c68d112bb5393e3eb859293470afc4d14d5387fa4c7a54dc6450c822b0a547cd53001213cc2aa4a258e4e576a505c3e31415110e3a290b08013002434d868d088610fc72787353079268eb7593ca899320cc3fb400989e626fc0048ead099125ce1f3932289931324ab489731346095484d49a3887e1324ab49105088244a40048e750922268a4b9c69b0d1a1cdc2648009088210fc894910522b6123c4d144c980120d845128729151d002621f8441098e1a6c3468737146a1224220843f0992093c0a88973153644a488291530fba1f5c3e886bb21b2457c03198b7001136e6142909a95371a6c346873712e6458a51ac4f30a8626fa225c4f3137e112c305869b0d1a1cd4a928db88897184422584f3146a0f241de83c31c4a007c01280eb0aaa554c16e82cf047e10aa51ac70b0a720d841de83c30fd6289454d84f3137e19141d087272bb6536451a4db98d361a3439d854312e636e272ec3c91cb93b5e1f196d89d970fdc9f74a918c4e1564085948c8d3f174c32f4393880600a434f8e5b04da0e4c1e549db952217844ed4ec5871221fa756c53b0a7e2a3a42ec3fb10b913961f2920289c713942718e9a952b465c2a9493b92762a52750c3f508353a160f3899c9d030f947744e6b9f6a61c47eb4e5fb142199a72ec055054538b61d387f686470c8c716486b87ba21aa72dc05507920ef416d82a29c4b1a6c34a8e250ead393e34d868d087e5d2439a85169c8f18e4ba94e4387ce10aa712c4f3152b26fc294c029003e390c32b84110a52206c7124529933a391c29488a30a860d8432b8e430fd6196434d868d1b321ccc2a98e4f152a2a3c39291529c9f1a5421f870b125d391e72181e912f539161c794f6952b276c2ed8a949c870d846a989a29c6f5f1445b497592ea037a718c6411431389e2028e269c5f1524c5d4e27903652f2712d7f703b9376ebfb98ce9b7b15bc45648e191c2197a6d9d2bf0831166e302859a956704d45594da988220b526ccc63b23cd1b9e29e84d30dcd365e204815f28b5360e3cd95ea952f1facb744a5382522a5a222c441088a294a692c223071e096a691d06b12c60eb4b014d1585ee5daa665c53d294533062a98fd6990f11247da4c85afaa2192424c8491df1320e0f19626956710fc222863930dd2a5e21f84452ff5291e1f18a4695131044a8a4a8385d6102cadb4a7f8922386a53dc4112c3d29c61ea945294b30f6c8f7946e94a71954c0f4a4ba3e2070a523c2eb06fe0cca50ec2eb06fe0ffc1b14a178c8614ec9644a0b88065322502c39b2c6d27fe91a866693f70ff4957484793f613cc4238a890c4227fc21f844509d62814a798a7f28de258447391931511211e6a98846940f13ac50b484793fe0be427983610d1a1a7c54b884727762a443ce878f1fce573cc42484786c2211a4ffc3611aa6211c1b089fb1aa629ec52393bb024e4fb45488361151e1a6c346843f0e661c947dd8a0b1fc527ee54183d509e6110c21f8445140e296431084eb13fe27ec52994f30c822acc48991ad0fee1c7450c87271496287431d80d50a35281e6a984f306c210fc2228a9709d627fc50394f30c4229c45488ac792262afe8d6946e956726e43314a83950613ac1b08d53140d2a0e1ce8017088a56ec1f58127154a2a0c3c4950727360efc0e793ed299e18140ef820526692a9627989be950727fc1b086212d2225844738d5314e32a54c4298289477102caf449ff87aa13ac220852927fe2a9453b83f7083611049ff8445087e27fca798a71116e2a0c8d6946f14752a962948361157e2acc5524a69873a29a255fc4f306c2354c54b4ab386c22acc55f83711aa6291a55fc6450c420f5420a88bd11ce2ad62a18664956713ac1ce83611aa629a45034aa59aa62a6a541c44127fe0e744ff8a69824e)))) (q (q (ReplayFast.packedGroup 6 0x1bb2482cd4d0ece355246ac7ad0df2174402e844503821b0c02a88d51a7a3554357805f043d23563d686f90ba2017402a893b00be241446a87d31a8124ee37c81c10ece3532482c6d500aa017ca18875f124e575c46a87d91a7d2356357821e8f5b1d8437c805d088a07043618ca30ece32b23b0c6f900ba11140e086c304a239e237cc4451ace1be41288ca88df311142e88dc51b6a18443058d1f0ce219740cc83a51755174602e84450df217446b346f980ba174437c8d628d8717446b38d630d861be62558d648d8717446b18d6700aa34b43578d450db61cfc30883c30fb21f4c3808d6d1ade24a4493926d0ebe54b49cb8cdb19ea03d40d186f900e223343618d608df324b49c689270ebe24a49368d6700aa34b43578d451912326c01993dd011a2494a1582028ddb0f7c9ca46e980aa1abc3558d3e8d9f01546958d3f1a824f7497895d68383070422286cf1cf2359a367c05d0ba3184430587eb08521b3a2b9c60b0c2a49fa21ac56b086914ae18e8d3c888b1f7402e41059a9e041464c43578e921d1461f431d8e923d5a0c2c041247249b4228878f040501760c28dd900ba094c6b94185830a36bc30887eb0c2a373c24c831d1bd60d5c6f885c70b4a1d1463e4357863a37ac0c28daf1b9e017424c86d900aa350c35787cf0e0237bc494892724da4b84a96806b0a5633c46818cd3034603d41ac8077119a05cc6ad859f047e555c659431d830a36bc6e784990db201743f687eb063a356c379844506ae08fc3e787c9196637bc2cf95570a034eac4a5444580121fb43f781851b5e373c18e8d5b25fa1bcc0fa84990dfa01741b786110c2a37c42e385a50fbe1e643c497570d96313c63c8d9d0ae615e483582e5071e318218ec49900aa350c357806d063a37c4aa793ab27810c7603680551a86126436c86af076a087c493833b25c214020c2cdcf030a37c430883c3078e18542228d9d063a340c2e585a91a6a356c1b6834b18c212942538dd903d632ca18ec445030a37c418e946b1bb10c7602a8d431b3a1aec020805d0fda1b5c25286030e7a4b546f78cf112520c9c07a81a324724e44228804b0ad65f6c18e444580ba11143758dd90ba212c43748cb28ba3061422286f90dd6356c3b086ed196511160c284450ba201743768cb30ec2356c11c8d728ec301546a18df11bb21abcaa78033125a4e3402f808f033234a2376c05d0dd309446b945d1888a376425884ab1966370403a87ac888b1fbc3f686c104534c1492f41858c220f0cc18405d80aa350c6c58445196608a42e886e91bb21abc0c286ed1b5e170c6e78d03096201744829589271a356c496932d0e02098c36a82c11bd51bb602a87611a85061602a8d430dd2376435785d10452362c2228cb31be21b5c37693a31b5e1274acd935f02ea06140c889271a0633c497080f526ba555a376c6e900aa111412f46e98dd21f8c00486e91be211146598d8b1b9e067402a8d4300661fbc3f686bf11aa1a9407986ed1b5e550c6ad48d58dd237c42228cb31b16373c0ce85d100aa350c0fa8d5b0686259c5328305094e33c4a388d9c8dd300246c580551a861fbc3f683bd078e1ba438487cd005a1a946f78331060e290a2e8c93b0ba223546d78d3507860f1cab385c30fcd24ee2e881f511aa36bc1078d8b00aa350c2228cb300661afc3608def1b3a518443d926f2792373a46ac5d111aa376411e8d7291ab01546a184451966362c3b0d59b032e34a22e8c33b1b1601546a1844519660f0c1e38d5b06ca0d8c2e187608453362c02a8d43088a32cc1e183c704520cec2e88d5b06c601fc3b0cdaf11fe24ec44345d18c220f0c03c964e8453362c2228cb30fde1fb430886150ec2020403e8daf1a06061446a8df10ba20d142d68c6104523a8c24e93050d82376246ac0811b5e32cc02a8d430fde1fb437b93050e12566c6ec47618012016400e8d8b0fde185c308860b1ab623546f887611b5e01fc9758d031b9e1c243f486cb068237647a28d9c8ec323546f88d5b1b161fbc3f586e51302221c1aa9423055a340c03b8cd3056a1d846f549819b1601546a18445196624ee9c6838d1b9d23566ad80591b161114984888711aa24ec03f89811b5d24ee6c584451ab60164984888711aa260449d8dae930332cc47e8dce927718441e1807b03c111162228d728a031bbc3f687eb0f92167c23c8499005a3762222c4450a0209546ec893b1b9e12642528daf1b3a1eb67bf954b0f5a37aa49dc2551bb2140403a8daf0932373a280c501127609546ec493b9b1601546a186af0db61c04494892724da1d7c96b939319e2340c423c04500e215f60d080a289e724a41da44459b16111412a8dd90fce13cc280c23b1ab513ce02a8d430d5e1b6c3808929124e49b43af92d7272633c468180f500e2170c0d088cd1b5d11166e082551bb212ac6e7431d9b3a379402a8d430792185c1de860b198a0aa428d8285063911061db81ce854f002415382a30156497213ccc6f18e231d42eb8ba4801300244238278801313cc4df8009088209e449d89b1088a187454d89b90a0214a6a55896e8a03002449d89c52ea2281a004c00909e626fc742898089d72b1c32f444194a609e221fc6490ab2187432f8911235623c440087fd0b5e0ec42804279954a13ac4c089f11c8e281c2be8529131a09e44ce86210e16) (q (ReplayFast.packedGroup 6 0x353c183834318850c9602a83c7077a0cc4192819d069e0c1c4b344f39b0a372c6ab8ded2a8e4be49e7434f9aae0c1c0608a431a921b040794325806636146a3805f064a21047b0808e864b1ae43f7926d25be09ec19287271b01090601982411afa372c6d18d1d28c201840cb938e848300cc1a78d791a8e34340cc82410b4a1f446c3434f80660d3c6d58d4b088b518443a9546869f00cc030838d108220fc93692e128c24f043e88dec8693083c3eb805c8453083c19e805d020a08f411487d700660d246be8dcb1b463474a308061032e55021a4c033093636ac6bc8d4b28c2067402f95408453083c38487ed0dd61fbc114433d841e0cf408287ed0fde0024c168322867b0174082820f199a01c43eb860b0c2a0cf4360804927f215f42cb433d8fa21f5c19e80551a5a35946b68d6f1abe1dd4452433d8fae01546ae8d2d060e35b2184c055067a34bc69f830919a90cf66768307061a3372192c6bd0e690c8e3829398843701546a0830519dd083e6b38055020a017410d825f0c220f0c0ee81f5195201f419185c3041e371419284a706790c966bf8dc5064a0cf66c986cb0fc90c96004819d00aa34e430883c3106203046738dd501ea1b146e892a1069d0c8e02a8d39195200cc6bf8da500c20c941918175011e210441f926d25c251846ea8dc50f964f046eb43239afe0c94654832300aa34e46bf83bd078e0d24a3883311baa0c1c19e8b8e8693015469c8d7f077a0f1c197956319cd0c8e654832306910d3e65f804b005602ac0ef43499a3e065c56a4347a4021ebca44421b820a086c1a3823b00aa34e46bf8d5125ba004c022804919ce364c182942710e621e43af92e125120d24b5a834f1bae0d0c3598dc4869f167c2e18da51b8a123498143499aa20f0c1e3833b06ca23fc2e18da4868f015469c81051afe01741de83c719fa0d1c17c8331065e51c46c9823b0d7601046a88069040621cc3af93090f96375a1a3ccfd0436015469c81051afe0d1c18383051baa339ca3880451b2608ec6a880a300ea36946e2848d12b50d1e10d8105047633f46bf83c3078e0d8c6a88341171a060468f421b820a0d1c6da80551a7235fc1de86110786182c1e38d1f199a06841978ce71b8a19c4182865d18a2086c2e18dd7047635441b28343188d0d1e02a8d391afe0ef41e383491e2e374c1a7834706620cbca3881a10476364c67e8d510d76010436f961528450d3e02a8d391afe18441e18305304a339a1a3cdc51a3e0ef430587eb0c2a33340d08ce7039e0d1c6c985950af21d1462b43499b4a347c02a8d391afe0ef430583c70c2a371466681a1065e339c0e78305068e364c2ca848d0af231321a3cce700aa34e41e483bd0092552c2b98dd10a0e32fc15481bd050a2ee2082c105088a01741a38ca904a2359a1a3c0551a721fac0198d67085220846e287d90fa6196468f8dd51bae066435c83471b4a3c5c6e986dd0472354402f8089108220fc936875f25be0ac410e434780c2126c95e426b80be5262134c075074a5afa0e0c4d30a41068e36b873c820b0704222805d020a068c6a28269047e326a134c7d304d235bc6b284b12a9e249c97088fd274635820d1c055042e097436d826903461c04493826b25c21fbc78b8d610a4e4c0c37786cc84d7068c10b83c907861fac6b582cf0639068e6b28499094a35846af8f172a9635ac3b18d68820b01740e0826b04d210a43ec87d3020a068c1a48251068d0d2636d8055077a12c402f849d006612a46e68da31b223c5c6e4834928f608749cb8ccf055a33ec03b82e124f24c921a4c88124da4b7c3b1827b2b1a371a1a3c7ef194e12642528ca1193e3c5c656876319561b1cac341a380121b6c30883c30fd61c04494892724da1d7c1a381df03ba01dc1288caf2a5a325407a81a3119a328478b88fb195a1a5c0c2831d193e014cb22434780664f7449282b1855a4a3a082c05d08521fac41086590fa609ac1348105056208e46a742b1896208e41288c98820b18441e181df03ba08e403b8d4f1ab2094464c81052b36553c6a5892b24c649842cf85ec84d701543f58d2d085234dc41087d90fa61964682826b056208e41a342b180aa12c41584347877a18441e181df03ba01dc1288c970d9e0ab499282e084d7015469b826b047234aa135c05504d60ac61288c9684d7085c02a8d410fd612c40cc805f0d9e4af41568d332ade14aa0e0c05d0df20704134c7d90dd107063d6805d0382111436185d10df22354482805f06de015413483b51252249c496926d0ebe4e349ee83f90fa6350464780330406249404782e52f96227c1a781871b9909a637c805d0382111436185d1120a13cc158826b0df201740e084450d86241436d81f124da09a449042b180ba070422286c30ba21be43d688d5120a0d2436d876106de01543f58a9904ba10a43808a79124e0f5420b875f116a276c9ee426b80ba070422286c30ba21be43d688d5120a0d1c1a486db06de1fac3ba87a10e02249c3ec83a10ebe32346f38c6927ba0ac41ea92e7082d09a602e81c1088a1b0c2e886f90f5a2354482834706921d841b780550fd61bb412e842918d20f5420b88b5116e46b41348c1105b230dc13587431916202a134c2690e425f0440546ed8db601543808927125a1d7c9c693dd0e9609ac6dd8d3d191600cc1018925011a) (ReplayFast.packedGroup 6 0x4d7c69d8a4118a6313c493864b0b921f040a2932b18865b941fd8bfb06a21c84174891e836f01542cf85a50b4e35040db8cf280030024082820f000a017405281f500aa1fbc3f683bd0c221fac1e386150d5e07fc36594710d4a0cbc36986f70e02171c494926d0002314c6278203044e00f462187a519dd0006004820f0d5e041400280a50fda1fbc0fa805d03fe1b2c35286d30e0224ac931892725c224a49368055078e0ef4a38832f0f3a15ac30a86110dee171c3c481890fd6086c11493c10b4a000463e85e7124a0894310988918660b5e4ed8956845335e41828ce08437086c6c341ff8012083c082800500ba07d437e87ef0fda07fc363882b0d4907fe082820f0d5e00140c480a50dfa07fc6c08da71bba1b649af83071252249c93692e10fca080c035800119fe11e42cf81b683ff0024082820f0d5e00140c4805d014a07d430883c303fe0b5c18486d926be014c4948927125a49b4970938d040201ac1148cbb19ee01f49984229860e0e346808caf00fa15f20ffc055078e0ef40828331041e1abc00280a50e4e07fc5fd926d1cba24a4240935f0d91062602e80a5000a083c08280551a6e35f435781891b464d7c494926d25ae3394a388dcb28c200cc653823b1ac901760528005041e041402e8d912746015469b86af0fda368c9f2935f05f20c8c494923924da1144a3395850ad61e7436287291b8d01760528005041e041402e818904521abc19e8d751b1a4d7c496938d071a327c11d8d5e867b0cf46bc86d90d5e56849af873d193a24a44938cdd05364b84411433d8d5e030419e83492b4236ac1a780410d5e1fb491c926d08a2519cac282030ad60be43ce86c50e52369a1a4c6af0fda328465793e526be0be4494923924da1144a3395850ad61e74362872d19550cf606086af069236ac19e834f9252553c3e58dac867b20c419e8ce0869320c4357935f12520cf411d8cda867b18441e181dd053703d40d08045272108a602a86170c22182c30a8d31240a1ab402a8d2f1a5a3414227823b192d06269d18004814b00141078189041e001411493a30dfa368c75580a50ec637242408d64845312c424c84ab274632846cf954b1b4e1b242408d6083134e8c74a4005841e1bf40828055000a097a088c371082901b642c85c8800b083c082805d0fd601b400286af199a211c14d87cb022235646a38cd70dae4b5c0ca873d10f249b49498d4924c624a420980490d961c0441093f9093219642b58d4b045217a2088cccd108e0ef4002829b0db6044466e8189007a01242b986cb25ba4fe40ba841f067a12ac7498f531af50cf62b586af0fde185c30883c3076a077c494892b24da498c49285ef04f61964b9a8325a69e5ed2088c3c7199a211c02a83bd065e1f2c002829b0d5e0c9419e8cef0692012496e834f095612646718ce12a963c5c088434f878612e4670951524ad0d2636d87ed0c16185466f8595094a3d14912879d0d8a1c94674433d86861f2c67743258db61abc96b8195060a1cf443c926d251224a41bc83b5068612ac24c87cb1b5a36fc6cd954b1e2e37a214dc055078e0ef4423832f1afa353c67292d7060a21cc3af829b06861f2c6e6429b9a9e0f0c1e388ff1b46170c1b28b1c8313337439e8d74800b015469586db1a5e34dc30b86110c161fac30a818919e6211c66a81950e7a34c402485730d96137c9fc856b0f9634146a083430536221442888ff28624814000800500ca332497d8d3d0ec634ec9d38e29196d0a6e944926306f6104c410865908d617a490282298b3e09f20c4c6db00aa0d040348f451a6251c466a94190f9616a46a0406d841e041402a86170c22182c30a86e900da34bc69b8d2b03120c244238cf3068201a47a295891a6212ac24c8151240a3c5caa58d3d0ec634ea0c4c0551a5e34ac69b822919e606241a0829a8453015469f8d37078e0ef419886fd0c2e18443058615108e165c66a857b189a12643f285c3240901b6082820f0dfa33340368847061208a43f285c3064a355c2bd8cd68453182c30a83c7108e165c1848055077a0cc437e8c4d30a608a2192c20f0db60414666806d0dd201541e383bd06621fac11483b518a624a4493926d0ebe080c0ff803907be1c9c000821d043e52ec13387470bfa222a114c055078e0ef419883c90c16185474a84ab093201246cf8dab25ba552c0d08da70b2e15cc67085070af632f4154935280db1bf430587eb0c2a35f46a783230db61f942e18da300da4f946c8804925ba06842cb8ce528be4b5c6e388730ebe08743b182ad0eba3722107c20f067a095411443239afa0c1c6e542d79b560c1c6bc42418e4e1c945fe4229841e017419e8105045208f412087d7195d090664c8055192e32743f787ed077a0f0c1e38789060e0cc412087d119610906004879f06860d9451c83228453083c19e805d020a08f402a82291a6e0b5c1a482411a7d0b5e02a8d2b1a5e0f241e183c7095a129c24d81511a6234cca1f8f170d821f440798cc905ae34f41b28d41056a0d0c519424180aa34ac02f8d2f0c2e184430586150b3a34c43608241240a4f443e88d40848301546958d2f07860f1c3e880f306ca35041a18a648453083c19e805d020a08f4019822906921f4427982411b9a361c2228d58848300cc12087d109e60f1c1e1836500aa0ef419883251afa))) (q (ReplayFast.packedGroup 6 0x1d9640187650cc9284639391ff07c60e8421889910d3a1a3c0fa81f903e65e3c39a87d720e642cc18387d120025e0403183431329283678a8f35060e3c0a4cec1f703f20f941e5492383ea005400e81f30fb60e945d5450b8a16273239dc73b03d20794500473b9422078c542450b821a271a1cfc39f12ee0e7c561850b0d1e1a8439d879d002a009c09f881f074210c43f48255109321240c78199033637f2424c8491c9206346ff48499246062c7894183830621240bf818b1dd921260c18dff02ee382239dcac30ceb194446b4183831e06640c18df88a17009c1cf8015158619d41f381390a16207c34e868f0d4219444ce88d70ce618cc990873b109227344e389df021a28ca424c849149a28340838a328ceb2b0c0fb81f90cea182c54b46759586207cae4450b9586207c33a8ac3103e0f940fb81f30cee304416f985b0a160a82608c69d0d1e07dc0f997550e660aa2561cac3133128ce77d8efd0f1e28cc3968a2895872b0c1cf8c3f12ed2b0e629839f0d1e005401386a1027231843ce8ac3182227dc52696e110ce204c45b970514b53046608810b18e3041c5064c119dfa1e3c4098c1098c30e7c31894b5132225dc4be87b51381315e0fa801d004e07e4b89817298a7314c62b8c3f13310a364af8963111e20ec14683af082d30fe4c88635296a0ddc4e083f7187d315e62b8c52902720644094c579332078c4be4c53873e25da628c539296d2e861de81ce8ceb194431a88d3073e005401386a1116619d409f91cb0ad2073c1de83ed25661862424cabb10912b0e1cf8ac313bd203e34e8697101d204e00e80270ca2376a407c8131742203a627c867235a5d9c7bd4c438d3a1a3c8cb83ed0e66616a3acc81929bd0e7e34e86970d1e310c62883a50366313ca5a89c11332207c8dd839f05ba260c39a89890eb21c9c3a3918498a3310c34786a11332207c1d191bb26520e7c16e82550a72260c4c487e90e4e267431f864f2bb62702627c015004e18c431a8140988f208c9724c43a30626541f9899106e2194461f881914b222cc4d64c3f87aa52144e04c378c6252d2619c1f5002a00740f992a72f1d304650687b5156d2ff640c8da89757028c12e436d83ea07e420481710f820db25d2c38f2c7d2e86207875a971b18c43374ac3939a5e644e34abb8212042c4fb4ab58a9a19ba4a6c16712992ace4b793d6955b0f640f19794954b171c2e4879f028a50f254ec6532f6d2a6e54d837306e2275254dc9cd06ea28f254bc40307952a3e00a802703f207cc198832f0f3604ea53dc54d0ced29de2a6934494cb0c1496b81952529297e3938a1a94a7286c4e4810713e5292e05096b694833e6c1428f78946f1a743478734946729243c78a9c940f0b94bd949f18a7a4a424e2c4c9270126fe3938725160126e635b8e5081b3006400780d89363360c241968884570bac115499d91ae1e724c6c40d26912606238853492cf195c53d494b881a1eb249ec8190f410b5e16b94b29277176c331492b85ae51ba463c3e70c6a0a0c46381ce9243077cb63844e920b19043664029874200a247ec56502d6172a3e2c4d31a2e4f123e1c7c50f860c2246ac5db2b69147e28f852310ae25a43fe48c78b121cf4ae847f9af861fe2460c3d52896106a419c6450c3a20cca3748a5873a06b2445c4710b6121d61e98a4b003d217e43391ad2e39214608188672da520ae2cb955b0b25208e4ed88b48f6f12d43f247b587ee1ebe0f183cf0c5e5e523d6c651269200240ee47a990ce46b4b6991e10fe91e8631a94d08ec3193c3ae4345868a0d04823474b9ea20d0c7a347438a7a4b0204bc09d012e00aa39ec0ab0096002237cc1df076e0742376c7bb2b811ba603d92608daf1df42c3879c8d9f016c01780888d9b187433146c98ab219042d846c58c9a0aaa2c6d03111650026004858c8d87002446046b380126292352c009315517f6004985e8bdf0024c1f45ed80122e822f4c0092c41179e00496708ba300249d845c380124bda2cec009303915f600496548af30024bab457380125caa0aac00902a908b6004822c8a570024b04452780125d92286c0092c5913ce0048ec689930024b2244b980124f0a240c0092c9111ae004966e88a30024b46444f8012571a222c0090f6d0f1e0049428871b00243da437b8012217a1a8c0092a510d3e004924886930024925433d80124c2a191c00925f90c2600486a480570024015429d89465bca114c6db00be1abc019822928620a740478373118e0ed214ec6af277108a636d86af1059086e14e9334842f497c34884dc841f017ca17826a83ff01d43d441b78c4219142644189a39a2cea082c559014b189ca46405d8092119a002c2dd1041000600293a30012062402e80a5000a07d410786fd020a01543f786170fda184430586150002481436c81b703fe085c37b86a5127a1a9c184935f00a6249c970806b08f233cc033932b01ea591466442178012185430b80550c22182c90281b703ea1fbc3f687eb0b8e31f43f286cb25fa1a9469e82250a1907fe00281890002185430b80550c22182c90281b7020a083c02e80a50dfa0ef41e381ff0f3e171c62790a70fc907fe00480050312000430a861700aa18443059205036e083c36c8439020a017405281f5042e1fbc3f683bd0fd60f1c6a086f70d4a24f435386c70662) (q (ReplayFast.packedGroup 6 0x7c3cf836f06c907fe0d78345139a23541b68a4e835f188c1e9841314720fcc19b836f0e965be420d96530f1222dc45e810310ce46b447395a5035e07fc527433787e6188c1e98c71082a1d34c408789116e22f438e80b710ce239c8c78103066e292431b974708aa217c5218a4f0a171764ada433787a638dc20a41ff8c461904ada85d90cca290cb4e95e5149106beb8e86050d2e05840d7859903fe4bba18fc68f0d421e744be831f03ce009c00a8141066e2934340850b139a463c2f58867149e22dc8c6836d14711a061e9834514720fccb29834514720fcc0f383d30e66106432186808e670d1451c83f30c46079c1e981f506de106c45e88e72df2632c2bd8393149e296c0b087b9302e5e0c0d7433783ce5e6419b862303ce142c4ef918f155a219c1f9891314da23541b68aae866f079cbcc81f503f20e9419b83710e650cde0f3979907a607d40fc8337082a1ccead38a6c866f079c1e981f30643313c45b431f937603064be80c1063e1ccc2098ac3151e0edc19081e3066e104c56181f31032297c4f983f306da29ca19bc413158607cc16a8a5f13810c863998976863f1ccc4bb83370f3e1ccc060897d03c6104c561838506de005401389ed02760c7c3c483210fb2598450f880f146d0cde399897d14a6225c39980c1066e25f2407c64d101d0cde2098ac3070a0dbc1e98015004e27b409d831f0f120c843ec8c711be20fc48ff431f88262b0c0fc81f3066e0edc4f2841315860e1418f49ed88262b0c31783d30c621e6c8d8885f020622dc43a8bfd082a29ca4e8c789187d225e39980c112fa104c56183850f721f3c530831f8c5e0dbc0fb81f3112e0c7c5398a1b07e628c4460988107d21c74b3f431f86de0fdc50f801f18c20fa418f88b7315a46b48ed8a28912f18bc4e889ed07e6287c1f4889694c31ccc529897c943760648ed48518c5e0f4c20d88512df127ce0f98a5f14351cce2098ac3073a0304326869703e654540b0951b076e1034c3b81b10e661f2c2e685cb0c0e39bc988473381821934209869d0d1e19cc3198c11137e1ccc17090b693cb206416a49c987d228b24acc2670e9225648ed4897b1462722060c0c108221a842098ac30fd61a3c34b81f90bd2206434e87350826260c39397f3216d06161c0963a818327041fb8413158603041b78a61151e0fa41db897d03e6297c0f189f3030a1c9c4f28c572ae219243cf889690a31e2445b88510669298653089c0943718bcc518a1b145929864be80c106de18bc2098ac307a607e48c18995136a23a44b491ad0fea55c43c4937d0e4e260a52fca5f0f120cd408196d310ce22dcb824a5f8c5e6112516c1f903e627a61988ceb065d03064f4918312fa104c56189e9073a27041fb80c10c5e07e40f983e906621e2453840c187ee0f4c20b88b5116e46ac8d69571018223a48ed8a2c94370fa451849e988262b0c4be86970d4227a43e4838514a627042098ac312fa07cc1fb83d30c5e286a529c1e312ed27a62098ac3073627a250fc3f7143d28de0fc81f30206042419b879b156d287e1e981f903e618bc638963110e927a6013801d08262b0c4f48173151e0edc4f94a1b98e249c443a49f38ca207724f4c1f5070a315c1b4499faac2107239dc3f306c70dc452c434583ea07e4bde41859392078c4f940c18e4e287a045c68f03ea00540fc81f3030a05d41d2978f305a1c2c39d82f92d124fe44cf9877066a06841b18995068a1f44045802d201e42f484380c12159267e0fa81f30fae1f34824900f20f242fc84383430d760104a2c473b830a0e94bc7870b03ea07e44cf89e90fae1cea4cfc02d133d27a60c283a5305a07d44f481a106d20d144ca49e994222b0c0c283a52f1e1c2c4f488211576286c4c883711509286e34e868f0e6a07cc83a8f05200641cc1868a5e93ef27dc0f38a5493d329843f1477783ea07e43eb87cd0e77412483c90bf0686569c4ca418594220614619839b15860a5c7d089c714220614561873b0eee3e724e3c7d70fb25e3a3bbc18514222b0c39d8027002a04e4777850b0ad6294c0f98f791a12342c50d86b9061a54b44fb887912861e4451b877707de3e6c52091ff04fe56941f8886c8e771cec4e381e713d132267bc8f9d1f3e3e5c77786b90eea15ec18696972a59248e0f98f0520ea3e3c8019071031e0c344e64185830a0e6c619418583ea005400e802703e6248c6448c331f423e147ce8f790fa61f7435c8f9f04ba3e6405184892bae24a449381850ebe3e449cb953b1e7a23347c94c8994222b0c63ec97703d226ea63cc2e52f392aee0fa81f908165e02491cc330d1e1a843ce878914222b0c00a802306de0e3c3ec87cf0fb6248c55d80db27ee040c7d08c7913752aee2448015004e07cc22a8abb217e421c80790af0d764e44adf4c7983d227344e88621283931d6310969098e35bd420c4c6187a650e4b704c538c9a19ba61fc1033159286e1e783d114352eae322880295773c3c85690af217e068c8434a9b8bc21b3254bc7eb082247fa285ca970a16277a54bcabb18e22932542ca1f0d3a1a3c0f987350e4e42cc805830720e529860f9808b005a290c6c4900e8e972a6c51c8a6106ee27421a2ca85068a1d2c7a4434586960d148204a85a0ee0d147a84a1188062842519d4c3119528461d08a11077a10aa508ca111305) (ReplayFast.packedGroup 6 0x3e340188fc1011200d4185408980623f042538fe880673ebc3ee8ffc806300c47f7803300d7388412a8f9e806300c47c180331c4208f42608fdd01123f3c2928ed1041e3e3411d8f9e806308f40198e21006201ac7fd85912056549c1969197014204f2035c23d091202247e786d91fd2023c7a1850100d5023e0198e21011e08d47c6408f8066388411e803101ea06840478ffb0d5601c42448089119a3f3a047c59110f902260198e21282a12dc11e8fee806700cc7c18229155e3fba019c2291fde3fa41188fcf096a51947c6946b1e86061c019884524d100ce01882291fde08c47e794651f3e12d4a388ffb0066023c7ee808904a60c1c7d7408f806208a47f782311f9e51947c68f9f00be12d4a388ffb00663fa4256808f108249b4a3082531f5d08c61148fef155a00c41148fef1fd2126c02982311fba51ccaa88e9d00c61ad41428908846300cc7f4956b1e86149476880770a4508a611482311f1908a611482ff04d620fc3af93dd055a21049368229006624947cf827b1ffa10a4170426b847a122414c826b1f050a6614c8229847a12247d782291f060df4244895b01210df636d823d091200c441f938d0ebe24b49c9930d1e863fec07a902b2a4e465c793430baa8e3fa2118cf9f06163f3c7f48511033a566c1188f82861708f42598fdd03fa08f42598fdd1f3e55d41be423d847a0dbc37e803128e21f9211ecfaf047a0bfe7c18299848a3e7a11ecfaf047a3e3411c8f9e847b3ebc11e803128e23fec3558d270db63e7c1288e210066017c7f483b5043e24a4493892d24da1d7c9c689250406087404782ff06160fe41338187268d08f67cf82511c4212c47f441fd8ece3fda018cf9f00623ebc3b481fd1fde3e7c0188faf05323fa411e8e2109623bfc357851d205a3e3228ecf9f0062144611c8fae85331b6c124c2391f1900c60188fcf03fa3fbc7f4823d1c4212c47cf8eff04923e0c114814f14ca3e3436a833b1fee0b04243424983fa3fbc7f4823d1c4200c47e784b11f3e3bfc1188f8d0db614749c6892d2766018c14c957b1fba1d9c41840319dfe3fa411e8e21032607f47f784b100623e7c36c82491f5e14440a7883f1ffe3e0c3af86a900c60a641188f8d06aa1d24418d33b1fed09260fe8fef1dfe3fa411e8e211f3e09243b4c2451f0509260c9959a847b3fa411e8f8304923e7c0fe8fef1dfe08ec1288f8d20223eba33dd3a31f1909260fe8fef093212ac7e78fdd2a9628e43b48062847b091c7cf420181d60754c3441fd9f3e07f412a8e2083fb3fa44188ed11dfe020c018819304a6092411e8faf03663e0c18280891fba12b42928fcf096a2b52044cf8d1da2016ca398e9d0112210441f926d0ebe07f4101820104f619ec031821d2ab2005a418c83100f23e344228ab6906320c455bcf83155f09247cf48319dfe20c4556cf8d151f08f47cf48319f3e09547108aad1f9e12d4810943f1fba094c7d78831151d2ab67cf82551c4200f42918fdd28e63a745568aaf09363fa2557c05f011e4a8441f806327b20044aa84aad83263fa2422cf9f04aa3884019807700f63d0c7e7956b1fd1148e7cf820f1fde09547108831041e3fbc7cf82551c42094c7d7895b0066017c0478841107e49b43af94611ff6211477f9471096a3f3c9ec83550156148a422c20f1fde3e7c1298faf04aa3884019805f12b6023c4229289108249b41829447040609ec33d9007055a3a7a547cf9f04aa3884019805f12b6023c41f92e10b3e4c0c93e8fce92b706747f44523855a148c74e8ff725424e940314831895a3fa2107c0e11a4e20c471084af0ece083a418c6db0d5e3e7c0378a8f1f9e12544188fe9014209447d7895b029e3d0c77f80f5119920c60248f9f014609447d78fe90db6256c0a78830951f01247cf806f0db61abc25b80a304a23ebc7f484ab029e609c418ceff03423d0a3b4c7631fed0df63b4806285371ab4128824704763ebc7c18f8d304e20c41be8f431dfe0a6c4944a858e125d82278c72d09e12a0e05784fd114d143e329855d0a1e5752539c7e3005a1fa2536c013001e05ca530c3df30321fda52fc567246a12ea52dc103038d1b9e31587250dce1fda52ad8cd2ebd059e329816694a71e244ab969091ab36e4752422d870a08b2364c5d30d9112ee0f288d4805310040144269897609a235bc49b0d6d1f1e1b9978482cf059c3e34a4f8f762aea526c63118a525361c8894c91fb195447e4a4983c65b82521c38515050f261e083c88ddb20643764a3d8e5e581a51cc4bb205d0f5e1eb97c2829b0ad40a64a37ad8e590215bc3ad056d13ce9f684f29463192c8d24a2987b2475250fd6172d6508b6203822c94375864c1145fd87d617f24fbc3e129c511461c284508903195cc19431380aa0c4a1e4c3c909010b56202881b05a9224eb2e94fa87530ea444949f39b66198a4f6c99913cb25f406081e71375277e060899893ab31f44cc49cd83ee07e43f584050795267620783ca912f07cc1f5885112f9203e3b188c08e67280451e8015004e5c7c4ea46a1933a2842340c547190d0c461b882e506210d9631183d330e90cde1e99652863f219c48995cc83ff3b347c482b51fb106be51e831f018225f40fa81f913ee29540d781ff122224748d5883b06da293c3208409066e296c3dd95f306c90cde0fa81f928fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a6a1dac43b087a215a1cfc3e124850e3631b96610f46040c4b096bd25490df62f0946f014a25842fc88e7153503061ea96052d21024e04980c08277012cbcf813a86f70b64148436d8ca20a640ee435f8a0a58621adc3d1082d0d66ae185e113fd0d5689b85ad1edd0d460158139027e0324c024061917a239c45a91ab07ee1914310876500c10d3e4998935235646b4b76434986920d3c5b5810d17510d3e083810b17d10d265e98b8f0212313202fc30d00bd0d1e3ba93be80bf5a5c1014015802a017a01ac01500690d1600a873c812f005404b433f802a1f0a197c01512950cb600a87ac864f00544e24321802a2482185c015118d0a9e00a82a6801300540044309802a1b0a181c0150d650bfe00a86a481e7005407942fb802a17f2178c0150bd90b0600a8780856700542e8429d802a15f214dc0150af10a6600a857282ab00540aa422d802a08b2142c0150a5509fe00a852684d700542864253802a13ca124c015099108f600a846a847300542284231802a113a114c0150889086e00a838c841f00541bd4201802a0d420fec015069d07e600a834883eb00541e341f3802a52920d7c015061100ae00a802a80d301a49e340278c0a077200ec7b92c1d0056013801d0029009e013801481170ff48db4027804e266202dc71d1181007600e8c430115009e00e8c431421005600e81fd002a342c20186a0802b016c0fe801d002a3e8400e81f9138e5b9c045401583fa06bc4ef801d002a009c0f9813903ea271c4108a4f0e96248c3e98c8883eb00747d0405b940207f40d7801d0d3a1a3c0f981f51402007402d873283eb288439a8727148232420d7c999003a07d40f983a504b607f40fc808b1ef23e3c3bb8f9d26fa0c1c0d741fd93ca26641d089e51332007450883e5264507dec3b9825066906e639381358a8618848d740c189c63a5a049ce6b09c613a2048c72d26ca52ca047c3df29661cb48c0408d8c4213aa040c3e9273d016e1cd89c8804725744b1889b107652ba00ec01d0046266421084250121008e00e836f00460fcc1fa83f7132a26244e09381277a195c16283592555008e1ea8413082e22dc45e91ad11ce008c4be89ed018218bc8c989ba80470f54a6689a7232e260c39388cb2fa626ec31389ad2be20e7a00ec1f3011e26641ea801d0046016c4c8808d0102106c3938725116e260c4d38c4f232e25f2046c3f7152e270202dc1f903e60cbc1988a2d0f1225f409a89ad0c4e0234c2283f1262a2702011c99903f207cc4f68023065e0cc409a8103024e1e244d689d512ee189c4099691138225741fb88ef14e2542c1ba805a8047008c4ca8999073e0d1463e4023932227b44cc83f306e229644d6841f073e275200ec08f13321a74347801503ee00740f98023076e0ef4049873513060b8439381b90b3a26440fe8201132a0fcc1b8901325b629643c4830d135a0e7c506812918f908064cc81f9073e5efc63e41fd83ee0ef401183b7003a00540478093037216744c889830e4e0b84347869d0e6a26640fc8fab06e20ddc4ca97dd12ed06e64c187270d1e1a7439a899903e625f44f680c107de21447fa882107e6293c4ca4093811e26641ea81f305b20fb41f4898912fa27b44c883212531023e04784270846024634e86970d1e0b7416f89890e6a260c39389cd23fe25244e0408f9dae1a7434781f313220f6c16e82df13121cd44c182670e4e0e7c4dd88cb21d6378c81f895705f646ac405870d07f22704b808994811b0f5420d88b7235a07e40f9862728de5be44c887890736225c1984081873e26ec030c6211181017e31c83492361016e4ca836d136900d607480e7005615cc178403384c2011c12d403186be0d6c1e54017802e3fbc0188fc1006612947f44033806600d401880170996018201acf9f002e3fbc01a86d30db61b547c68ff7058202042439521248900d60188fc1002e3fbc356882d1fd2005c7f780311f8200cc71080350c063fec7cf805b1da201ec046809102ea06740c381931f5e3d0c77f805f064e08e407a8f8d27ba50c4156833b01d64a3400881d70b7a04fca979368811b00c47e0801726ee3fba02dcfe9002e3fbc0188fc10066388401a86031ff61ab404681b90ad64ee40198e21002e3fbc0188fc100b619f477f948f1d723a740ba819d030e012c7d788611e85023600b8fef00623f04356922280d7278c0ee406180d601847e780311f8200cc7108035002e3fbc496938d011e02347ee408f802e3fbc0188fc10066388401a8929247249d4abf406180623f040198e21006a005c7f7806112825034496408d811a3b4497d81fc80d700c47e080171fde1ab49af87011f9e005c7f786db0cf5017e02f82488067005c7f78f9f00623f0414d8fe8802f01ac0198017156d022603b8200802f2a3c7c6805f00623f0401a8d270d760224ac18eff011e210441f923924da1d7c97094672b2e561410194610c4a09ec17d8303041e3f7400b943f1f9e0d5447f930304ce0cfc2ac864709a622ba00bcffb0d7e09ec0188fc128ce137cacb92e10ebe2a3c7c686bb03e210dc6938ed1002e024c031858304fe1c8c74e974b24d63f3c37283552606247c159855911621de200bcf8d1fee005ca2a420f80623f04a3384df151e3e347cf805f006a0d1c14e8e9d00c6012ca07821b1fee5114768408f951e) (ReplayFast.packedGroup 6 0x26a4277c53b086e10ec32f92c91226261446d83ed29ca13ba2bfc129024e16044d7857f1325160622286210c562a9a295c1770a561496094841f2ee21492295c9af27da138c4c94525a9f60ee406593e302aa00ac1db8523acee0762290c40d04920762271c6270afd12d60aa93bc82ef11140bb89eb0c4211144f58439087a12d43cf9813106a2454320865f088a150c4f544b5896a27bc9de8145082211144f58641087a10e421d85b111ee20dc32b960f03be1cfc0708536896b11144f58641088a27ac21c843b0e8a150c470852c82ef167c2278641096a05140a5817713fa10242718a030c425c041c58a150a461e7ca2d852107b627e2291c641087a10e4c098697106a0ec4a73452194060e2c310814506d2529c310843d087210ec4888913115a46b43fa87890a4234d46bb81811a25148621b84391b421edc6c744e3896a05dc0a589fd0812138c2274511875622b2286c3d50a19138e0a28439277a07642908a1482ef113c32084b502ee138c288899a8a430fdc07089548a2307a421e843b0c42144228ec43d0876144668d93c48a1b10f421d89f307624f12271c1452816138c18489ae89c701ec037843909c605fc7e344e38872398a25ac44f087210f432085b1106a24543208621294d12ce32b846a890b07e49fb446b87ce100c1904177888a05dc4de417b853256520bbc17b086e05dc6c7817b02ee15ac2cf843908d636842428ca50a22346a235c17b02ee0ec42358649087212cc27184b50a1a370a288c61d086e10f421c817f03161494364450d8c3a10dc21e8767255e200c0c5852312d1138e21c8da08967368425b8ca482ef18743248437087a10ec39e852b11d616040bb93c4890b01d424285ce88d718740bd8649086e10f423584b30e7a14ac47584e2896710dc6c78db1087214342598da08a1b11ac0bd861d0c92167c21b843d08723684997817704fa33e2235c17b0c3a192433089111a361cf2013c403004e4b620bdc17b08d6270a117ca0b052505ee222817b158a284c9c080e1277a01dc0a28445087210eca8c86270afe295c135853d154d05ee0bd822f1385138e0bb8580845f07a440d899a82f705ec2228ac50c82189c21e84390afe08bc4828a5d0f3e244447885b1028a052c53a8409070a516a0bdc17b08d7037c39f95ab0f3e10f421c843b0c8e16bc47b88372bf614da117c43d0872604c91b890482f7206c3138437087a05ec2c0822f12262414227417b8c4e15fc222843d087210ec0bd8a3f14ae0f5432086cd278a244448e83b111e220ec361417b889e19040bd86cc889f11144de417b887a10e421d8911123a23c4456883b0b620ec41d58145029605ec20c8a4314c51116286844509c61d942278ac10f42283a222c4e30eca144428e856b089e11ac2868a931582193c20284450d5e19cc40e94db0c6629441f28aa3119e28ba222c50d09c6113c56085210a3a18a421b843d0a461112290c5110a3a113c084810d13ce207452844458a1a113c28884e3158213dc39f844511c610e421d85d08a1b138c3b2846b0a1a537c54c450d8a3a175422285110a3a10e421d95d10e961622271c5110a3a14843b481b50c5214342ea872309c5143632483b511e6144428e846b0b120514271850d0bae299c8c189d88ed325fc18585108e4705142c445218a22113c29084450a3a10e421d81b50c52192c1da88e30e451d9640f8510888b144440f84448e97051407095188e7b10f421d864911591cce31385808d2f10f421c86968e471d1429645218616283a28ec5110ca2235c4d745118a3a266a271c6490a55054e1a58152889f1c8c326844f0c6a19c42358550889f147422784e317fa2a2a271c723089e0b545558a1508d6148454c444f8c9a1c8c271844f036a0ec42888a08889f1d14325843908760ed422788e307e247e429b47238c9a14744cd863329ad14ae21e84390a5512069c092fb09011c062d7967b0a591b968d688672da627443d146d983fa00ac23085948d8716c40bd84188d7f000430c451d88d626842a087591386192c21c843b0a391ad69bf92610d0e003c23446b388d23dda357c6af0bc6177455846af93c217544f346ab8dea23ea352c46708ca003ca03457f886e10f4a37878f0afd1a862a893448d3b4dc42e487bd11f51a5e1da94a08d1f4ef451b9617114d19f60248075014515f621b843b0af9144621c843b0a7a192c28893d68cf7206406f4603887a10ec3248e8f11d1113e21e843b0c96113a290c725086e10ec2a385208bfb5334bea89568bdb0f5429e932689e7078c630446b89e6153429c846b086e10ec4d4857d87aa18ac2be45d1abf614c22cec63507da493c1a281ce8b23219cb26458385d65a822bec725288515e6a41946e8a4f0bac1c194d2871b11541c687892bde630438e8c93259913ce9a2897f036a40dc4e1865108d613ac32584f288d7149c21b843b0af214e42a6846b135115e6994899a8ae714f481e452b876a23cc2d8452793360c2c4bf452591e6148e11785808a3b5d44288c74511c9143621e84390f4a16e2279c43d087613ca280c633156913ce4d4862b0e4a53d2275c63324a113a639f8ed289c718bc3158a0889931c94ab8446b8e4a1482228c83b2e09113e4558ab2888b14e433b44298caa4bba212c3e325fd108e3c48421a35a31d21e3c4f9283e)) (q (ReplayFast.packedGroup 6 0x255c8d586510e8a52fc59a91c115b6570c9058b590a82251c5a546cd81c227c2330c0fb0d990e7e1fb83d12d3d0d861cf836116820f543018a190cc22c121b0c36116c2195c310839f0cb211ac5ac86032326150c58289111226465c46d91ad16a6154c26987251a2e13b46de87f086c3180c5828621073e465c5a995cb122246ac1b08a188e470fd496346cd80fa05ca1cfc62115e2180c58286cd2326150c5938913073e219c8d6871d2da656943d1871f820602dc3c496228d9b2bc43109193122646b43d1878910ce569405b96d30206150c1cf871d07c228645a986592f325eec5ac46c98a861a5e3a2986a8cc3465c5a946038e4e0f7c2a1924280c30184b8245d185b64ff229bc819296a037c33b86330e7e14e45a9844f87aa4b021a6c3a50cae0f548e08b350606113c1a687f512ba226c29b92bb06050d3632b91c1166a0c0c3c4834d06e25a0c593434da77a0f5432b91c1166a0fcc181844f028a1fec20b81770f120fcc4d988b5116e22748d687f70d621c7c3938b052cc62c9c172890f0f1a0d3437187a68a6f040c0958311164d113e317862b15e25dc45a9443d8dea174219fc33f0cc110e6070951a876b190c50c417782ee113c31181b50c8610e41da443b8d96119221cc177089e07940f3899b12f2573c4db86410876206c9de95ab028a10e221dc177036a10ec21e844f0c46079c4cd81e512f2573c4db8641120620dc4e18603132e547407085430a6d10e63cf84388ba34914956807b247d16163de87b3035d15f60b08a9c887305dc31781b5087a10e421d88f4888b100c32a85d108e505de22281771379148ebb880cb07560554291451d8c9247da0acc09b02b2025401541c9839204cc2868345046201ec21441e18caa08040f044f58f3e1702259c24903bd05de0bb897e876b0ed421bc54330f50eae06580d100550a4e9de938102ba53ecbb88327266d05de0bb83ab086e0a4c25984f50bc2176c55c82d5156113d64f789e105aa174c4f344b3852612cc4f789d713c2174c4f3865308225484b6389d307e615f44ee826b06c6273a259c6210bc2176c53e8ab103d2548453783f30afa628c54f919714550a4eaf8851d096627bc40d8292896717942ed84b309e9147628e89790bca176c0f48a79015e2a0228ec621087a10ec2c289ef13ae195c208851d0642279c1f686411396628c39383b129e91616af886210bca176c27a865708220c841f6851d1502294451783770aff1c9c530451d8cae02bc3dc855d0a1f12042e344f5953202bc560447d87aa18846918c74886f0eac0bb8437135e174c4db8a89138510de21b8177075611f40ba841f29f6270c4d483bd0a1e26dc2ec851c88fb197432d8696886f05dc1d5847d0afe1b243c485850c4210dc21d924d277653ec05b872312be237427a872d0d991c8e63a94b914451b262bf85852776107c9b783cd0afa38c454045859572389c2be8a7c88fb05dc1d5856b0b0a11f454495cf151516160bb83ab0afa15fe3108437087a15fc3648aab15724fb42ef8a5d0b0a2a62364c57f0d92188421e843b0e462a7c8cb8a2b15122ac432088cb12ae22b41d898a28e47188421b843d0bbe174c5448a9315464fb452885858f1e51bc4ae88ef0b0a040c334c3a50cd11b2623e8a8908fa2aac5458ab90c765dc491785df25b2032c54c8119012e0e8ca78802a88fb11f47138ac10ba62ae22bfd3bb1336107c1db95150c8604a4310857f135211544db85d9134115fe21b843d0876343c2cc88ad14a50eae0bb83ab0d9226a431086450a7615fa366d24d13091b264db85d90bb6147628e89791342115420f977129f653cc1db80cb0c1a1584b63802a8d2f18842bfc725086e10f421d84ed11ba257cace87f68a3b26dc2e989ae88fb2a042e98a7c87570eac23e84ef883e0edca8a447d875619144d781612a2a546c1db83f1081a29a4277807b01d602ac0e8860708fa4dc2060c371018113be32285cd08fb1e7c4008969235a51bc4c943ab82ee25e42f283ab0bc226ba1d5c3ab07f654840578a66875715fc2ae86390c8a188421e843b08fa22d445b91ab115a46b440083ab0fea1e7c3c485970266157432a97970a1a54bc100447dabe202bc52284ef14f102be32a95f10aba18e423e91b1039e16540e68797076e0ef422e86d703ba02bc100447d8caa157409081330a1a54bc100802b08fa10a2286c6550aba18e40ed81df0df208041e1940889df07a445144e384ce022a0bbc17712fe143422789b709de25e4a8a83b7083e26bc2718a69132513be4db851d0c8a1954201847308d607744d7816b09c6264c277810302621a5c12488eb13b6262a277c65508065b1c23589af09c6264c13589a90c4213ba28ec6c90c42191428e46c983d2266a361c3d5188d1abe2ae95328d2f10dc21e87328cc30804bcb45d1868a07722e7c3f313e516c6a9784848a575974917450d92fe05dc22289c30a1a14ac55e82d5150d14ae2958a81045f206c117452b8f721884b0793810e7e0384321852a8a1b11144de850d0afb15242be450d936e188420885b1277a54540b889dd14d6190c0f483750a1916c68cb8a892a4226144bc89970e4e07a4a9a4581afce52ca2bfc65508d5047e2b2816b023e4ae229bc4390876190c297452b887210ec29b854311c105de4bf81770a5616042bf844f0c82) (q (ReplayFast.packedGroup 6 0x24c735438785be0e1a3d6c3eb065d17de31790b487af46b4be992e30bee0f5a3bcc26d0ef11e9e1ea83b48f1b0ddcc39478187f2281a3bcc2d92bf91b863a787fd0dc214b23b6c2492e7d1da6489891d2ece5ae23b2d66523b205ca2bcca6d0b8506e61ef81b8846303a41184537816e5ed2227d64b301e5ee417b43639036282a1abc3db14310a1e9088912847b0bac95141318eba438a048c357168202445af876501222d7c1ab8b4107aa08f409883f706c62b6c8c18b350a6e105c1b78371164e0b641028b170e8e0a1c5a98725089e0d3c29c85470eda2d2c37e85778142610c2664287847a04c40488b5f06c62b6c8c18b3506ae2d041ea83f70a6e105c16c8b170e8e0dc4593820507d20dbc1438af10c5e194431993110a7243a48d789690e3a46b43d1878930ee591cb2e82a88a6f0d5cbeb8b40850f02445af836315b6460c59a835716820fdc11e924d29d20a1c5ac436386ae2d041fb809116be0f5411e836103c62bc41f69197065e2d4c59a94cd06ea47ba048c357168208f41b081e715e2465c5a9872501210d5e11e82df02610d363228964847b04c4582823d16820b84393809116be0d341ab881916c10d5e582823d16821c9c0488b5f0ca252dca76854116a613ac5a5434d8e4e02445af865102625dec5b094b729da14e48198b52812302442a1949316c10a1e1b18b26847b2c1411e8b5f0ca20c2c40f88d715e2282c5ac8b27119e631c5a9423d960a0f7c0988361050e2bc40da81e515b61c9c4658957047a2d84b2d881b2df62cd4bbd8b2705ca2c5c13396fe850f2c141ef8727047a08bc5b0423d8e8a04d2098c23d02622d841438537168104c61438b4107ee04c411e834d29d22c9c31a9183166a0dc41728357232e0fb49268b53039e2d64315949086af04c41d28131047a0d34a748b27050e2d04582872725b62964839878916b21ce4a7d81292fbd0d360988287168208f48c18b3506ae2c9c1b8834c8a4710344c681dd02ae09221add1db23460d6a1abcaf1050e2d0411e853716c20fdc1ab8b0509e3520c8ed4357847a0a1c5a0853716c20d5c5138b5286af08f41438b410ca214dc5b083f70c5e18cc338853927ae524c4b4871d235a3fcc3c49690869b08f41438b410a6e2d841ea8287313e2d02098c287168208f41b08adb03c62bc4328863502621fac20893bd27025b1c2ce8b05069a2cd451b8a6d2c2e0fcc1ba8613065a0bec81a8b2725b6296499a87892f622d621a6c23d0dda04c2197c6350506073c025829282630a1c5a08b61047a0d8456d81e315e218d43288131164e0ddc1a68b05232e0fb49278b53039e012c0648293065e2cd4172979d16b24d9c29c8357089d0d361438b4106ee0c361fb97ec82630a1c5a0823d06c22b6c0f18af10c6a0f541f595dd050604c41498b3506ea0c348cb80c916a60cbc58b97e729990c361f58283016e1944582830d04a62c5c325872711190c361f582830c6a577409882932c52287c93d429388120db40559348850f08f440f8678847b2d7c11e8287168202461b081e915b6195c8e08b35069a2c5c9de815703ce2bc431083d5061a2c141338091164e5fa41b88b5925ca53ec14988b7016e2d4c919872d2a090c3632b91c1166a0d349de938108220fb49268b59061a2c9c200c78f05ca0dc483581032cba072a186d6c5299e02ac0aa4287847a10141438af107ce46ca143c361047a2d7c0f28adb103648aa11ecb5f16c20a1c58b830d168208f4582864506c2079c57881e915b61004593840d07ee13c459a83710a462d643c792da8a47107ca7d8129077202dc9f1852316a61cb4a5988432a4513c60af839109e22d6409497d889e351bc4ab91ab28fa1e7c7224401abe2533c9f68b59016e2d4c29d84d309e24b242bb9508847b0d840f48adb03ce2bc41fb924d047a2d642bc8b26861b0a1c58b8b6116be1004582830d07ce461c5198b348e670feca24440196c20c348cb8b530c3e1004721919716a60f9c1cb9187164e2cd439283db301252fa186caf1061a2c141b0840103ca2b6c8cf8b2707b2139631087270e8a150c8d7430d86c207942728ada850f2d7c5b0864506c20ff43998b4103ce07a45788adb0c420f543b48b0504ce02445938779166a5fa4172837116b24b9453894fb025222dc05b923319b20c341434779aa3a1dde07095128123533c9f680b701222d4a3b4c36103d22b6c0f38af1249a2d643b4892b164d1da68cb8b5307fa5b148e994cf0c0a03240aa81db0ecf038439ec7510a76452a399cb6107fa2d7c322873315e21c344b491ad11962c148cb8b530e4a152492a438787fe0e1c72147338c8a0d840da81e515b6100c8cf8b2707b21ccc2728b048e671d1c1338d5301160b94070951d16690d861b0873d168214dc399436186c2192c5b0474b87d2081417589e88e7b1cccae8830b01c22bc43b38b6109ee1cfc3a58b05151a2d4c319873d10191d2e3a587328ecf192c1b0473386c2190c5af436186c22d7c3998af106162d0429b836116be1ccc578830b168259ac5b0473386c22d7c3998b412d361d9629b8b608e670d845af87330e971d2c16f8e808e971d2c58b881f1bc11d2e5b08745055a1d7440f8ff88e670d845af95d101c22c145468b530c661ccc5b084f7101a1cfc39ec53910791cce1b08b5f151a2d4c8ed89611072) (ReplayFast.packedGroup 6 0x173218ac0af07da4ef44a481cb015e1ee4b078653082219649de87170de22a540b788fd0fd60fb48cb831b20564a6c029946d0fca0c5427f431b8f7223f420887eb0e16133c022833d027e4fac1e5831b0fc91c5e4a4837d86fa171a2a2d60f25f648fa1c9c7170166137218bc25f293a132a085c377083902be8cb82fd015e0c5c1c98b4516ae2d3c59583d50a8a042c2ae95c513222b7c2f283770cce247441d84152a662ce2085c2fd16ba24b40854511a7fe4e8c4a643938a2219544bf80af05fa24948e08392924b188418b897f015e0bf449283d507ee191438d95bd13e6269c48e883b132d269e59988331639265e8c68371159d25fe3228317015e465c31082fd0cb22cec58f8b3d07b615143328913235a26643fa878926de2b4c2f2854f1fa50c5e057919705fa5c2c18b8b4516ae2d745a783d50bbe151433397c5122525e65a885df168d0c5e057970b05fa25e418b83938e360e4a2c1c3850b0525e632c9197015e5c2c4bf8b3d16762cfc22485450a9e2084883492d8caa47044678317167224b458d40af924a02bc4cb89791335268629d8ad693372b7c2f08b5c92f3265cc2683f705fa19644cd882107aa25e445b91ad18ea1e2438587de92f310641b789789337265cc2683f70c8a0bf43cf919888a311444b84999967e51bc58f499785fa265632c8aa893232644aea49938c0e506a4c8d41126dd0df6303919482172b7c5ae8b2b02162b7c5ae837d1655262e1e295e093131cc439781ae9297252c015498584da0b6415049838aaa1454ad1851888db11b4a4e86c10d8e586a4bfc3ed2a1e286a4bec3f707fa624a4bcc70b0fcd252606489488e0f081c02b47038e061c1c0d749778ac6172a4b2c10b06f9256e10b861892ab54c451e49518aba0a6c2c2845f3179252e19e920c9293033c10040b58c1202d2494c26d05b224a2495c3fb172909661c7825892530fb4b5149218192056a088c3cf0221056e0b2815a9207032448147678c3a1d9a3c3c0750f0d1a062ab8680914b0f04b63833c8fe3195420681df03ba05ac12447678c3e320239ec1af0e671d7451e41138a86023204bc02b02261f4c04b415b82b600aa2b7c53b16ad14360ad811903590c5eb62831688030cf41e540978056025ca7843a98bbe5b2a18bc1272802533c064802b02ca229217ec6552a4224841f69197062e103413681df03ba039c10080cf2d8a072c8ca80510c160aa41e582fd05290c5e4908401062e11cc07091972a420b545ab8b3916360fe42a487250c86134c3a483a902690c5e286865508060774b638473232e11ac31083ed2a4215bcb2e922d27e6182c0448317264a1c7439983fd28911cce3998b0c8adf15bc58a8b51164a0f6cc05870c8adf19143b3856f0e7a2c2a3b3cb3112822c8a39ec5e10c8a248a2b7c5e10a920232286c47301c2465cae78acd15ae13b61fe873c880324a4490919707da548432a84ed03d22b3456b8ad10c3e1434070856f15be1fac20893bd2d8e100456780892cba190c29d84d303960c5c992871d2fa6255c91e85330e7e0072200c4110642100456c450daa422b441f6865503be076c28683c102d605bc56c89430056033cb6281cb159e1e3c08182e506e241aa2b7c3f5232e1d9c56b451187da18e48ca81c98392073a276d19707da548432a8ad3165a2cf430f894912562d143f58411277a5b1c1908b3f1282178458f965d0112072c18b86430a76134c992865f0e3a244448988db235a13b43f887f70ade1442495cad3129203845879521165a0fe48cb87fb12552526a908b2d0caa077c0ed850d07822cfc4a182012d8a250458f4943819202d4304919492830dcc63c450dab8a1432496d7e9165524ae5878b450e7a2cf2494c9251241249e43e951b02c2173447e937100f6181c01580ab2329249643e951b02c219541d2968b03625f9408c80a1005602ac8ca86070b9221642e54923a8ee1c32490c6550cb22484206951503be0a5c070887f06de0b542e895210caa248c5738ac915ea2b9432183fb12aa0b94237979d154a15745774923aa4219540f28ad115be2b3c32183fb12aa0b942379437154a157456c4921a62654ac0b08a89074a06c40509835124224940f38ae315ea248c5774925961e2d1459f89238c8a1c342a59227258524860b0865525de21649d0491f8f3e46a2484c01b001e04fa07bc02101ee526a483c7452079198633082cc902308a44084903819e00aa47fc7b1050923de085819e91eb039c0fc48ef8e924d5a475c61f0d292396102932491c31d244f846f78dee1f22467c40d04da0fb443e806b0a4209240aa96d503bd01ae0ab811900d507161ec81c4919b1a2c78048c78c6619ac2a686be91831c74b3a48b18e8e099cb338956876702c41d98618915f0edcb2e434f869e1dba455c635232e07d400c801b262205742a88097074a06c2453c12d035922763a281b8912f14843068119256d22360af87bb1c8921f61f697f890c34d8c4a84845875648ba421d20928dd1a163e18684908318ec917977125b2032c08c81550a4120fe1f2883d85b6480a418c6210cca48c4a59482f8e3a5ed2416c75b2c1d204e31397d28fab192c8fb47918f22250c409417787da0354b1983cb0faa0aa2006c17700191a160bb8684902705dc483480d82ee247a3e1c177105d1ede1f6832e8127)))) (q (q (ReplayFast.packedGroup 6 0x185629d8b3c816b077c1e080b50df1136e1778799035d09de26d82768bbf19642a982e10a8616522e5c3db26d9165639c89bf213516463e985ca8aef18842b8c5430d2910063c184008ac71ef437d45578e920df22a7c3071e2114be3f587108a4f1af4bb4447b8aba11fc23d80a288ff0124022859488f701c403a92ee88a3141c15243b58042004cbdc81e085fb51ac2e342a39de237ec70881951c31084e34393b684230814b2391ea805b4c4c016416f8fa2132a057c6152f560f2a02dc26f128500de25884a51ca500b601b802d00b602bc17e8ae902de03141d4416f95d20f841da8b3c81134764596402d806e0224a7e805b005a0bf43108b450a861d1442e85831659022602d80af05fa2ba45878b3f07c202245a2864502de1c32044cda9006f084401b802d0cb20224410421180b602bc5748621006e09b401683e905fa1964177821110423b4c3aa82852326262410989130b220aa2108c0370cb2084415188208727530459642a3805a0bbc02d82fd1da61ee414285852c6a0e74c26421180b62cf459f802d05fa196459d850f0d0105be4b4867f12dd030654d92352b8500de02d8659006e20842a180c115122b4a060c05b005a02bc57482fd06b2030459f40378cb220840b7802d0cb200dc3dc87eb005a0fa405786590aa60e4a0b7ca8900b600b417e865902de00dc5ce405b80b60a8a0d1c3e923c5016e01682ef0346016c13683e905fa195420687f12a2a077c06083a90422034c15482a11fd611443978989058a0afc381847b0df50a8e2b881a3904a00b4177805b1da60a1410982fd0f72005c13683e9015e1964544938101120b1415182a10e621b1c35e96130276150c0d14323864611fa1d4c6590a865e9202dc3a9005a196402d85270a5e1ccc2a7452780b60ea4016865910420bf43108feb0eba3fe451e82ef2a420304c46871b0e06203c7f8405b951200b41d480c1015e00b4329862105fa54849c08411277a5c94b2e92d108da0e6c102805b2bc511b61f983f516190ea617e85630cb200b423685270c420bf42ab89b10751149e29388208aaf00b423686590aa60e74102870b0aed0ea61ce86590aae38bc0b7897915120ea22c2c6590aa6150c7e9445185fa1e7c3dc845088db11b42b84451933611444d5446d88da1ee43cf8621005a0bf432c80370aa6150c4da899b1fa511b6236857185fa158e32c85530a863f7a236c02d0cb211b401bc037104111b62b180af0c4200b41f482fd0cb2154c2a18d191fa60e4c364899a872719549c093bd2c1e5c941c9863d08da18642de870b098d158e32a802d05fa158c7f5871b0aba08243cd85c724d21f7a2b1c6550cb2269c17e871b02dd153e1ce89490b0a1e6438487e88a5f4dc42b181610b9a0e7441087e30fce1e64375873c8a1f11943658a1a875325fcc2383a9129908262ae85c700fe4e82060c6550f361574b9794170c6e62f448d800126a225544dd4089881a19542ae87eb27025994124850f08ba4d6a01bc6550f3615741f487eb153a1ee49c084112c1e171c37880892cba4ea44c59622805b02bc17e802d0c4200dc58f8ae914aa2cfc8c9891310ce625c081973b167a2c7c32183d9143102a632184d30a7614ba01bc0c10a9e00dc2ae862105fa54cc1048913123a219c41d8567022202a2060c54f0c8600b401b855d015e188417e953315ce03040888789117a5cbc47395cb15d9153e0578ae507a6190c016803705fa031426aca19164500de01b82fd015e13542a78913123a219c41d975f02225484599454f85fa009226ac2fd15de188451a946e806f02bc57282fd0c8618841048911122648f4433918f124a150c36480371655082617e9192818b5cbc675973a806f4e0407081610f72583c2e6873f08de14d2016c0af05fa1964310802d16762c7c574853f0c86199448988672ebe2cfcc4b8103235a0f6451487f510be1e2431b85990a9e120c0a8402d8a8602bc17e89bd005a26f431086430cca244c48e88671076463c2b3811110ce5d7c01b855d2a6602a6568857d2ece007c59c4037924a1444599402d87a606d431082fd0c861994489886730ba463c31082fd0c86199448991ad16425a44be986b1005a00dc2ae953330722c7201bc0370c86263c590862105fa09ec59289250ae21e2c0b093c50636134c26a80a9165603144d6884b0e9e2032016c6550bbe17945928acf0afa05849d08b2b005a08224dec62115ca190c332891d10760444c4c49bb89b208044dbd79712a31ef44a849b58c8a606a4d9d767122526be2aa8fd28d3b058432a869c935b191431083f710064abc2ef8aef2f262c924cbc99716b926a602491dc8b2f07f42cb49a78aba2084287c7b90a1d05be32c816e933b2ba4baf8b1e932f2bd4bcc8b2a92ff2d7434a8b14929b2c4434a8b4e9297252c4a6848f14fd25367e484a91c29252e7d98fb9093a384a4a4c7b910410c6e3dc831a925b252c066802a924b56045778ad9020e2c9247ec7eb04da267238bc7252fa50df632189f082df155c0b741d3856a3e2a0b7ce2f1fa502be05783ed02de18e4ae28a9d06fa04a40ad80c903a50df654e87b90ca615742e3807f0c725c2cae283ed062a04841a8431587da073a0b7c16f151202ba0d1cfd31f6a3bdc0d18fd482df02bc3dc86532c1e0c5418d894902de3dfc1be431b8a8a) (q (ReplayFast.packedGroup 6 0x18844c586f30f4e244c48e91ad1076217c5f0810b11964a645df91d9178d042e31087a7123a20ec0858bd490bf18841be831f0a52262c37987a710be244c8d6899b08ee244c8d6891d1076476c342d2990f7606145f944779196301a23ac47508ee1a124cdc2eb040a0fa44e1485f8c420df418f852913161bcc3d3891310ce42d448e883b235a196462497d304824a6442f82d912f3150cb6d46f38c422fac4bc8c5509fe109460944ff8f76583c51d86f305d6102c3f584fe93175c04294c31f0a522d5a2c2c5db0c8a0fec3d289ad0be656c2294c31f0b0a07a459e8585063e19141be898b0a52024459888e90f8e052c3d2896b164620d4af891e516a114a60f286450c422fac5ed85db0a5223a24c5c31f0b0a23dc1f386450c42262c2ed89cf0a86197c48991ad1196266c58049cf8bb618843228b130a5257624e6c6210a5116161be80910bb616124d6c8e9029626b24e5d0e9185508f61c2823c90d3041c43449c982961e948f2493b8f361fa23d3c6411275087e354821e863f0c7c0f487a6922f195c2089657270124561f689168f03052c3c0441584de0204b0b431f863e10541be80910bb6285c57e4415931610542ed8641277a05149c080e10cae187c29d865f1222206c2e080df0f3e1cfcb7e476595de574c581431f882a1fac30f837d063e27244e5952b2be231bc04886410822195c9c093bd2d8e03843b28915161d272e18f89c9082a0df4a9583ed01222c7c20886570642271e4128b3e922b14ec32f8911247a238218fc9c7063e10543f5837d0822195c9de96c72c2e1d94b0f455781c2238218fc9c7082a187c1be89c9063e0fb404886410bb6198c48a8863165a2c7c0a58557167e245e208865706410c7e30f831f0c82176c3318913235a245a4e4d7ad0829271e20a837d0122176c32b840b0a921c9472f873f102d270e8d688672d310c7e30f831f1385271614c93bc922f5e6c48b49c397ca42d4625470384e65b8a20ac41506fa1c0c04849c18bb627ca4dec3d1079e3002381c1e90c3e19042ed87030cc526ee1e283bb06651c0e48991ad0e2d10563818415168926d6175838526f926c617583812e460a649a04929925200d41bd4703882a1c0c584837d0122176c320856f25911c0e381885788060b7c42b470386fa2bd43818090935b1e94a3449a78e1a2c3220ac5491316176c322861f0829266e16d918693170df404848578742390a381c7030975105632f83b19222244c8d5923d09a61d1490393d70a5a16ac1d8885686fb0df420a8ad692ff22d4b90441586fa25fc0f483d50a8654845988375082a22f447386212321261e2a194b692ab0ddc4aa497f8f160df459e4979b19a159a4aac37518891e2e1be8ad706fa25543c586550c4211ac2a18b511196190c2f0921692ab25541be88f692ab0b54016837d12aa109460b495586fa150c32286830f15252657690b5164523de0f28aec8aaf0dcc47b437d86fa268432a837d12aa155c20681df129219642a9802d0e521ce4b4a909a92ab0df432a8557081a077c070952109a62b4456f874507f640f24a4c02d1595177eb1e8ad0875f1ca41d7437d8bbe155c01682d51da61cfc4a481e9270261f4070837c9293177c2ab8ed30e7e4e0407086431292573248bc4c917a1177e29d86550aae10342ef81df01c254840f2802d0cb2154c48b8739137e458c0148820922f2b9c88f8af48bbf150c2ef469b82e21a6a39ed4bf18050b1e1ff82c7143918f62a991628bbf00b439c8659137e33021d7c3d130220ebc39e45578bbe0b542ab45718e9206e21bec37d12ad155e2ab863d0ae22c4a31ec55716ad15c62ab85df08e60384322878b04ce18f404545578aae2c6c2ab85710bbe1524a90847301c2245c88f8b80922f11cc07095210caa15240f2895508d61524322861f0e8a27c441b896d122e52fc32f85e11849255688f8bc28aaf177c2ab89790caa11ac016899b142e2c222abc5710bbe255423980e112f22dbc2648957247a155a4bcc47301c213b24aac1e52a422b9c57a83f90e8e0d324a6c1e515c5250e57d8af912822c0a475c645130e1ff239ed5d3017e5c1a399c3fd300d15c639988eb0bbe15c439e48eb8bbe19642a1855305aa250a2b8c7330ae218842a1874510ba23aa2b8c6450bbe0ff43a8880312da20dc2b885f508e603842a1853291d75484611485f983642d45e3473d85aa30ea399c53b0e7a00b42ef82d50e651cf62ef88eb005a0b54584894d10be1a0c4b0863f11ce11ac39e494da9662c2218fc643063d2526488837da47a0df24a1c75d0e923f620e9cecf03a63f92482d55d15c521ae57a80bf1611217e57a886b1611212632195cc81830794060435983ca0d62151c8490545212e1f4898a8c07174c48244258c86180a1ffc3ff08490db6204836c904b175c548480f805a024233ec4b70cf90dee136837a830b101c0c246d78d961b5a28fc64b0a3d20361f0885e851b0f4414647bd87a631c221fc5d3087d1636318858c8f230fd41fb8b1a8f1700b4580471b86ea1c6a3a7d4b318051cce57b8b130e662c6a39ec99b0ccd1cce32288308e630fd4b90472faea22f3238dc3d308291c463ba87908e07244c8d684c88d8f08040ee469787a24b922c0c3d50b011a5610081da8d030f84c05467f8c421a5a2efc02d0bbd18f65ab87471625) (ReplayFast.packedGroup 6 0x302391c42516e11a7eae98b7a8d2707a44e0460187a25c0a2c0c26f241911b63cd81238ac2048ca0b41b98ea206e2211c5430d3d0b5e3d288e910e256ba0a6c46d03ce108c0a68b0b15c60e749f68a692be2033c5898091162a2bdc2e98a16829b11b40f38423029a0b5c57291970bda2c8a16bc1e7073a0fa406783d505ae2bd42088657122e59743a491cf02690b5e0f3821b15ce00b404884130cb21fec474896912d646b441a8c750f120814b44882115de577c6ef9834829b0fd423681e70846104c1ea814d15f22b9413382d71656596c9c080e10b662c8c2c094b3011e0dbc4ab81fb11224d5c39f960f12ea0b84b5445b3a77a055c9c08a890cae1fac31d852512ce15a605986190ad21a4c34c87b110590b5e13385b305ae2c8a2d9c64507ea05d43a890e9011625ac4b6897101c2038c41a88951076546ca8e82b9082e024458e8341115256bc2928b24829b11b4211839d029a16cca6791d30c421814b2e94cf016e4fb41df841127362c245ab8789267d16ce0f384218ae22b820a6c42308da05342d991d30c0a533c1ce965d077e4e6c8748789084225a22d9c1e715c20b5c576414d8c8a0f541fa81e702ea104c9f68ae104ce1c8c048875121d2022c4b4896b12da25c407080e3235a20d444a883b2a3a31d415c841715ce1e241a088a9029a56bc3008aef0b6658bc2ec98348e471ddca8d446d884611b4408880f0c822c2c31083d514320fd49628723164617642e98539232e2c84592838d15c92046211846d15f22c2c46591a30e6111b61ce88110436033c23689fd10a22b8a4fec3d5101e190431089f290a3081442849f38a861c8a408c9f313fa1884adc8af708da628a10dc3e9073a10241758d972cd2592c10d41a9871a2d3a067c127299e577406780c90c0a05540ed975903511c5e5ae88e91665108e21181e913ce2b340f484132a5657c456c861d10222b2c016919701222b5c32085d30a92485c38b481187ea232c4ab91ab11221c3456f8811270128068cd8b8a8847108c4fe8acc93ff0fdca2444238c4227f458589ff15ee203c4e087a7161a244c21189b493ff1884c5188cb08da25842c188e70f4e02424fec6212ac24a624fcc79b2e5127ce32c84132ded270632083f307aa18841ba89c09047208c34b49ef8c6e20324f3c1e9159d25fe3f5841101be56ac9c089e727790a06317897f0e9a0a04c4046d98c6e1b624f6d3a90d0e487a3fcc3db235a1fe23f9c62f31450a263f9828887af0f5c45b49e1806e2782080c3b902010a6e14d8ba493d7392c7d5818b1e2927a61f783ca93cf5254bfe403793ce00dc35c49e7893e12ac2568e5693cb3f8c70e81931df5061e77c8eeb030e37ea4f1ce733056126473049e1b11639c24efc05308d1277627393f50f391a5634a88712e61272653693688d2b19244e441818caa1a520bfc17f032e0604706417f9c9a05fc7aa49db87224f7a399c73312d252fa4d6c559135927662ae882a85e70bcc0d749d7a55a1f924c0c5411301204607088ee8d231a443aa88108f7f175c3df49d586ea22fa1d7c1e3075d1a7634e951a92ab134c4aa49d387aa603245fc3f7117d23860708572902f238492c979a8b43134c29e85a08817102c40b49d18a7a50ea4e7c1b30d0b046c095802a885b2b743428ad72ba2038421695210616273c5648ad10a7a1c941f088f6939f0b5456f442d95ae19d440f8091139e19241858403141618ac39289c313a260341f28de116ca45dc2168ad916fe2e041b7810d28a1273e3928adf0ca2100cb6385890616207cbfb97a11336378439c89ce904f191c41349d18e7203744e7c5cf1d9127160818f3693870f6c1f08b6689c35a742709456937315743188651121a263407387f103f259e4242498b8e5a52ccafa895e8d0b2b5c5698add0bda26e44c5840d0d0926e629e938110322ff4a5a80e101be024430d873f0e2e134c32393fa9317262c56f499b8ca24ef420886ed17fa38124c5c3f70a7a1d149a480e1229515ce26987450ae5255632394f88dcf0f543734949921e2b42342c7250d0911ae376846a8d8f195436348f787f628c2451cccb11ba257cab842f3880e088c1c7821b05e51ea61f087a890d354845c0485fa3a251f2379c37116d11ae68819151094e39ca347d8570e8226e2342cb8329da2e2a2e7cac9017e2b2a23bc3ed064111ae40c80df17fa18d432b84110fd61a3a20ece0527790c7e1b988692169042e18f841d08ee0df4048810b0c421e9c48e883b166211dc8c68b3c883b10741b18528883b0df404885db0c82042c18f846b08ee173c6228c490c420f5420e45cf88ee02445988b3d022222f447386f288ef07a459e446b88d608bc294446b863e23dc1be80910c421e9c4898867129110764aa85ce80bf1ae402f410b8a521fac18f810b083a07a49c0846b07d60bac16180b1167a27141bf968488d714a4085841d03d2195c18f837d01222c8c59e882508d62d4220ec37d0a521074048831f0c421e9c489891d235a20ec23b84ff2fa61c9c3424477883a18841be898b0a5202443d38913235a0c7c27f8476883b262c085831f06fa02443798913123a46b441d8b3d083a1884be9441d90be10741bb89290481217e42f92991835217e45183f516251bce31087a6821714a418f810b03d20794b808be0821714a43f5831f06fa))) (q (ReplayFast.packedGroup 6 0x114968468187e62e6a333cb7311d22df2330c777174d152e56f8ad915a22b5430e854b10b918062e985d9175117ae10596a68bc34a8c56445858ba62b6225cc319097115e606e852f95ae173c74c45178cae10340ef890d277a039c15e82c30af1131e1e28660867f157431b852f09ae0cfa260c2852c1d12f638997348443220c11044bb80fe1c7a0f0c2732419047e206811f2a1a0924b9f81e085af0b5c56844758d161a1c3e444578e2a1cd2227c70b04c506e60dc8af4882b1dcc46544018c6e203466342e984ce2184465427182162eba11ec0b70c0105360858ba281831884465854b242d02e606080b9029a2c2c1388b0f2b9e0244b7d8871047a086c1748b1b161a2c4c34088e885d321c4571423d85d208f21cac5d3259109c6587827113ea0ba21bfc8e90f4a25ac41a851e85d3188c20195cf012219048cf839512ce2bdc58a91db0ba652b2138d3ed13ea08f6b7d81c3979a22745db414f8c8652b2060c0b9161609c405c82e9018214a456640c1959a0f8c58d862101822bdc01691970122253457187a70b0a244c11e8b0c8183188458d88cb07be255c4b091ab1072239c0a7894d15c6070c3d380c102060d364fc8090829f0f8c3c5814f012223a458642e986c609c2173c42515ed09c605c814d161d053e1bf826a81832c540608b1a817310540a680b904e22c7c1f282e9082a02e4138814d163e2cac1fe814f0e8e25bc47394490e3a0e8c310834d164600b40488641029a2c7c32c85430cbe174c1738b2486b30f94174c81b2fc10a5643e83ed00d64704b639727114a10040e583cb2c1e139c14a42e788064decbda80d3019a0554157c2af036109c620a857115f103de3c282f6817310540a680f701725eb458f41ff87ca195cbba92cb1036170432b8411017b1facb088271089d02e607b8657082a05340ff89c1159e2be43108b1f15ca263c13383dd05aa5dd42e081b501222c743cf86410bb612ec1fc814b1222244c42a88f110ce46b417482e70b6e621cab880b9017a1c84395847483ff08bc58f41d3a6722424b6040f7882a03dc0e9880f13822b3c31087a7122246ac0a741d3a32e283a0a7c70d165503de20a814d163e0e8420a80f713822b3c3ae8a0f029a2c7c2018973097a07fc2448517013e17840a7825b03a60d642639241090e19543e0953902e254cc3f2934f2742540cb3a4359882a12dc22b8455164a0d6404885eb08410d6632a97cf0f3a1f943e096a883a714e426086671222244c8d58867235a074c1ac88c12da62c94081924683a743a45eb414f84763e047f08fe51f52074c36a97b9029e04e477c45e1882a284228bc25f054604f422a84cb2b3e49040b8848683ff18844e08acf0eba19642a18555164217943338913235a178450681ff04b601cc05196bf0092145c38e87f72ae20f7c5dc41ff847607fa2f0c25f1faa385c9d1849d1f8912f607b841513822b3c4b98621141e284c25e82a3008e53fc3f295e50f3e2c942f09895165512f6462813d2a4e12f4c5e4a13918a270432c85430aaa2c84c1b80473002028cc288516942317842ed8b2501220ed409c973a941b5c9425f4973882a270456786590e16150c2aa8b210bca3f4a07bc415029a2c7c1d0814d082a2c7c1f3878b141e48bc48c80cb0c764b640bd809101ee25cc506825f285a502c03e80f5053205ca0bdc17b055f0abca054a0f8a522b3a07bc8c500aa0f9c201922f0c762464b2e92d9042a53fc306868901ee164c09f4a0d8cb21c2c38285430aaa4dfc56785db16422826238912493832b3c0f28ae48e3f10f49c4960e882b105438f96fb1382053438f8415141204bc3cd8a0494132a24048839d019e28242e98b3e9413188432083e90cae104457485430cbe244c8d695710e3a4e04b6388e49407244c30149c18e3e1054b7d814d13812306ad29571016e230220ac41506c61c7a4fec911122623c48d695af15de476c58146838a961a0a3a7c0e103c1105638f8657082205349de961f0e9e10544e0474f805a270228fc623036a15642e9843f0a3e16ba38fc14d0e3e1d3c4fe8a0313ea2142501c9f50806467cae78091073a259c32086230e8e1c344b788e70a86197c2e9920b160527f638f814d168a2704016809104361d3c3118b2d0e1a1e944b788e70c8a150c32f843f0bb22cfcc1d8b3a938315c457e474f8e9e21c457a89f510e206e24b3d689048e470a438c39523a64fb409394cf019e1814ba096f08e9f2ba45a28a6918ee4fb41ce80cf14d2024409395dd0c0a47043a7812707d6107c9f68c6b14d2024430a865f0ba617643348c668e9f244448991ab235a23a43a78c5a8e3f1c7c0a6887115a621c44b38ae902161c344b491ad232e232c57e4967968a21c64388adf07fa2b243a3870d069a25a456b91ad232e245e4658aca9153146c306965c90e30f8c08588710c8a245c22288a8922f21c448b802d0371245e4388645115302442ed89cd21d121c60858af5232e21462b88b088f1711143c5437f88060dfc416d6cd2a2106e60dc8ae09023232c57044458c764b6422281d08c2f185cb15477791d22e5238fc14d0e3e43a44b4896f235a239c3bb8ad30806232cb588aca8eef188c0f291928e3f190c3118adf03ca0f8421285432326490c58489130e3a219c8d695a52da61c7c3fa433f88c2117c19f40c18c8a) (q (ReplayFast.packedGroup 6 0x2e432c8253009a047ca86863f0cae006c0749511012214840a2822504f22b4c5a28b2d135a2cfa112c1e915b20b5c56f4163a97e3162095c73d181503062ec80c0808f0e7417c80b9044a058c1059381060604ac19a804704c108963cd968304490cae095809d0365058e17c80b9081a54540b182ec86272bd40f38b4485f70be422580b885eb0fec3a28baa85e72b7c0f28af485db024417682f18122232c4ab89612356239c17885d30e2d0bc632094a685db1904166896f11ce108c58142d38a860b461ef9342859b2beca5f8b0882370be408d80b8858f0fec2b942918e4a305a13ac39d05de1ee476987550ea60a1426d973d0fc908d605081b08237103400b811b073a082c9c080e701d21a1419a89bb04ea093c3f287e9100e08d412382ce84eb005c1ce811b04c24e02105c795041509c62ec982a84c3039c07489ce82c70bac0af838302c6547407386850359046e22580170cb209c408d866904c1046e08d812b03421482138c017081a112c1ce8659036606c408d812b02aa092413981df0c2209c441095df075109c619588c884c320841d4422d83be09cc84e400584c6097c00282f4844b1034108d673286a12ca106c0a10e1606c44eb9642830b1d945a8412386fa09c434f8b6c81930f74b839886809b18ec2dd82fa802f0be405c80170246032416c804c826f1c94665404d86fa08e41f4826d0f3610340c280e701d2013418982a1026e57141784137a61e04dc536804f03ba18342cd404d81d2039c02695c50bdd01361f4826d009a5534106418587360df411c879b030908361f4826d081a061407380e90492170c17680552d25061620681d9098e4df209dd8570d1e1d0435b8cc2824703241be810b1342024432082252be2005a064c0170f360be405c865901920e6c19c81228193032417c82dd0171032625c839b0191048e09d882102460c9a064c2f90172005c32c80c902762084236832682770ea4385893a81931e6c48d4017802e042c4d0837d0c86032417c80b902760fa411c85d1101e18843328911123a46ac41d81850fd6145a105c7990419061633083d50cfe1a0420d413b802e19642a9810b1342082c321813b045a0fac3108ad30cca244c48e83d50cfe46b441d841b0fee0fcc0c2939f042106160858184845b042c2bc413b8cb2154c08589a106fa190c31080910e72199448891ab044a08bc68c8fd707fe199c09d88e90421089608586210cca244c46d8ad70b9e1c94a91420b802e042c32189a105f202e40648273002e042c1cd82dd0c421994489891d235a082c41d89b115a60f543fb841b07e608463928b9684170eec1e285e0830b2df409dc10b10622ec2064c01707360df417c80b9081a19642a980c9027609b410291eb233a5b74b5f8c0d0e16096c112892e8277032400b810b06fa190c32c855313420e6c17c80b9081a082cb6e813b0bd60614108840d059a0a4491f82352b2a0cd20c2c39b0192005c08589a10c86082c09d85eb05f202e420696dd0cb2154c0c2821181ce4e2c2f7852e830b0be405c840d0192082cb6e839b002e042c4d0837d0c8604ec2f580a30e1619641698291231612e441087e082770be405c87890f321e543108665122246ac0c2813b041b130414280de830b0e6c1488223030a00d43e680328417032400b810b0c8619642a989a107360be405c82750416591c106824f0e6e08b49c08210845b525484c421185f202e413a80170736042c4d086430416591c0648235049e0b443ab86ef0fc9082e17c80b904ea1e243cc8795045a18841e48665122246ac09d84c10d2104ee00b837d0122042c24086668193005c32c8553021626841cd837d05f202e4206820b04c209b41028211140a116409d80c9009603a41784261802e0df408589a10cb2154c130870b0665098617c80b90736005c1be82f308b219642a9810b1342098416580910e720b1c99e44b985f24ff405c445985f202e4206801706fa042c4d086590aa6082c169829127020df439f810b0736462c3f2870b0a950bce00b86590aa60be405c839b097209d4206801706fa042c4d0820b2c8e083417991a108b1082e1cd84b90f321e5404881af0fde082c13187d70e1618048ac44b9844a1c14130448186fa024432086210cca244c8d6988888b30df4048864102162684136984915a62b2cad485de8667024430090968653125c899420b8f2a0ca425c409fa5e608b200bc39b002e0be405c83a9013e02441638fea813f1c2c20686550fe2077404f820a85eb1bdc3f342c78bb61612105c459099617143f3401785f202e432c801705d60e14b9b826b0416208432b938114760b2c205420b870a0bac20683e325e608b4523974d06624b4402a82c703b1005e1cd82f901721c4c9c0865904161f44385870912ea005c24085550a860b2c1428fa71fa63e247e282ef311e3342105c71305f202e426093bd2702039c32c820b058a0074b078091097629b40049687066a08a412395f90546590c2a18585135d082e17c80b909824e040738657121a094c9de840d0d16082c2f583270012179c19a8333046a0eec167880705ea0a12105c2f90172195c12993bd0d164e04131826104160b2c3f8960f097608a436a95f889831e643ca87cb09811c4e17c80b90cb2112c41046d58cb2590c2aa85431f291a2e1cd96872bce) (ReplayFast.packedGroup 6 0xace0a282e50b3e011cc5e88c508aa141c2a1827d02a20acc183931b15e90ace73b912d22ae126c575412d8022003c096846105fe0acc2aa804325510d86045833b008e0d841f78383045a148408e8395874a06b2116c40d02ae0554124877f04590e0e023808b07de1e5c20686370cb20044009800f025a118436c877f0c264bcc39a85130cd215521b0c08b0676167c19c836106cf0d9c290811d0ac2505a1b3c40d02ae565412494170c1a077a1b0c08b06720d84290811d03550d860458339081a0cdc1728047028a055c0aa824903c2077c1d285430c1a62f446284550a0e05441b0931b06263e9a1b0c371060e2f7c2ec9156867304b42308598866f011c572431b86e25132176c371133d0ae62ae869c851317643464113879e0bb2045c2b90116044c0e682892cb618841178b5116662cfc1ed83f306e22c0c396944c85730a240238b248513022c0898a89012208bc9de965b051207340a2938101c2174c32080b90c3a0e0c15c82f12fd22cc215ccaf7142e2c4a144c08b02262a2404885d30c8218740e693bd028a4e042a1865f122223c4ad7879f2c1e0b142a186590aa616520e6c06b0b65044e0e68113160615c458a423d87ce48720e6c113011601ac284809116062d44a5989572356056438b4113847a044c0e682890122022ca8d9515076e58a430395212b9e25f405c864526e21e7c4218800839b044c11e8509051202420acd1c102be0e440ac8605024a5f8c0e642898ab2174c14482b928de02944ab8103235623a429d8b3107225f6215cc5d306ce0a260238af9142e2c8a089c08b0c7601ac089951b05125452089c08b047a02442e9806b022602e2080c75d05c22084999406baee201ac0ab876d02a901ae206852103ba0464035860d020108f618d8337047a0ae4048431b867202442849521063602e219cc23d05710c6e58d97e916710ae62e986410ade02341ca423d811618ec11e951b2a2a1424144d7b9076e07441d583a52fc908f611e82890122174c05c85590c76029408192d916890a264208b44847b02442ac85d30c865dc431d8047137a0ae48e081590c1e02e458d83f516122964133946f0f1e0234052830512be0a2429c888f0e3a08f428c42b9872a1cec59c4159a382057c44b410d879e30f41768c24815f206cbf7408b8116056415c810d2702011c19c81612b9e10443dc801d06360fbc9b8949513ba2e940574339821a0ae4ae79381008e0fbc208888d1da61ee4a4a80af26e10b5e56386028573043420886570116011c1b086031222244c478886705ae26740ee814505710b5e04583610c06247441d891310ce0b5c05c975f073d0b5e04583610c06247441d8913235a219c086804705ae5d7c57c963d111a2c7216bd46f15c90436086808b02b31094581410d811618740ac810d14aa0b5c05c840d08360ffc19c815f2a3a0f243cf80910c8a180c91b851e8837011cae78b1e8673011c19c836087ff011c58f42d785ae0cdeae78b4485af011c16b88671226180c048410d82b20ffc05c810d0f220cda1ffc1590c3a022c1ff841b008e0b5c43389130c061a6c04843ff8c3a0ffc20dc64508365d7c211c867086d106e023928b15f10ffe02382d710ce22dc1ca811116710e560238b2a85af5d7c5954159872a0564045861d15ea2ba457187512b9e0b5c4fd439f95c21cc4571439582b2022c57a8ae1073e2b8a0acc50901221874284864301160b5c3318913235a24448d5815907290f261c489a306d10566a8e80e702be05648e34395808e51bc1ca43a797ce23a45ec439597ae23a45e743838c820bc459e43678c8a0232178c5d30a76134c32f8911247a23c4299967b2b5d0bb61b888be820b0434082408b8c42011c04581b503ce0bb4b2d82f116062c9459f8b3307ba0b94b2d8b332702038440d922b01be5dec39f938716290bc604582ed03ce2a2404885d3277a051432b804705e2174c32085430cbe13d44fe42fb808e52b417d42f18122156458f810d01490bb604581e705da197432d836716062cfcae7809116ba476c17889572a3a1d148d5923d01c214d42d2920686cf079c0da80470ba60244a9095cf0a122cb41898afd163e1ccc58743398c822cac1bf8b1c85db022c1768b0316ba19142a1865f238a244a199c5430e8a23aa176c08b008e079c17685432b9e024402386410cbe244c8d6808d05f7476c57c42ed86262c7c089c6450225022e577808b15120b5c54480910c82011c0898ae48117022c577421f8e8a0b42045c08b2b9e087c16bc5d30121087e04595cf0122022cae784030c820b5ca8e838902be150c32f891123562bd421f879f06d20d9c1dc93cb21d20afc10f42d78116573c176408b85ae0244284952101150b5e2e983130c8a150c32f8913235a204215cc4f52b5d087e10f80b8820b174c082427989ce345210fc6431792150c5e580e38ba60232045c64301c6150c5de8be7178a0e9c13387450ba6022c21c8be481c7190c05c988d05ae09e44b6896f12e2225449b88e710760f3c20b837117862eec3a388ef0a86576c13382b90ee2038c961821e85af02e41e7988d0c862f045ee8bcd0a860dc420b88b5117a224447388ef0cbe03842e9951b17d909e6874872e808f188417d8047023608941be80910216190c4d08acb2a5657c456c839515ad0896a9595f105f2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c62a180e38c86038a12fcea7214908b6827910927263d6a107c3f3313906a620787bb2c71059e29f8a088153190ca3a408ba83e0502002c005011602a432c85530a861ce440d89bf22c5022e00284110cae022c0d488930352001420886570fd6022c023820f270205840b3855d0b920ed4bcb807b0f0603ac05889e8841f150c048804707de02a40d4800508221fac32c85530e720b8484b90a127025ee4107880704f2427c0af85a91e99083e4ba90988353001404581a902520c0ca7d804f045906a604580050afa02a42a186590aa606a4074808b008e0fbc00280910e3e083c05080e901ce07f420887eb0366547cb68845d08b60b2401597a30509083e074808b01ce07f4002820f06060124116c599044f089c13f960e841f03a404580e703fa02a4002804703661ce41f7897f0fba26fc13898351fad06a69c08004815300140d4808b0cb21fac32b84112d8e4ef40ab80a90abe184c1d1881b015e2a14107965d2f6906a604580050cae1044116857d035108b6a7d806b2cb9089e13f86a2841b184cbd841a98a8606a20f9c42515f906a60f980050352011c1f793bd08221facbf8965883e700140d4843d008e0fbc00284110cae1fac0458659277a18dc0ae81572fe202a497983cb0c2609cc0fe815508c216643e697352f6a144c02197f483530014048808b008e19640f9960f07de10443f589ed05c2139c106822d247e06a4bdc972505ee4d3c1c883692f6a089c26b829a845b057cbad420d8796185c9da97b483e70014b07808b04fe06fe19c8302835315142aa9089213e16b47a640a98c6e186426c86d8800b00140f081bf0116001404884ef008e172c32a816127421e7c0d480a90c2a0fdc4d58969235614ec5808b2315da06d40f3976706020a02054c1bf01160014048865502c24e843cf855d0b9211bc0d486452a360384a8a850907e220044b688370a6a1d440548b1283c3573c04841bf8116001404886370caa05842ae85c9274226dc3f784d727c106a60458005012213bcae78313018105be1b8931a82031994285853903510016080808b27761964410800502de022c4df8739277619640df85490c7906fe4ff8b3c82df022c4df93bb0cb2208439c856f0c79040600285430cb2154c39c80dd137e3aec0968fd7020206fc907934d160104b64358b568203001431087390a8619642a9864115ea2bb44df881109a6454c6db8957115a46ac2d19206800b022c2928004818310945844005800a547407081012382183c1c4815f02de022c32c812d036204749a780b92f6a0f6438e80a10a86075c0608af707fa28c2060c6412bb6030458841d790a22c6a002c16f000a150c59c874524162bea0e1c1e7165904060b78005020207843118b390d922cb2080c00502de079c596815f0626022c32c8391025a0474080416f838605bc00281d703c3057c0458659072204b408e96f683af2f745dd928b17b105be0b781c38746022c0028659025a2b9c0dc815f023a2b8a0b7c00501160c4c32c8ae915ce150c8e0951d0722524c307812d0e3a0c92002c33b0116011c32c81f3074604b4002816f29fe070c22a80a10e16097c24384ca838705bc0f98403000a4dec05c865901160e8c09681c30c460cec31b80470aaa150c0f081d7281606b49a7986483af0e8c09694ff0aaa0544000879707b2100c2cf815702aa09f43bf81d7016e08340e3922b060a1f2c86d90d70b4a432a0ebc63705fe14540eb8586841b0f6405b80ad038e0f2c182842721b905be00280b903e6100c9bd865901160e8c096833b008e05bca0581dd03625ee49a7860d0c2201bc36c97b5317a02c446698012a960bdc2a183cb3172109c1b0416f800a02e40f9840326f6196404583a3025a070c31b859f008e05140ae8155041a480c91583bd045a1154af2859303421834a8f965d0a725ed4c0082b3255a05ba159c2e50fca1bf415987a52636403418390ba85671054584422d87b2188c31b80470cb215542a197ff02a2078411681d70156260c2a78f251fb606f475e420d8cb2022c0f983a3025a0554201800526f602e40e186370566115410688a90b250ace1ec84030c460cec31b80470cb200042aa85432ffe62e421381e1045a075c1d9422d83be1834a0b98bd0206117c0e380b705fd078619d886510de46ac4b191db0599001632c808b03e60e8c096840303860cec2cf8047023a055c0aa824903c2077c05b860d045a1e4ca7f82dd24561f5c00280a10116047419d859f0566188c32080471642176417d422d8116070c311833b282e040c16e9203079a071c432886f2356258c46582cc83e7070c32c882103e60b8419b41f3811610340f981d901d2039c0fe839483e7011c04581f307de196419d822d074a04b21b0c59f0cb24dec0ee81d90c1a4d3cc5e97b508aa14142a186e91e9a425c2d39088866f1d747d090b903ce0c4c3a88b0e83e7196441095df074a0ea45399834838707cc21081c285ff5ed422b920c83e7022c19b833b0b3e011c32c8361074604b408e81f306ce53fc159411d8a4204740d642b3881a19640ab95950492077c30697390aaa150c0a882dd1e120c1483741f38cb2022c1b083a3025a103419b833b0c6e167c02381b1036605740ab81550492078426c81df0c1a0acc3c994ff03e60bfc28985550e16001217fc2dd0979) (q (ReplayFast.packedGroup 6 0x7fe1ed81ff036e030400b82810e4e0ffa173c017132907fe16681fd80520092060c0c103fe07f4012865905b6465c4bc41fd81822b4c00b806115bd030601288cf000900960fe8645004a02e4060862305af108c2b340c185ae030457142d7802e0094140919701820b9a012c0c1004a08a45c482d701aa2d94311801717161d142a1885d10d10b5e05c80c1004a08a45c183cf002e2802114c80f000900960608acd05ae08a40fe80170eba030405c8ae30e8a00941d189b31f590b5e06080170cb21d7416b87450a863f642a99197084d0b5e11486410182005c32c8b8b0a864eec2228c3d0ece154c61d85590ba61f12114c1fd00c2030458741fd8182005c58d40c18aee03020e9c005101e2ba40fe8b3e81ab573c19240c1818202e406a801703a6297c57a40c1802e035414091970181074e00b8425101e2c22080c4030c760f9c91792d91232074a06ac01715be00144fa82d70172035411483f5000a203c320862105f2005c4cb8af506d20402114c0d5002e02e41148be685af02e406a801702e60b4c16683f516ae0ecc57a42d393ea0012166c01716890ace00b899683fb10f4baf40d581aa116c0b9c01715bd035605c801701aa11145d982d728de2ed44b1832510762e9c398919716f9035605c80170872024432082d706ae320205ec01716ae0d5c595401781aa1fac00b80bd008e195c20880b9277a4e04486966523b209240168173073a07061059662817b035405e813503fa00144f381c083fb4e0407093bd028a035405c84110cae465c01683ed119e042c048864306420b345c882f1172504d657281e7163d005e09a81fd008e005c1ce820b084107f606a840501aa070409a880f0c8207f42a182b3277a4e0407383d524861a4c38e8b1d05b25e2414c42b381aa2b3c0e08621026a150c1ea880f0c8203544468b1d07e64b1a0fec80f0c8203540e083d509a9070606a80bd163d04d605c80d581aa02f409a8175038254ac0f9c3770c42267a0e0c0d5017a04d40ba952b05a6297c0b3c80f03e504d606a80bd056654ac1598a89017a0244b2d865708225b1c9c093bd01aa19641ed813503ce2b9c1f983710976150c0718aef02ce188432c961f2cba2b8c05985ed289a20bc5764135817a2a24048865708225b1c9c082d3020a2cfc2a1813501ce0c0c11381fd0672166459e84470e4a070209ac0bd05a62a240488105167e0f6c320938101c2195c20886592c3e597458780b30e92205c59e97b50e3a04d2169c0d5017a2ba20b3c0e70606089c0fe83390b32154c22e816730690ace1598621076a0b4a159c2b301aa2b22169c2b3017a2b4a159c2b305a6188c002880f0c82150c1d442d385a6223431080d505da2b9a169c005101e18841e7864101aa27cc57142b3817a08a415941bf844e06fa114c3db0c420b4c002880f0c82196419f86370a8608a219fc005101e190422542d3800a10fc40742b3817a001440782d701aa0f6c31086410cb2150c5f18357248619945f0871d12260a548d687f50f120ce425a4295856602acbb14229a326490c489871d10ce1ea40e286130a6d035622b865708220a5406a81e90c4208a456c832107da2b2c46589631076083c56883890e7e0b4a114d46f12c620ec13880912a42083c56840d581aa0a5432b84570fd607fc085837704520e7c048855d2506136419f439f88ae035414a83bd03fd08a6310857f08b10356236880f0c820a5422b83cf0cb218841de839f01aa150c3328913123a46b441d87f50fee3a843c4871d2f6a105426b845f08aa13e4114960f0ef21d6c5c286f102cd0e7e40783bd0c4219041e782fb0cca247441d8ea1073e04441ab8929172d11b614a880f0c820b5c8cb810b06ae2eb222dd24d000911660028acb12ca2c0a22bc0bd08ae194c016843908224ef49c096c72a4205ac1d584590aba16c222cc00515a62cfc4a08b2c88af02f4048865708220a5422b832107da053e3108ad315fa176c0a744578122271c56942958822195c17c87eb000a233c14a444b86ae2cf2222d197000910fe16b8b3e887b219c501443986fa00b4002433f8ca61fac941833f3182491c081878908f910162a1897b15f102f605e881b2d5d0c7e2128ae083ff109456540bd8172195c0ff8175050a101440d82d5045e57dc2e092cb01220c7c3cf8a5f15ce0fe40a58a07113e46b440883e5017907fe21c80b905f207fa05ec657017910e60028acd000a10de2b88aca884f00143914421acc60c0a20dc017159d1056c6097b4863f2c34566831f15c50ffe8cb8afc863f079431185db063d0f26930827d00f6076218fc14b063d0f1e2ff852c877b1e34ad943b58ed2464a1d9c36910910ea63b48664873f0d5c5c3421f96e2087c5c543898cae102a1c1c97d18620fe462f436987b2244cbc8891c86cf272c636431b8e4a0c6a112c225002d059e2ec8166829b0df40a641878306061a1b0c64713010cde31394508153187c05441a9871e06a2026d5f100990c961f3878a8603194423b42ff83c61c6a17dc9a108590bde1f38444859b188421642c98172307207fc175002d03de07f80f6856703342c0428585f202e2140c1750a51042e0ba810a84ff140c1e342798c961b82011c3cf0045017e01e805e841f0f3c10742738a7219944898867235a23043d4415191aa05420a7c14f1195) (ReplayFast.packedGroup 6 0x11c3108ae30512044cc1a8ae702be0e4411a40478042005c20986591042011a044c01f00420014016809103ce005c32c8af5163649348cb854316ba1d742a985d30e924552023c005002e19648cb85430eba154c0a14021808e007c01081bb2a560224048847301c207940168acb002e0bcc0468ad107f60f842a18727146102260108047003e005c0dd82f303ca023456888e912d246b43d187892ae21c74044864506fe2b643d2859f2a56100c31191db06661324565981515ae0f94136887f1cb6237caf283cb01a624c2046c0210376007c0f28047011254ac1c5887f1596005c17983e109c9022601081bb008e007c00b82f303ca06d405c8acd01120244016952115961ccc5684089803e008402381e5037602e40828ad9159a0a14a958403002e0bcc32286230cb20304386828926f618dc4b48ad5235a11548ed95710f462b2c38e87892f6a57942c980d301f1011e0028047107e007c0238021000a00b404886410376005c32c8313011202340e182f506fe25a459f91ad2ae21e8c38e8789052a0ce40aa8024811b007c01081bb008e0014016809101fe08e459f81050269022600f8021002e06ec18987450a86196441091651679011e169801f0042001401680910172041432083e10c4606ec00b865906262c3c59f870d301a0a244b48b3d306a219c8d684552ae21e8c38e8789082a2714af240218042022404680bd003e03144e085d1008d031605e801f002e0bcc56483db0c42150c0628091005a54842398ae115ce038439388f6818b19142ed87c70cbe2b9c489838b235a21fc40840bd803e2b2400b828505e6270457183db0c8a005c140862103725764016896912de02448d688e70bb620943fa87f7089a197c57787890e3a2bac29c95ee811b0224010952b003d02260448029002e0234140919700420b3457e814f119602444ab9521072502360108017174e1d142a18621011a465c1688b74811b00842a18659002e20845d38b9f0aa61c9490a84328113008404483e7003e005c06a80b90122190404682810bb6465c917863b1232032c96c875d02f602f43e389cd134e0a643a2838b02fd02f600b81d6811b02e41ed80d508060a143108017011a465c917863b020214ac05b85430c1a02f410f85430122190431090e912d225bc8d688e70fea197c3c4859308aa605205ec01717160ba45be408d81aa024405c83db050a0bec0718173159a03540488641017a630c05b82e9011a215c5bc40c1811a2b5a05ed80d17590236c0683db159d022658782cd07fa191405c83db0c42005c32c88210112465c1708d7115fa576439382670ff225a2044c6450042042c5cf980d170501866048a25185900861698020804b10340ec81dd01ce03a430686050b2d00865748005232e493401680910c82188400b8b45167e2cf42e98549011a197c58f891123a646ac30595d911d20224587401f823600940308021003e106c202880f0bb60a1a030c2e70043150c0128021003e0d9458f4025803e03045724021803e005c595401f817a007c012802100c25e64322811d101e0244bcc862305ae2b6456580c50d062b5208ec6230b3e176cc0a814d15b102f600f802501822b242ed880f063d01860128021021619141ab8ad68043007c0128021038a030400b899715be176c2f28091018a2d3a012c01f023a02f40b382290bb20014012883f00c203040e981231675059e0028025107e047405e862304521904364844a824718dc31182290c82048a05ec0bd023a188c00f82290bb219040608017132e2d3c0a6c63702471154139838c817b08a432080bc823b001401281c5107e188406086c915d103fe1c8811c8043042c0b9401f803e03fc0fe81670c8a008431186631222244c8d588670ace053404889ef024505364748ad08043059c322801f01fe07f40608025029a18841ed81b70cc61c744898867235a1fd43c481ff101e0244091855d0c6e46c4c5e882b118a014c09c802101ae097c1fd95b10f3e5e5a12fcbbb05ba097a0ffc0ff03fe059a0a6c64503fa0304012801707b618843318911122624748d591ad10761fd43c482b3074e02440a6855d0fe21184c5e42b381820acc65a4167803e03fc0fe81c50c46059c048840106f907f611481fd2b6a244cbb383a51f510b9e00283e5107a00920fec1fd045207fe32080c10c42198c48891ab11d22b9a0fec2290c8200140608025002e2f743108663122224748d5883b022220fc1d340ff85ce03fc0fe862303fe19143318913050e46b44338567122d07fe00f80ff03fa059c0ff4287804a0a1c40741ff8d5e02420fec2e7038a07f431086450cc6244c8d680c1102107f61c5887f0049071606081fc81ff03fc173411d82be229c08e4167802e297c56f401f804a188417881670c8a198c4888913123a46ac433883b05da0f640ff8567038a5d7c47480b7173200140db97670e3a007c46f8c5c85e3030431081670c8a198c489886705da625c49280ff0c42059c322866312260bb4bb38391002e196441090e485db03040b3883315dd0a1e16d83e5050e56d2159c3770de507fe11480c10c46198c4898867124a625a0fec01715e9059e06082b28247042c0608229101e048a07fc0251d8a0012060c167018203fc00b8281232e10120f9c0e72e7d059e06081f303fa03040ff85db02cd))) (q (ReplayFast.packedGroup 6 0x4d20b3d197052d05961ea944c82c713142a84159898601249fc4005800a5e2a0aac0050859053e0028c14829b001459b4143800a2c6209ac00516a904ae0028b5a8253001463d4125800a2c1a091c00515e504760028adc823700145b14117800a31fa082c005169903660028c3481270014607403581ce0a62019c09305b20dec111838f0e1600cc01a409385b2036408d85512f52048c082811d0a4e11a408b83b90446101cbc087d1000a024c33b8b5482470364bd482d9022e0ee409182130352496a091c0d92f520b6408b83b92f7e0dec13697a905b2036408d8551023a0a94241840702465b740514123a5f6252c0498b46823b5ea406c82d9040e0a9411191df0d7a0e3c019411b81b25ea416c837b0236041415282070069046e06c97a905b2045c1f683e506f6046c10383b92f7e0a5c073836c82370b6469240d992520dec16c822301b20a7c12c811981565e1a06cc2d92f520dec111826d01560364bd0930f2f0e0a9c10391df0d7a097208bc26d2eda47ea086c647100a25ac4b68835106e0f1c2d7410b8ca24d24a97832c820b1af48ef41018fda1fbc0d740f9903203e4207930681f323fca7540e9800a2d0c59b83711651038e1db927281ab0284525844f057e254a067c6470ab2175444540cb8c6a5772062c0052f165e32060c3f709e102fe4b0883912be223c1e880bf0516071c182828c8153001400b809101822d540548b5b0c4e00945838b290e4e5f4c4b1883b041e2cdc4ed80a10a2103060028025160e005c04880050c5653bc2f6853d05a22d8c2748b18817b005c048864d0c7619cca8d81612a2a1424bdc83b701820a0a054c12926de157420f94fb2e7602f41dc80cb01520694a7086d90f9e01d42e6405b802e0244a8d805b2a2903061d5807b29625f9205ed77103564ad4065815a815318e4094855d29f611fc4c8850d035a05941d5409d8a0e527a01bc9e1006e027435c84a3221102762579860804b009400b81e0812f0fb419e890305410096467802480d721f41f681cf039624844c94025802e024403587c110fa465c012863526e607d400c801b0c9a19cc04b855080d7005c4938090808f00145948b37066e2d6a012c00516522c640128b42804300140238b28802f00841ce8127002e233c08b4021802e01ac1d280210d42008400b80a9013a02e632885228153005c01081b3024a0464124898c8043007c00b823d004202940028b3706e20f6c00b80a900d62d52054c3f30c561c94a2640a5800a2d0a010c159002f0084185802129d2005c0528c19127a307c455934518a22fba052c02106160084a748017014a19248c188ab268a14e405480b90a4a29dc32495d92b5a25ac393883517fe2fdc6ef8bfa81730ff4120925481530ff45fc872724a90296010893d29d2005c5954021800a005c01082c9073a4fb48e98c390c0a186c8e08871019e597c6138c2f17ea31043d2962507aa1cb43249809100100860028017004221c4594402180420e749f694cf019e02dc030408dad861fd2030c00516862d544c58b068043001400b8b28803f00145944017802e460c185801f004224f40168129021a30b2010c01f002e0c2c8c1878f004224f49a2946f0a72255c4ae91ab113600b40818061062230a4a5b8bf080c330844748c30803f005c8c1859f003e0084030808d268a14e4016812916ba044ca5b8c04811b01842cf8017003e460ca3797e912ae46acb478b3880c300842cf8017003e0c2c9a28539011a00b40948c730c920182046c0170042167c00f830b230619442ac946f12ae46ac016812b020602942ea808d09d6058c634408d8eba0b8439c83670e5a110c5a24089a4f6077402dc3b72c5100b631a8651206a22bc0e740219156005e0028b19000a00840168b632d1e005c4b48b55235a1494023d46f16b500b60e6965b004b00141fa83db16aa2cdc315831a804300840028b4316c65a3c9dd8969157e2d6a010c0051c4e2d0a00fd3bd02ae10449c087eb0c6a1944b2e961f29f615a200bc0050c925a3c089896d166e20dc2ab951c800b001400f802103d2104ca958025012210e4a908655044a2b445678371002e2b343f881f3121a034495a848502060cdc56c4017803e00840f48005082600940488439044a2b3ca908ad106e200b4565801710462b7a012c021003e07a400280251596005c4c38ade804b001400f802103d2011c5678025081a005c56f84132a560fb48cb826d05f6038c56c95c504620c840ec805b0c22051414c83cb15a20b8c0b74047800a007c01081e9002e2b7c32284132a5657c4112854330922b6456b83b10ba602a2012c021003e00140f48acd086e001400f802103d2188456680b9050a005c56f8645082654ac1f6919715ae0bec3a890e909da248c26980e312d625b40708ad9114220dc31c95c5262e14b40e783510b4e1694a888948800b007c01081e7002e00140168091008e02243108af5081a0094572821b15ce23a44b491ad2d221e241ce9663011a174c1088aee811b022400f802103ce005c57a8005005a02440128ae504362b9c3d2862106650096044801f0042079c00b8af50c42011c002802d0122023457780ff15ce23a4172837112d24c6c8d681452d221e24012408d800a00b413880908113001446780478172007c0108005005a02440f384130112) (q (ReplayFast.packedGroup 6 0x1ebc3a6801f0e3a5a940d185e6818b02948fe811a808f030420180472d62007a023c0c107ca100c01a80470cae0b5440d97450839011e0918035029a0474083837305ca0be4201811b07f618bc3e3804720d602443c4865508e615740ee80e1105615cc31b8134806b048c06480a507a60304317803501be046c06280a50c96086c1c882d902865764c068969026a4704a8e91ad0c1a5ee4be980210e3a0a548dc86d8818b032405280df0236030401a821b10425d44062896901fe04268d6802081bf596c01ac0c9014a0304091811d052e037c08d938109fe00d400f814307ea1eba06fc7b5003e26d43c4879b2cc2042409540c98182048c1f291872e02046c1f0862f0c960e2c20480fb05b66034aec813512d2219c8d687f52ae21e2438e89b5003e0084064811d02be4dec0a740c9820e071c9bd85368183030409281230192050c06f97010236192c8e495d881bf099c39381230c5e10241ee81b5014a037cbe983f501c2255cc51944d1016224414b836f02be0ada06fc0a5024618bc9c0811b07ee628ca8e82968193030409280df01924e043a2811a81bf049406080c90e4e048c31780df014a4e04be9811b12ae192c76540df855a5c0407d811b0c96476c4ab91ab0ffa1e7cc0140c9824600d408d91db12ae46acba89207123e0292060c123024a0f740da814d0182007c17280c903ce531408d938101be038439f938701f619e20f3c81b298a046a064c0c1029a049409180a501d20fcc1ad40c1829a049409181e50192079c14b8123024a079c05280c102364e0407081e512b2050c10596830605079e1ee840306c646840f4811a83cb0fc41f983f907f6029407d811b103610ba064c14d024604941ee80c9023a079c08d81e50806467c0f4c62f044a03ea0f2c1e50235079eb7d87f3014903260a68123024a0f740da81e702361fac20881e9026a18bcc518727014a206c1f1842f01be03ec1568267019202dc4f6961109ae1c64bda83cb02560b8c43695c283d30494546812283cf0494091872723b62a345508957026a040c08491ab025623a41a641e5a51602920e7c0a502fe1d320bdc635206a073cb5f806f269501de9de8077270102062848090806b5c04a9080910cae038405281230c8e18bcb2d8297023a102cafb873f059607940bd801f026a0ddc01a857f024900d613680810246007cb2d8167023a5e649de8107025600d4550822701a6118438e8414833b06740f481e703e6398a120c01714d20242118c2310d6508f636f9432846b2c3c0f18ae284633ddc02998ac845f5afc9434195832a3e92114d3850ce5089639388b10fed087eaf8829684234a0c51b42078c5e078cc5141ff87ea099c1eb869683c318ac0f041fd86ea105a0fac375313d07ce0f484951cf507a60ce81e70956124c73241e7895e12b419441e5947620820cec9e3305612c424d912683273f947d6819d1c3d061e2d285a71ee9060e1db967c82fb060c0c3817d02f2064c7a0417d9c3205f470341e18e4a228a0ecc39d0281075e304929683a7264c9b941d187ee217a0e6c0b9131a026c13041cb8f3662b2086c7a502190716827910d056a3b6a0e1ce7f1c660ad46fa41b98c0e4c420dbc72707be0fcc1ba944c83570fdc48340cf819e545c1b0417b82f627c20d2c3772fd9067e470951a809b53a4327841108d65b1c0264191903e282a0bdd60d11c505a631788e9011a25a43c4886714b60cd20a7c2af2f6903ee16e814301f60b7c16e8af681f7207c16f82dd0cea1944ae8800508065974bdc97251bee03ecc63873881f71c9c7fa8ec91e7224140de8bc7006318ccae440298d0e5cb2013c727052100261b982e523690016002847301c20bdca90830b026a002416a811a80130b1c0a640058616024400b811d00520014048830b001205340a187a50ea25cc434a896b02562284af88781003d002618584030052024400b80050012585cb0f8657023500269de8005061605340488017023a002408d95f10e8a1a540954009823a053400f87c702350016201803103ba4ef41858009000a03ec8cb863f2816038408d812509c6050a004c0312816100c0ee8605245a02ac013804b07ce092400482bd230d03ee018940b0806077430283e7070e58a2018c091002e100c18583e702d205b442280fb2de24e043028611245a4b640258903053202b416183cb00624ce41a9835d085605ec12a96bf235212243ae80050e7209dc14d86fb096e053c0318ee722fa41a48739281223505ee0b680fb2de2181491681691206211439c816902da211418580fb2de218149168903029e0f9c2018091002e05b407d96f10c22181491692d900960a6405683cb06a605a4422830b0122005c0aa819102f6154c0cf8fd68323154c0cf8e7481f7024400b816902da21140aa830b01f64fcc481938b0716053c39c89eb032238740c68e00832306440cb8efa81f70e2c1c380fa82ff1c9409a417b8332065c87040fb861602440b4816d108a0c241a283e703a2186c07d822f02f61ce40a7801702aa05fc0cfc53d026905fe86c819b22a505ee39c814f1d3634847eb811b024a04d4095864907be156427040fb82da05a4422830b0aa5002620183e702f65bc40ee80fb00120f2c30592d882f7100c1f386050c22499c96c4173916e22e48d68863033e040cb19816fac16) (ReplayFast.packedGroup 6 0x404160415f8c6a40d402291ca829f495cc4d8036829b1b044ef414397fa007209dc49f001104d629a85fb0a6104ae9d0855d05f904a645d9298824f178c00441258f6625da091c9450b4e16947a8411d830e3dac2d6916e823706f456441179e9625142d49092821318cc1528e230a31041e7b291330b524512082c63318c903fe7318197219903a607a881f0e1603a40d083a1000a5d7449d970881d303a407f84cb00d6153481540ff903e4ab43f383a3072e001433a813c81d3207c3f483a307160e5c002813d139218c44ec40d78c9a08a205ac74516b902c60cd8e3e815b1d143a48b1a815306cc1518154814b062c0c78e7e806f00dc2678008813f151c004405580aa120ca4384f92505023e23880088103077c0ee8a3701020d145d04081ac2e29b406b407794da4b72035c4cd033a0022030c77500bd008e09d8008803f1124004401d803a008400f83eb00464e7c5218a3b00fa018414e8657016202b405a4061803e008400e838500461eec1f5939f05d6518cb8a87950102583a011c11b003e008400e955f0256037c05282eb07d6189c01187892d22255c8d590e90286101c04f40238236008c092801f003a0e14175802107d65c4419881fb00d6050c1338061011e02dc9ed813480c3037c00e801f004201841358409105901ae00f801d070a00841f582eb0662015438185ef02da08aa011c01f004200748cb81350472050c32580df13a6029200ec01f004600741b180a4803b007404880a911e646b4011801f004201dc135816e803b007c011802105aa1ee4052801d023a049c13a814301d204d40bf960b12be223c03594cf2ca20492074c01f003a04749f68020803b008400f970b0256189c01182d5014a0f54177814d03ca1fac1ba8411003a1cfc0db812501d2050c2f692e5289a04d445a871d2a1a05dc448826504de1d3c15d40e98046007416a80a507aa007c010811f01d102a60a6801f03ca008c0108017023a037c05280ff07aa0dd4095821f083222d445b923d235a02a4b0597d3026a17d42f885f32a92041400440ff8042005c08e85d70c4e053400f81e5014a0f541ba81b7024a03fc0bf944c81ff05340108017023a02941ba83d50296007c0f2816702e6106206cc5b70bf216d2054c01f00421c9c0bf95ed0249008e010800502360294beb80a507aa053401180a9023a46340b385fd026902a61ea864b003e00840939633026a60344678142804705340928023023a008400f8a6901b1008e052837507f65fb200fc0df014a007c01080a9023a0ddc1e7802302360fdc20b80230236037cbeb80a4804703fc0118109116d008e06f80a5003e0084054811d06ee0f3c01192e50285008e06f80ff0256008401183ed014a007c054811d06ee23f4171979c81ff008c06f80a5003e0084054811d06ee0f3c07f811b2ea21d144b487d5235a059cbcd813481ff008448a802281d31cfc3a181348047049406f80a50046046c1fb801f004202a40d2811c804703a409280df014a007c01080a900461e243c780ff025504162ee84710a821c0207fc6390cae103c3f581dd270201dc19080e7002a0ee40fc84850352287c1068a3680471c9c06f80a5003e0084054811d06ee4b6c97183ad00460a34bce8103016e4fdc09540e9824a050c06f80a5003e0084054811d06ee1c9c0ff40df800a008206cc021006b005c0484009806a002459d40cf8ab2209a049c1712a7210a4355979680130414049881f001200c40aa40098cea064400480911692209459040098126037c5759521165e041440f81910cea234c067861b0c6605545a38b4916420f84392800881270414994809329ba5722049c81f01be2bacae780d9165e024c09491db12ae46ac474881b022d024e4fa809281b3144440f89f50126037c57581291036045c8ed895723565a3c06c80fb27960ee4bdf40df800a2cec01ac105006a1d645a740d587021d2a01ac3d52336041406a8bfd2a422cbc01a85090d3a0c742ae81b90a72154405e8aeb169e2c445a4862f24165d44bf48aff12d22c8443391ad073a031201ac10501aa2ff45a7810501aa104c0c493450a722ff4a908035165e037c1ba97ea81bf05548cb94b716ed035606f84130312041406a8b4f07ee024456a83d513aa2cbc19787ad07da2c840d28afe81bf041406a8b4f0122460c00b8b2f15d60f54474896910ce46b431791db15fe044c45f8b2106de031206ac7590209033e08188f9069103260a583750f7d030630398b081031c64191404788d2383c233403587e60fdc63140218182011c4fa8047006a05340608123014a008408d8081003e5d444b8883b041d020605283d302360fa41ce80c9028608144c280b702d20202064c39d014a046c874896910ce46b41029689025618a4062c3d32d2255c43c4871d140a4df40818f37109500860a680a507e60f4c0108143060618bc062836f038203a2062c26d289a105c38e817f116e068c0df810880434e0407093bd028a1044a8a8091014a0534010836f01d2081406a96890e920414067812a80430ab49c0807707e60f4c317944d082e1c740bf88b7235a031401083e911c903162088657052a587a023c035029a0304091811d008e029414b83d307e60dd406287eb0cae10449c080770192318409581cf26f618dc10840c98fd6029413680e7039e)))) (q (q (ReplayFast.packedGroup 6 0x72161c54d00390b0640c801c857719dc00e42a98ce6007213cc6710039081e337801c83c319b400e41d18cd600720e4c6350039063e319801c831704ec860412b825641fc0ff8e3e825705fc0fd8e3a82270f4c3ea410b803a193452687d10255039601586c7040260ba068c68727f1032e4f2818f031639f204fc09f0009008e26580228193010493b40bba49e0072057c07500e252c2046c08f2119021e0bf908c80cf443c89c819d22d901360f381a502763942025c3e1299a257c49b88dd12ae48f48d587250c5a06d4269853d0e8a192c0f0920704f243a44f8943b115a1dac29680bb033a16ac03380e511a2021a002c01d0ca2012c59e800502aa0134591808d1662548404888d7104a2d42046c04d164600140aa804b167a007432888d712822d42026c01d0096064459e4005803a012c59e800503222c8a002c01d23062cc40258b3d05862d5cae78091000a2bb431783e10ca2235c0468b5080970324048804b164601345ab801d0ca2032c0aa80af0f6a20945988aed16a21edc5808c5126cd032e0268b57019202440258b23003a460c0898b308193012c591952116620dc40578155009a1424068404b803a012c0aa94e915da18bc0268b5723062cc41ce80c9012223a44b48867235a55c406289be8193012c0aa839d003a53a4576862f009a2d5c1fb951b0a12038458989592ea22c044b48867235a0312025c04d16ae00740648aed0f5a57c41f580cb16622d44141804b06ea5c5c04887f101a103260f1804d16ae0fdc0648375166203541038b00809b007402682ba819318bc3da83f707a6269400e874d10ea13cc3de86b102062d443c498ad0122192428e81d10e1e1b7438840af809a2d5c00e87b512822bb43e38b510c6a02442ae80af076e072414140af8c6a0c049a4810b2fa240d2026c01d009a055440c80ae809b00741f9804d03c60dd417f84f3116e2d4437280c90121013600e8aed277a01349c0859d16460b0458040c987c200740808b31019230dc5a841018dda0072057c2c3167a00740578b010822545401a8aed23062cc49de8145260e56443cf8b51206e0b1c591855108220e7498387b10ca21eac3778101078a0fa49a49591277a055ca8a803506561c2c987832727521fa418c82a8858f0dc4172890f113227da161c0af06b22c02057c01d0822545401a8aed036a0f848c18b31269203841618b3d09ee207439f8b2305ca02bc9c38b12858709ec00e84112692104c39387390cf62064bb790b685830b0400e82b715da081c1ad815506e2460c59842c1803a0fcc15dc6ed16610ade49e801c856700740f1918315bd0406b3481008527023c89942418b16522a091c12302d71f4c08b4123a0da05ac7a441178246045a0b5c5a720e103465ab86c31625022631a86510111020631a865101a20eac27e829301ea05ac2208080833313e40299351263102c60cc8197016100961208024833338e40cc9070850b026c05c400d90a6003207dc2b301f60a140e090f68567442c8b4819d226902ce7d48e11040a3e8a055c0b30156146a157c04108a508f6371823c8347068c8808e53038e43c20d1c2af040a068c89242af9cc2062473842a7a7c24582152c66d0d7d0a7e4ef935105031a1c140801924bd0a7614e8e7c832b3bd40ca8fc6853b06fc89a429b83f2524a14cd1350af63c8a14bd2f90d9d0a5614a82970382073473e42979cce05fc89a42959d0e45a40e3913e85230a3473e8e5903f63a1a146c28d221605fc88a428d83fe08148b4428b8516399c73e81891cb10a2e145910b038e43da145c205034644d2144c1f303ce442a143c7d10b8d0a1607d911485031a2422f84dc84ef38640e08e1481b3023c0f280d8805f00bc7ff40fb83f6062489f4021803a1624048802101bf207c00e40218042055453d80de8043055404780fb000a00c401040fb903e09f40fc85550416206c3a2912b0eba0ab407d908884eb13e49a8420b95be0074c648154825b082c096819d03f6422a139c2731db63b7c0ce8ee284e709cc76c81fb1dc109ce0c481c11db909c6047809084df09ac75f8eb703123aca135c26b1d62067475a426b838207ec757404f809e141c987426784ce07040c4911684cf45bc0ce911084cb023c09a4261811e3e9212fc0ab0fe203aa12cc64d250503060608900847b01a41a593d48473003c9fc408d8f1e0232086c1cf011e043209cc55b0269025e02280f500e2068404b8138845717d42f89776844f089c7e48fe103123ee2114c08f1f8d089e11381c103f63eca113cfc7033a3eda10fc60713262164480421b8c9a1724a5886070ce5084631897a6841b40e48128189203901b632681b900da074a105d081211a0624851412da0fe070483d40278e72009c0968ea8810f122423c4009810e0022102c4a7001107fe254800883f7129400441f98a8200220f9c4a3001107a62508008810b021400441e7895a00220f2c5dd0011073e2ea8008839b127400441c7893600220e0c499001106fe24b80088353125400441a5892600220d1c491001106762478008831312340044187891600220bfc4b1001105de257800882e712ac004411d8dfe0022083c11d020d03260f180c882df0e640e6410b8266042a09bc62b026d0196032823c82db62341c141598d8205620b4c62f0f51040608085e882cf) (q (ReplayFast.packedGroup 6 0x49a4007931904b213e416a409d80124454375946b1ebe626c2cf93a320a2011c0c7805f013a4f84031823d0eea44743eb9120813b0b2c09284d70e1206ba023c00900be0034023855105124412023c6b5059609740238011001e497c10b868708ca161c118405f9ba2365436080f2801b002472c8e870d821bac006958f08d100363608cab313649a400793f904b213e40854009801239646558e7d02e639d40068e8d28e2380404e818f09f202149d180631c6a017c2cf82cb0c3216f40a98e0a813b1b2c21d84690022003c35a82170351003673e81731cea32ac00680631be6021437a916104ba497c0078046810b063c27c82a6801b39f40b98e7519561dd4006818f09f24e8c71a805f0b3e0b2c30c85bd028e382a02fc09104fa16a4705400d9956120c71586a50ad6017c70086b505960972004c21302fe0274042800902ee454c00682cb1b8e4e8c831817901a2097614f888882f30b2c2cf817f02ee454c6e3818f09f218649f085bd00c63db411e81790eea3caca389174801b34d483186db04fa1ad4374894f1eda141c77291731d820ad4053800c81a3032c795409d82ee05fc8a9809d1a6a418c13e91610d6a1ba47b680630a0e3b9403482971d8102760bf817722a6371c165809d0592157430c84f9050211a4008800f042d027635293a320c6027476082cb0b3e371c0c784f90c324f842de80631eda0d2c0348885110e4de49c693e70d9e3cac772805301a223ea11cd26126fe1a1c11c4221a4c24dfc00d982084271bf4146420584ce44ea0a7c14f1cda0704745414f838e05fc8a241478eea08f2006c00d028e0882006c1f10019021e043814e837306e485b41ed810e5ab20e9c19b031a3cb20dcd0af0ec642e20afc25d04c60e3c0f6408782be071c043415f9c7a070472040138f0e5afc009815e829f428c71f81cd21150506741916f039a44ea09dc2e1025904ae0a0833e815304ac84090a3040a3902026c551009a084ca09804d037226a404087d1263a04ea026c213029e02a42c78551006e01343e8937f28d6074a0a7c7dd0aa201ac01b814f2c31090e13b817f039a3f1a0c5cfed1fca05fc70f40a5814a3ccc796817f1c0504ee048813b03720a1a09dc09f011e44940e7813b0102013416391c1048641543ee87d1031644bc1a18b32850f02041648e4e8277027c09d4211830e1ad4000855d05960b2430c828108d2277c0078210830f2054232805d08ce1a1cac7806a8277055409d80910596061c143808083470b2c0d141878596061c035805d03470b2423d41878216205209dc1e5011e4492040c13b010101360d1804d0273068c09c8e55030e398a0a7c2d50d6a053a1a2c0df02b20b3212fd4710365087e0c7846483ef00840f9c1e50121056601885508273068c0df81f321e502f602a846f0596063c18c806d0aba11fc2148311000204e2045c3571e5101b60b0806d0aa202f4045414182b2437c0c490c68117058402a846f013652c40d6808b0b9a1f443e5814102b7091c096415988de06741a8409b86c60aea045c3a500920174a4391bf031e0bc427c8001013604e40d6818f0596056405e808a82b30b2c0fb41398596056c2df833c813701248df81590fc9025616a82ed0aba154427c832080ab025409c80a101360b2c0b095150d3a546c03683b70aba097c02a91bf050605041d2968a8273546c04d87f1012a03ac0508161043e0d142a880ab0e3a050c0708539015a04e43b7433f867e433a1b2d06122d60ad477140d78f9a1f5c06b436385de0d860c78550868b02840dc869c850f0aec0dc8286867f43040fd90cc827704ec0b9833e82770d140d2813b21e90d161a2910286bb07ec8a343599e3e3c6c0ce8f2886af0d5c0c481fb1e410d5e78e81c11e310d4e5a28ae9165a531457e4351a18a0704860434d833a06248b84349838244621a2c189224d0cfe04081c103f643c2108c2c9042200444ad433d831e47d20d3c53d000905060d081a7059601143f881db03ee5ee40a041e9a282071c74441a98596161a0c5c1a903d206940c541e9a186062486541a9a19a435c0c390c48103020488090f303524422040c081224a06748a84081830e07a4899401d81020072152c2a500390226044801c850b0a1400e421f843e007210dc21b00390306060801c8423084400e4337a706007212cc259003900c6018801c81d303a400e415f82be0072082c10500390426084801c8397072c00e406d80da007219ad23b00390cce280801c81af035c00e4047808e0072118c231003905ee0bd801c866340dc00e41d383a60072197cb8d00390cb661b801c8323064400e43298f5a0072193c67b003906e60dc801c83af075c00e416f82de007207cc0f9003902f605e801c805b00b400e40b981720072192c99b00390c8e4dc801c8643231c00e431f8ada007218ec32f00390c6e372801c863313ac00e43138f420072188c6c500390c2e2c6801c86131d8400e4303931a0072180ca7700390bf62ba801c85f73ddc00e42f78b12007217ace2300390bceae8801c85e34dcc00e428385060072177c8d300390bb6a63801c85d722cc00e42e9a96a0072173d21b00390b8e8c1801c85bb49ec00e42dba06a007216bd34500390b569ba801c85a7251c00e42d1a6220072166d32900390b2e326801c859318c400e42c78ca2) (ReplayFast.packedGroup 6 0xa9426884fd0df20384018820b035624ac48340318e4e250a00ac18f05961574bcb8209067a0054415402b9e163c1c0fd8f0c80431f740ac82ba801b1f7400687dd0135003612b809131360b1c01081e5001a0cbc1038139031e061a010c03102a9006e283828305b60fac00cc27504fd002e16e880900f602ac07540079b8a329c0e68da280070204096802301220944095800300da5014423805900e601bc1238273000e07940e7815509be063c0058107041a00640c486bb008201a482c82af0682230c078875f2286508c03282190ef61b4c8a082ad04821d6c1849530803343d42d38f5c8017008c036815509be5014037827300e6006c4238251025607ec0e0811d1eb2405c826942306822204442884d25120de417c83072eba242487d81bb0b16002c13780a70072030a005c4fd06420212003c02300da5014039884704a204ac003801900164e4c116819d20ad00667b1819d1eb5002e440926d004609440958847000e01b4a028019008a002c1358d0701f6023c354802300da501402290f320460104ac29461040644f413d806705f25f3495989090b160c82005c88124da48e4443802300da5014037827300e60164053808f21e6415c81186ad007607c410187c305f20524484843502a9001e011806d280a01bc139807300b2083489991091ed641840f786bb008224e44408887247249b4ac2820304f60be4484856b08a6137c0aa97cd029209bc05387c2800702440018293010204b4001808b0122073c04790f5000e083435d942710f649bc93a82ae800f091c0114003822e008c096800706ae07ec0e08003048e405a001c1c10102008404881cf004604b496b8305007a299443c833b10b6045407680ef00d201c403b8227000609ac021828500560b840668550800f045c0108023025a0204085827121e6046481192d7060a21cc43b88790ebe213c42d9289024a3d8c038812f20ae1b6c1138007227a09acb5f80352aee03ec04081e103a20de43b1833b068644dc10286ef0f96201c54187c90da21a640b34007807e06f4001810f003e001c005821d0562031a097c12d0476008a092c75f00464e4c11d90568233056c0114117804604b412881170255042e78d819d1e3d0086011812d013a0084128812b0216045e113819b031a0d62085c023108e0bda079c18f05e1038eba79404817b1d740c940a185860b42036c1a100ab0b1c404809d00da0b8402a80bd01220c6416e806f03ba0f0c9de82e301e6495cb9297b901d6045c19e87d10fa65aa423a94cb011a0852036c055017a0b1c18c818f05ba01bc0ee83c1076e202492b80eb019a01b407182a1049e09e4aa5812c80db0b1c40482510476095402a80bd0632063c16e80e103ba4ef4036871d04f24b3c92b853909f602843f286fb0efa2622050c09d05c605b43cf809d015a1dbc4998935235648f48d687ff16362d141ea822b0fed015616e82c703ba0edc02a81c9004a58a2036c09d0215015616e8119014203cc04e82c7101207740268055012201b4085c2e1048e060a036c0f3009a0e940d682dd00de0b1c40481dd05c6038c085848711da045a02ac05500d9042e2cf810b0fa207ac08b410b874a027412d84832a4e04ec1b587e481e700c405082e6813b0b3404e80a1024a154204ec3a301be03cc08595cf013903ce1d180f282170e8c085812581be00c202ac05508de0b2c164855d05da0aac21481a126b1042e166855102c603ce0d980e903610236c1d812f0592360c079810b05820e74a1a96890396470c0d68279048e55e4048827d02de1d74b56808d0eba0704848908e8237090c70d8fe1038e3f22085c2c9286a0aa2079c39d2386093cb4440db858e0c62041c083004609f47ad81ff1ed5035e0bd8045108e12fc16e40d1af9e158c0d740cba8d650fc16e4037806e084403540a9829e050204ec7e70fd2458412f802280c7018c042d13d06ba43fa031c34d00c501a67b281fb1eb1018e1a4911280c30c5406d82da80a303d4028802a80bf076c0ee840d2e49014e01183033085011e17080a88013011c0298009037e071c8a9400980a60024023912903ce0a72029c009008e399c73a81a50539011e0048295008e002414540478012017c02387d1229a071c8bc4047a8e6002402991351d82011c795806100c61f7416d80cb1fc606cc08d40638d820bac10f82a880c300240309134808f371c0238061859609c2029c05f0012071c6d3806100a651c4126804703a21f8a029c05f038e0024030806300a608dc82d848309f201a43ee87db061501a67918da721a224fc034914880c3017c0e3800900c6014c813809d00c20214c3c409d838e369c02381d1229901862b58f23013a01848a4409d9b4e01a6163858680a7071ca439319204e014c0349149010b1f5c8a640699e460a64030405f80120a5402f87dd1d21017e725805f00120a541458cab00d206cc02381d11d2101a673e8009052a0a2c6558e67011e0244165809501ae011c56c8e8d0af6380202fd8bf1cf9011e0cc814c8013011c00484470521011e37588fb28d60b72006c36105510026023800900be003404e80d12746419c0c7916903ce456c27c808500c601a413e80910b523dca034c6e30b3e0b2c30c85bd1ee60d2c034888526f2242c9f383471e6251c48bf40d1813a011c004805f3136))) (q (ReplayFast.packedGroup 6 0x29b2027c64915922bbc0f2808f2ea21564c204045990a0112024caef016a044a014c2c7005200840248091009e0c64003808f00a22b4c0f282c708125b1c1e480ff219a50140c68f1e80a30b8c014404f81b60124014802105c61024569809103ca0f241144049aa4200a60108029168a00e60c782e88053063c05080290042001c3a2864b165a0fec401896b12da20d441b8041002900a60148021165a192c3a28ad30092001c1fd880312d2219c027805115d25b4c01c831b0206158479f96b5054501460008ad32be20b5c01580d7163e0dcc059404f95a6192c1fd8745100625a48d688670ff62cfc4cc97172b860244574811f01ae02f2024c3fb100625a4433830115d200dcae18b3e808b2b9c56895c3166500a60108028808707e44834029965a036c01494bf12d625b441a883700820e9400a40418e8a192c0a2816100820242014c2c7165a036c5698045008602443fd818f297e25a48d6800705e22664014825323da0d4a014cb3f0c4e1d1406d8ad3024e1fec587875d0052438c57e819703a6465c0718e7e808b0b1c5968ad30086024406d800107f60b541769283012a068c2ae8539066e134426c84d705f61d1481e8951136e1f643eb80e104120144029404381b61e94474814b12d620d406c40418f4a07e404783c70b7100fe17181010f222b3456f8747058e4f5c4b683190812548441b81f903be02440708264807b0a6c105402f873600ba01dc3fb021900b6394802c80730b240b4403785860e32018c1c926c100be31780c4805b18b405f402987be0892010c3a1058e037c17582c7004200a406f87e9068a0ccc18f809d032210c4a8082df124a26fc79c4029868a03a417b40218e160d1200cc223234d005602a81b080271c9c409400f83ca023c07f4009858e1c2c004880903b6017c04497b9005a02ec481813f013201ec03c839b062d002638581c914da585c9b08061143e565407a933912065c3c1cd807d062d001e00382bb00420024003806b074a003c04880810092028c038825102d5003e0108009000e01ac1d280810092028c03880af0181001e0108009000e003c1d2825100260dbc09680492a96028c0dc8071015e048c0484013802600643ae40138ff6050c0f9820a801f003c1d280070012008400a809103ca082c3fd87450eba004a00ac00f000e002401081430eba02b4009c1e9038205fc734400f8aa2003c06f809d000e063c17781f6801f0c0c2a880210012021c1c783a5001200840118505052a001c1b782bf058a0af416c945d0026118c00780910596039c12482011051004e16380d10122003e0f2800e800f0e9400983030012008401480150aa2008c003802b858e006a00ac009004200a4011804f000e004c1d0839b071e15440c784f90a0a00ac1db802f002a00c40e883ef2f1203f4124401587760edc28284f9071e0e6c1d083ef2f5e042400a80f904b208cc8c582ce8063008c2a884f9031e1f7c16386d6805f0e6c1d082d907dd00ae0038551004613e401792b1005500be07b81048057008c027802b130a057cac681ec805755e48fd88c48053004c0048021074a094400cc303097e01240964013802600641d28a0c803300240108023000e0e94163855100520e6c00c40298042002400985512e4a008c01493f927ea0c9c3538507023602b473f91371d8645ac052802e8053004c2a880090042008c27c818f074a0b1c003928301220e3c19282a9146e1d7405687d303aa0d54054401380260e940048021064a02b43ae8e7f226e07348b540138026094411f8ed50aa2063c014401380260e94566401385e6004c004802100560b240c781e100ba018a015c0210012004c1cd8251049600a40158003044e04ec10d8235012e0c52015d54b2d5900a6174875c802b1414228401380120084003802302ea046c11a801303a2006c2a8401385fa08d2008c365038a07fc0e1400f841600c41ea830d117e2dca004c00900171ba413e82dc80130e941cd838f0012002c00782510cfa068c12580752d7e0cd415d81552d7e028c026809f045e05444a1400f8012008401b800901e5002e0eb800987360e942a883630fa61f640008015001e04f400480110016184c26c84fb09fa0a3c03f80130e0e0392009c251045e1e1a005c3a506c61f4c000839b0aa21f6400a800f027a0b2c005871d00261e1c15285bd00bd004e29c814305960a942de817d03ba202410583f1015a270c1a7400b874a0d8c3e98001073615443ec8015001200440c782cb0a36034c0668201001500462a882cb0a0a141c27c82f50212060c16c96c70596497c34393f90022587a004c00f0aa20d8c000818f059600242de802928fe0e6c1d285510fa61f640008015027a0e841658021008e0a943f884fd00ae0914009402980420e941b1839b0aa21f4c3ec8001002a003c128867d002704f4492802a801300841d083a506c60e6c2a887d30fb2000400a800f002604f416580090b21004e1af8029282623ec1818046801315441d283a106de002433e82692ce900260be8009041600c41868aca801f0e941cd855106c61f4c3ec8001002a16ec009800f00f60602018c72716e9004e1b180010aa20b2c1d2801b232e0e6c3e987d9002a0e3c1d0925f0052004c2c88565075659d2009c0130aa2465c92f802900120b2c0c785390b7a) (q (ReplayFast.packedGroup 6 0x72416382790002154400387450006003c5748001000a18ac39286490b3e00243fb980d12ae2c3c91e86cd06050026001800b00020f341ed831d163e57c4004400f800e000402580048017001c0018001000a002c00b800d80962ba2005c0910016001c000819f0009002e1f89514800f000c0108b4505820c4c196800300422ba40a183270e7e02440018b3f0002001431681b5034e134cafd80ce80070004001815505c60014b058957235648f400582c9000e02440068717064e0cc49c0873f0a720384269961c800f000400385092a36058400c97b92e4a07641ca400d81220004002960b12ae069c006938101c248f4000800509a6191c299873f064d003600080052c16255c8d5862b00060554003975112aa06d457a400b858e0004002960b12ae46ac392800302aa0b8c154800b011a0034174839d0032024438b800f065602e42f697511635003e0008005009a143c0e7801f2215003616382a90582002c000800302aa0e7400c809100020014b05895723560034474800302aa001c06e8413004e05bc170400d8002000c0aa82e3000a2ce4a778afa801700040018155000a582c00382e300160ba4006800f15ce00b458e400f80020014b0589631076255c8d5862b0e4a000c0aa83f3041e0594595836f11d20064048400d80020014b05896310762be41078afa80170b1c15482c1058e09ec13c80010aa20004002960b12c620ec4af88dd12ba226c4ab91ab0c560f54392800302aa001c17186e713a25d4457a8b2b16720dc408882e5037a27dc064830e800f0724012805a80070004002960b12ae46ac0058007001a2bbc15b8002801b0004002960b12c620ec4b08839001606ec0f182ff001e004c59980d50309001e00080052c16257c46e862b0e4a003400381e31542040c00080050f3616842cc4007801a57c400080052c16255c8d5832d000d00360068001000a582c4ab91ab00262b94ba8801080270004002960b12c620ec0f183af05fe4a6457c8b1d00662c2a006c001000a582c4b08839001a003c008832d15e9004616382c90002001415b86e70bda02dc58d86f905b6243447a400f83c617da005c001000a002c524886f12c6582a005c001000a002c1ea960b12ae258c8d5883b001e2b9c1f981fc801f0404003400b856e002c006c001144e0012005c001000a18940068001000a1c940b2837506ee002c59c400d87e61e4459c83290d362cac412809080170ca45954007aea22bd2001d75116b9000601c800b000600340008301006e2bd2000c001001607e4006800300522c6c056875d02523f9437e81c103f6062c7e58fbd012a495a000c2c7000e00a4000800d0016000c2068303121a039c404800f232e09b457a862f00222cac6418adf05c60ae459c809104fa0dc4130401187d21e6c48d85c2801f0b1c4048029001a002c0018b090e4e003c57a87f315420fcc0818b3905c6024c56f809104fa023c0ca400f858e202418180e7121a063c13c8525003a1212006c2c70016000c01484130632001c0068af5232e149456f80d7054602c4090813305c20924181400d858e0c64003800b000600a40f182b315be2ce415c808d002a0fcc048827d1656023c1b8835b161241b416c875d015a434a005c0030026006c005800f00520fdcba88971107600341ea8416801b0b1c0148001001a03840ef83bf060600fc0ed975112d246b43a2818f04f214e40088ad115ce055c0ae87a324161e2457d833912590046ba8896d106e25ac41a8745000e0dc40208acf15921e6c905937d1595003e163802900020fdc0f19751001a25c407083d51076077c20481fd15cd002e1638007031e09e41548029082600048cb85250056004406b800b00461f44188800f0121002e163852501ae465c0c782790196002c1918046803759ac0144013858e0b4c001400d83f20fdc00680430122134412c4011858e00a456583190e4e00f2001c01b005200440019521005e465cba8803112d20dd48d68b3300262bea018c2c70036000ca90802f232e0c64014800700221d141868b031286049c08f8130805f00a4008802f03c62b9c1ea81f4805f0b1c18c8029000e05d4008802f06ea0112017c2c7063200a40088fa9024e012200dc01100060b1c014818f063209e4003853900322b64ba894b712d22b2c43391ad232e51bc564802f159d00660b080148023000c0c7801115be0b440b082c3000e0052008cb5d0c4e00a400180110052465ca908b09036e2ce2008cb5d15ea078c524899710ce160c45b82ff1671000e048802901b6000c3c880ad0eba0044324880312d625b441a8837058e024432480290002063c0fc808f001a14b407084d10c32088489b81e5039e2b640ed803f00822cca008c75d015a02445ae8b1b039e023c89b989b1a6a1ba492b82390021000e06d840d0792000c00c8091011e2d740e780291f8e078c1598adf1672001c866837102de2caa00cc2c7012200a40c78279060614e4070800d811e5d443a2896d106e04d2001c2c701b610341e480010122063c13c8809028a000c5ae8af5039e023c00b80d70036398c0418fc715be003407f4003858e063c13c853901b6024400182e3006a2b9c57787450075000e1638809028a24340c782790552036c20683c900520004048804f232e006c00e800300620a0c00387d10032) (ReplayFast.packedGroup 2 0x420b1c001800b163e001c325800901220004002979b07b6255cc0691ab161e52fc40481711659002e0018007000200140058b3f0c4a1c940258ae907d60a0c05b813711b223748d5895f1c5a4f5a005c003000e000400295f100190026001800f15d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40114 : (runProg 6 (evenMask 217) (s40114,get4 s40114 0) p40114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3234 u61 61) u64 64),Z7496,(R u1 Z3 1)⟩,⟨(R Z906 u20 20),Z4146,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),Z5442,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2308 45),Z6759,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3500,(R Z7646 u24 24),(R u65 Z130 65)⟩,⟨Z1105,Z4531,Z1105,Z1105⟩,⟨(R Z1813 u103 103),Z5801,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2494 49),(R Z6866 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3732,(R Z7741 u108 108),(R Z455 u77 77)⟩,⟨Z1317,(R (R Z4804 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1957,Z6284,Z1957,Z1957⟩,⟨(R (R Z2652 u20 20) u60 60),Z7207,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z571,(R (R Z3980 u8 8) u72 72),Z7835,Z571⟩,⟨(R u84 Z1441 84),Z4967,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2158,Z6516,Z2158,Z2158⟩,⟨(R u113 Z2933 113),(R (R Z7404 u80 80) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3314 u120 120) u126 126),Z7531,(R u65 Z28 65)⟩,⟨Z962,Z4326,Z962,Z962⟩,⟨Z1637,Z5521,Z1637,Z1637⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6791 u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u84 Z187 84),Z3575,(R (R Z7666 u24 24) u64 64),(R u84 Z187 84)⟩,⟨Z1142,Z4596,Z1142,Z1142⟩,⟨Z1830,Z5996,Z1830,Z1830⟩,⟨(R u113 Z2519 113),(R Z6958 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z492,Z3767,(R Z7762 u64 64),Z492⟩,⟨Z1346,(R (R Z4828 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u39 Z1982 39),(R Z6329 u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u62 Z2743 62),Z7259,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z593,(R (R Z4011 u8 8) u72 72),Z593,Z593⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5005,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2191,(R Z6573 u108 108),Z2191,Z2191⟩,⟨Z3012,(R (R (R Z7433 u24 24) u64 64) u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R Z7567 u24 24),(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),Z4429,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5580,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),(R Z6823 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3620,Z7688,(R Z268 u8 8)⟩,⟨Z1181,Z4691,Z1181,Z1181⟩,⟨Z1857,Z6084,Z1857,Z1857⟩,⟨(R u113 Z2551 113),(R Z7017 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z510,Z3843,Z7783,Z510⟩,⟨Z1368,(R (R Z4853 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6396,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7300 u80 80) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z688,(R (R Z4046 u8 8) u72 72),Z688,Z688⟩,⟨(R u93 Z1490 93),Z5101,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2232,(R Z6628 u64 64),Z2232,Z2232⟩,⟨(R u124 Z3035 124),(R Z7451 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3430,(R Z7612 u108 108),(R u1 Z92 1)⟩,⟨(R u84 Z1040 84),Z4470,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1756,Z5666,Z1756,Z1756⟩,⟨Z2457,Z6848,Z2457,Z2457⟩⟩,⟨⟨Z300,Z3680,(R Z7713 u108 108),Z300⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4753 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1928,Z6200,Z1928,Z1928⟩,⟨(R u49 Z2589 49),Z7139,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3878,Z7810,(R u79 Z545 79)⟩,⟨Z1406,(R (R Z4893 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u109 Z2116 109),(R Z6460 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2839 u103 103),(R Z7361 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4095,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5139,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2255,Z6684,Z2255,Z2255⟩,⟨(R u124 Z3100 124),(R (R Z7468 u80 80) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3245,(R (R Z7505 u24 24) u108 108),(R u1 Z11 1)⟩,⟨(R u84 Z922 84),Z4155,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5457,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2315 109),(R Z6772 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3506,(R Z7652 u24 24),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1117 u24 24),Z4536,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1818,(R Z5906 u24 24),Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z6870,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z472,Z3738,(R Z7748 u108 108),Z472⟩,⟨Z1323,(R (R Z4812 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1964,(R (R Z6301 u24 24) u80 80),Z1964,Z1964⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7230 u24 24),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z575,(R (R Z3994 u8 8) u72 72),(R Z7847 u64 64),Z575⟩,⟨Z1445,Z4973,Z1445,Z1445⟩,⟨Z2171,(R Z6529 u64 64),Z2171,Z2171⟩,⟨Z2946,(R Z7415 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,(R Z7538 u64 64),(R u65 Z32 65)⟩,⟨(R u84 Z972 84),Z4342,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1650,Z5531,Z1650,Z1650⟩,⟨(R u45 Z2336 45),Z6798,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R (R Z7670 u24 24) u108 108),(R u1 Z201 1)⟩,⟨Z1146,Z4604,Z1146,Z1146⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u49 Z2523 49),(R Z6977 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z498,Z3794,Z7771,Z498⟩,⟨Z1351,(R (R Z4833 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u39 Z1989 39),(R (R Z6348 u64 64) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2750 56),(R Z7272 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4015 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z5014,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2199,Z6588,Z2199,Z2199⟩,⟨(R Z3021 u60 60),(R (R Z7437 u80 80) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R (R Z7577 u24 24) u64 64),(R u65 Z65 65)⟩,⟨(R u84 Z1028 84),Z4434,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1723,Z5599,Z1723,Z1723⟩,⟨(R u45 Z2394 45),(R Z6832 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z281,Z3639,(R Z7696 u64 64),Z281⟩,⟨Z1190,(R (R Z4733 u8 8) u72 72),Z1190,Z1190⟩,⟨(R Z1866 u108 108),Z6116,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2555 113),(R Z7030 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z516,Z3854,Z7788,Z516⟩,⟨Z1378,(R (R Z4861 u8 8) u72 72),Z1378,Z1378⟩,⟨(R u56 Z2044 56),Z6412,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7332 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z714,Z4062,Z714,Z714⟩,⟨(R u93 Z1497 93),Z5108,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2237 u108 108),(R Z6640 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3051,(R Z7455 u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,Z7623,(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),Z4476,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1761,Z5716,Z1761,Z1761⟩,⟨(R Z2461 u64 64),Z6852,(R Z2461 u64 64),(R Z2461 u64 64)⟩⟩,⟨⟨(R u79 Z343 79),Z3688,Z7725,(R u79 Z343 79)⟩,⟨(R u29 Z1267 29),(R (R Z4757 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1940,Z6216,Z1940,Z1940⟩,⟨(R u113 Z2603 113),Z7165,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3882,(R Z7818 u108 108),(R u79 Z550 79)⟩,⟨Z1410,Z4909,Z1410,Z1410⟩,⟨Z2133,(R Z6476 u24 24),Z2133,Z2133⟩,⟨(R u56 Z2852 56),(R Z7376 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z796,Z4102,Z796,Z796⟩,⟨(R u93 Z1531 93),Z5150,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2265 u60 60),Z6696,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7472 u80 80) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3259,Z7514,(R u65 Z20 65)⟩,⟨Z926,Z4170,Z926,Z926⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5472,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2320 109),(R Z6782 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3536,(R Z7656 u24 24),(R (R Z166 u8 8) u20 20)⟩,⟨Z1122,Z4564,Z1122,Z1122⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R Z6877 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z481,Z3758,(R Z7752 u108 108),Z481⟩,⟨Z1330,(R (R Z4816 u8 8) u72 72),Z1330,Z1330⟩,⟨Z1969,(R Z6312 u80 80),Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z7240,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z579,(R (R Z3998 u8 8) u72 72),Z579,Z579⟩,⟨(R u124 Z1449 124),Z4982,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2182,(R Z6544 u108 108),Z2182,Z2182⟩,⟨(R Z2970 u60 60),(R (R Z7424 u24 24) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,Z7542,(R u1 Z37 1)⟩,⟨(R u84 Z1016 84),Z4366,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1657 u80 80),Z5541,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2356 109),Z6809,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,(R Z7678 u24 24),(R u65 Z232 65)⟩,⟨Z1161,Z4651,Z1161,Z1161⟩,⟨Z1838,Z6024,Z1838,Z1838⟩,⟨(R u49 Z2527 49),(R Z6994 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z502,Z3823,(R Z7775 u64 64),Z502⟩,⟨Z1355,(R (R Z4840 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u39 Z2000 39),Z6364,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2779,Z7278,Z2779,Z2779⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4024 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1475 29),Z5028,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2211,(R Z6601 u108 108),Z2211,Z2211⟩,⟨(R u124 Z3026 124),(R (R Z7443 u64 64) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,Z7592,(R u65 Z69 65)⟩,⟨(R u84 Z1032 84),Z4447,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1736,Z5612,Z1736,Z1736⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6839,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z291,Z3645,Z7700,Z291⟩,⟨Z1197,(R (R Z4739 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨Z2574,(R Z7080 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z534 u15 15),Z3861,(R Z7797 u108 108),(R Z534 u15 15)⟩,⟨Z1386,(R (R Z4869 u8 8) u72 72),Z1386,Z1386⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6428,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u39 Z2807 39),(R Z7341 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4074,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),Z5116,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2241,Z6656,Z2241,Z2241⟩,⟨(R u124 Z3083 124),(R (R Z7460 u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3471,(R (R Z7636 u24 24) u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4488,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1770 39),Z5733,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6856 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z3716,Z7733,(R u1 Z415 1)⟩,⟨(R u93 Z1292 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1947,(R Z6232 u64 64),Z1947,Z1947⟩,⟨(R u113 Z2613 113),(R Z7191 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3886,(R (R Z7822 u64 64) u108 108),(R u79 Z557 79)⟩,⟨Z1414,Z4952,Z1414,Z1414⟩,⟨Z2146,(R (R Z6489 u24 24) u64 64),Z2146,Z2146⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7382 u64 64) u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4120,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R u45 Z2297 45),(R Z6712 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7478 u64 64) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3296 124),Z7523,(R u65 Z24 65)⟩,⟨(R Z957 u20 20),Z4314,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1629 u64 64),Z5510,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6786 u80 80) u108 108),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3563,(R Z7661 u24 24),(R u84 Z177 84)⟩,⟨Z1134,Z4587,Z1134,Z1134⟩,⟨Z1826,Z5980,Z1826,Z1826⟩,⟨(R u113 Z2515 113),(R Z6938 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z486,Z3762,(R Z7758 u64 64),Z486⟩,⟨Z1342,(R (R Z4821 u8 8) u72 72),Z1342,Z1342⟩,⟨Z1974,(R Z6320 u80 80),Z1974,Z1974⟩,⟨(R u113 Z2720 113),Z7248,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z583,(R (R Z4006 u8 8) u72 72),Z583,Z583⟩,⟨(R u84 Z1453 84),Z4995,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2186 u108 108),Z6560,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2987 124),(R (R Z7428 u24 24) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R Z7546 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z1020 84),Z4422,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2362 109),(R Z6818 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z255,Z3616,(R (R Z7684 u24 24) u64 64),Z255⟩,⟨(R Z1170 u24 24),Z4671,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1850,Z6052,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z7008 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z506,Z3830,(R Z7779 u108 108),Z506⟩,⟨Z1359,(R (R Z4848 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2030,Z6380,Z2030,Z2030⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7286 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4028 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),Z5089,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2215,Z6612,Z2215,Z2215⟩,⟨(R u124 Z3031 124),(R Z7447 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z88,Z3413,Z7599,Z88⟩,⟨(R u84 Z1036 84),Z4452,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1751,Z5653,Z1751,Z1751⟩,⟨Z2435,Z6843,Z2435,Z2435⟩⟩,⟨⟨(R Z295 u72 72),Z3671,Z7707,(R Z295 u72 72)⟩,⟨(R u84 Z1228 84),(R (R Z4744 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z1906 109),(R Z6185 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z7128,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z541,Z3874,(R (R Z7802 u64 64) u108 108),Z541⟩,⟨Z1396,(R (R Z4883 u8 8) u72 72),Z1396,Z1396⟩,⟨(R u45 Z2084 45),Z6444,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2835 u120 120),Z7353,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4083,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1506 29),Z5127,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2247,(R Z6672 u64 64),Z2247,Z2247⟩,⟨(R u124 Z3091 124),(R Z7464 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R (R Z7642 u24 24) u64 64),(R u65 Z126 65)⟩,⟨Z1091,Z4515,Z1091,Z1091⟩,⟨Z1789,Z5768,Z1789,Z1789⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6862 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3722,Z7737,(R u65 Z441 65)⟩,⟨Z1307,(R (R Z4800 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1951,(R Z6265 u108 108),Z1951,Z1951⟩,⟨(R u113 Z2617 113),(R (R Z7195 u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z567,(R (R Z3975 u8 8) u72 72),(R (R Z7826 u64 64) u108 108),Z567⟩,⟨(R (R Z1437 u20 20) u60 60),Z4957,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2151,Z6500,Z2151,Z2151⟩,⟨(R Z2916 u61 61),(R (R Z7399 u24 24) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4139,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2302 45),Z6748,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7485 u64 64) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3235 u61 61) u64 64),(R Z7501 u24 24),(R u1 Z5 1)⟩,⟨(R Z907 u20 20),Z4147,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5443,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6760,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z141,Z3501,(R Z7649 u24 24),Z141⟩,⟨Z1112,Z4532,Z1112,Z1112⟩,⟨(R Z1814 u103 103),Z5874,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2496 49),(R Z6867 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z459,Z3733,Z7742,Z459⟩,⟨Z1318,(R (R Z4806 u8 8) u72 72),Z1318,Z1318⟩,⟨Z1961,(R Z6292 u64 64),Z1961,Z1961⟩,⟨(R u124 Z2662 124),Z7210,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z572,(R (R Z3990 u8 8) u72 72),Z7844,Z572⟩,⟨Z1442,Z4968,Z1442,Z1442⟩,⟨Z2159,Z6520,Z2159,Z2159⟩,⟨(R u113 Z2934 113),(R Z7409 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,(R Z7532 u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z967 84),Z4327,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1641,Z5523,Z1641,Z1641⟩,⟨(R u45 Z2333 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3581,(R (R Z7667 u24 24) u108 108),(R Z189 u72 72)⟩,⟨Z1143,Z4599,Z1143,Z1143⟩,⟨Z1831,Z6000,Z1831,Z1831⟩,⟨(R u113 Z2520 113),(R Z6970 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z495,Z3771,(R Z7767 u64 64),Z495⟩,⟨Z1347,(R (R Z4829 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u39 Z1983 39),(R Z6332 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2744,Z7260,Z2744,Z2744⟩⟩,⟨⟨Z594,(R (R Z4012 u8 8) u72 72),Z594,Z594⟩,⟨(R u124 Z1458 124),Z5006,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2192,(R Z6576 u108 108),Z2192,Z2192⟩,⟨Z3015,(R Z7434 u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,(R Z7568 u24 24),(R u65 Z62 65)⟩,⟨(R u84 Z1025 84),Z4430,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5588,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6828 u24 24) u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3632,Z7689,(R Z269 u8 8)⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨(R u113 Z2552 113),(R Z7018 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z511,Z3847,Z7784,Z511⟩,⟨Z1369,(R (R Z4854 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6400 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2791 56),(R Z7305 u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z694,(R (R Z4047 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1492 93),Z5103,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2233,(R Z6629 u108 108),Z2233,Z2233⟩,⟨Z3037,(R (R Z7452 u64 64) u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3434,(R Z7613 u108 108),(R u1 Z99 1)⟩,⟨(R u84 Z1041 84),Z4471,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1757,Z5671,Z1757,Z1757⟩,⟨(R Z2458 u64 64),(R Z6849 u108 108),(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩,⟨⟨(R u39 Z319 39),Z3682,(R Z7714 u108 108),(R u39 Z319 39)⟩,⟨Z1254,(R (R Z4754 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1936,Z6204,Z1936,Z1936⟩,⟨(R u49 Z2590 49),(R Z7152 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z546,Z3879,(R Z7811 u64 64),Z546⟩,⟨Z1407,(R (R Z4897 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u109 Z2121 109),(R Z6464 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2841 56),(R Z7363 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z789,Z4096,Z789,Z789⟩,⟨(R u93 Z1527 93),Z5141,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2257,(R Z6685 u64 64),Z2257,Z2257⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7469 u80 80) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3254,(R Z7507 u24 24),(R u1 Z12 1)⟩,⟨(R u84 Z923 84),Z4156,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1592 93),Z5463,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2316 109),Z6774,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3527,(R (R Z7653 u24 24) u108 108),(R Z163 u8 8)⟩,⟨(R Z1118 u24 24),Z4551,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1819,Z5938,Z1819,Z1819⟩,⟨(R u113 Z2508 113),Z6872,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z475,Z3739,(R Z7749 u108 108),Z475⟩,⟨Z1325,(R (R Z4813 u8 8) u72 72),Z1325,Z1325⟩,⟨Z1966,(R (R Z6304 u24 24) u80 80),Z1966,Z1966⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7231 u24 24) u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z576,(R (R Z3995 u8 8) u72 72),(R Z7848 u64 64),Z576⟩,⟨(R u124 Z1446 124),Z4978,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2172,(R Z6532 u64 64),Z2172,Z2172⟩,⟨(R u62 Z2952 62),(R (R Z7416 u80 80) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R Z7539 u108 108),(R u65 Z34 65)⟩,⟨Z979,Z4343,Z979,Z979⟩,⟨(R Z1653 u80 80),Z5533,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6801,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R (R Z7671 u24 24) u108 108),(R u65 Z221 65)⟩,⟨Z1147,Z4619,Z1147,Z1147⟩,⟨Z1835,Z6012,Z1835,Z1835⟩,⟨(R u49 Z2524 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z499,Z3797,Z7772,Z499⟩,⟨Z1352,(R (R Z4837 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u39 Z1996 39),Z6352,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2752 62),(R Z7273 u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4016 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1471 29),Z5016,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2203,Z6592,Z2203,Z2203⟩,⟨(R Z3022 u60 60),(R Z7439 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R Z7587 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z1029 84),Z4436,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1733,Z5602,Z1733,Z1733⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6834,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z282,Z3641,Z7697,Z282⟩,⟨Z1193,(R (R Z4736 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1868 u108 108),Z6120,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2556 113),(R Z7035 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z522,Z3855,Z7789,Z522⟩,⟨Z1380,(R (R Z4862 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u56 Z2047 56),Z6416,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2802,(R Z7334 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4063,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5109,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2238 u108 108),(R Z6644 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3079 124),(R Z7457 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,Z7625,(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4479,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1762,Z5718,Z1762,Z1762⟩,⟨Z2469,Z6853,Z2469,Z2469⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3707,(R Z7726 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,Z6220,Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R Z7173 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3883,(R Z7819 u108 108),(R u79 Z551 79)⟩,⟨Z1411,Z4911,Z1411,Z1411⟩,⟨Z2136,(R Z6480 u24 24),Z2136,Z2136⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7377 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),Z4103,(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R u93 Z1532 93),Z5159,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2266 u60 60),(R Z6700 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7473 u64 64) u80 80) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3260,Z7517,(R u65 Z21 65)⟩,⟨Z927,Z4171,Z927,Z927⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨(R u109 Z2322 109),(R Z6783 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3538,(R Z7658 u24 24),(R (R Z167 u8 8) u20 20)⟩,⟨Z1124,Z4567,Z1124,Z1124⟩,⟨Z1823,Z5960,Z1823,Z1823⟩,⟨(R u113 Z2512 113),(R Z6882 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z482,Z3759,(R (R Z7753 u64 64) u108 108),Z482⟩,⟨Z1335,(R (R Z4817 u8 8) u72 72),Z1335,Z1335⟩,⟨Z1971,(R Z6313 u80 80),Z1971,Z1971⟩,⟨(R u113 Z2708 113),(R Z7241 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z580,(R (R Z3999 u8 8) u72 72),Z580,Z580⟩,⟨(R u84 Z1450 84),Z4984,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2183 u108 108),Z6548,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2975 124),(R (R Z7425 u24 24) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3331,Z7543,(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),Z4374,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1658 u80 80),Z5545,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2357 109),(R Z6811 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R Z7679 u24 24),(R u65 Z233 65)⟩,⟨Z1165,Z4652,Z1165,Z1165⟩,⟨Z1845,(R Z6028 u64 64),Z1845,Z1845⟩,⟨(R u49 Z2528 49),Z6995,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z503,Z3826,(R Z7776 u108 108),Z503⟩,⟨Z1356,(R (R Z4842 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u39 Z2001 39),Z6368,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7279,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4025 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z5041,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2212,(R Z6604 u108 108),Z2212,Z2212⟩,⟨(R u124 Z3028 124),(R Z7444 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R Z7596 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z1033 84),Z4448,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1737,Z5616,Z1737,Z1737⟩,⟨(R u109 Z2420 109),Z6840,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z292,Z3647,Z7701,Z292⟩,⟨Z1198,(R (R Z4740 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6168 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2575,Z7087,Z2575,Z2575⟩⟩,⟨⟨Z536,Z3866,(R Z7798 u108 108),Z536⟩,⟨Z1389,(R (R Z4870 u8 8) u72 72),Z1389,Z1389⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6432,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2828,(R (R Z7342 u24 24) u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z722 u77 77),Z4075,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1503 29),Z5117,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2243,Z6660,Z2243,Z2243⟩,⟨(R u124 Z3085 124),(R (R Z7461 u80 80) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R Z7638 u24 24),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4510,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1771 39),Z5737,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6857,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z429,Z3718,(R Z7734 u108 108),Z429⟩,⟨(R u93 Z1293 93),(R (R Z4763 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1948,Z6240,Z1948,Z1948⟩,⟨(R u113 Z2614 113),(R Z7192 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z562,Z3950,(R Z7823 u108 108),Z562⟩,⟨Z1416,Z4954,Z1416,Z1416⟩,⟨Z2147,(R (R Z6492 u24 24) u64 64),Z2147,Z2147⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7383,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4130,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2298 45),(R Z6730 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7481 u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3297 124),(R Z7524 u108 108),(R u65 Z25 65)⟩,⟨(R Z958 u20 20),Z4318,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5512,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2329,(R Z6787 u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u84 Z181 84),Z3566,(R Z7662 u24 24),(R u84 Z181 84)⟩,⟨Z1135,Z4588,Z1135,Z1135⟩,⟨Z1827,(R Z5984 u24 24),Z1827,Z1827⟩,⟨(R u113 Z2516 113),(R Z6941 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z488,Z3763,Z7759,Z488⟩,⟨Z1343,(R (R Z4825 u8 8) u72 72),Z1343,Z1343⟩,⟨Z1975,(R (R Z6321 u80 80) u108 108),Z1975,Z1975⟩,⟨Z2731,(R Z7250 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z584,(R (R Z4007 u8 8) u72 72),Z584,Z584⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5001,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2187,Z6564,Z2187,Z2187⟩,⟨(R u124 Z2988 124),(R (R Z7429 u24 24) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R (R Z7551 u64 64) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1021 84),Z4424,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2364 109),(R Z6819 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z256,Z3617,(R Z7685 u24 24),Z256⟩,⟨(R Z1172 u24 24),Z4672,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1851,Z6060,Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z7011,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z507,Z3831,(R Z7780 u108 108),Z507⟩,⟨Z1360,(R (R Z4849 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u39 Z2032 39),Z6384,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2785 u126 126),(R Z7291 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z671,(R (R Z4030 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1486 93),Z5090,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,Z6616,Z2229,Z2229⟩,⟨(R u124 Z3032 124),(R Z7448 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,Z7600,(R u1 Z89 1)⟩,⟨(R u84 Z1037 84),Z4466,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1752,Z5654,Z1752,Z1752⟩,⟨Z2442,Z6845,Z2442,Z2442⟩⟩,⟨⟨(R Z296 u72 72),Z3672,Z7710,(R Z296 u72 72)⟩,⟨Z1229,(R (R Z4745 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u109 Z1917 109),(R Z6188 u24 24),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2579 49),(R Z7130 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z542,Z3875,Z7803,Z542⟩,⟨Z1400,(R (R Z4884 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u45 Z2095 45),(R Z6448 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7355 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4084,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5129,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2249,Z6676,Z2249,Z2249⟩,⟨(R u124 Z3093 124),(R Z7465 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R Z7643 u24 24),(R u65 Z127 65)⟩,⟨Z1095,Z4516,Z1095,Z1095⟩,⟨Z1799,Z5774,Z1799,Z1799⟩,⟨(R u49 Z2490 49),(R Z6863 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3725,Z7738,(R u65 Z446 65)⟩,⟨Z1309,(R (R Z4801 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1953,(R Z6268 u108 108),Z1953,Z1953⟩,⟨Z2626,(R Z7197 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z568,(R (R Z3976 u8 8) u72 72),(R (R Z7831 u64 64) u108 108),Z568⟩,⟨(R (R Z1438 u20 20) u60 60),Z4960,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2152,Z6504,Z2152,Z2152⟩,⟨(R u113 Z2921 113),(R Z7400 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,Z4140,Z883,Z883⟩,⟨(R u29 Z1566 29),Z5433,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2303 45),(R Z6749 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,(R Z7486 u80 80),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3237 u61 61),(R Z7502 u24 24),(R u1 Z8 1)⟩,⟨(R u84 Z920 84),Z4148,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1583 93),Z5447,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2313 109),(R Z6763 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z150,Z3503,(R Z7650 u24 24),Z150⟩,⟨Z1114,Z4534,Z1114,Z1114⟩,⟨Z1815,Z5886,Z1815,Z1815⟩,⟨(R u49 Z2505 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z465,Z3735,Z7743,Z465⟩,⟨Z1321,(R (R Z4807 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1962,(R Z6296 u80 80),Z1962,Z1962⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7227 u24 24),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z573,(R (R Z3991 u8 8) u72 72),(R Z7845 u64 64),Z573⟩,⟨(R u124 Z1443 124),Z4969,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2161,Z6524,Z2161,Z2161⟩,⟨(R u113 Z2939 113),(R (R Z7411 u24 24) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,Z7533,(R u65 Z30 65)⟩,⟨(R u84 Z969 84),Z4332,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1643,Z5525,Z1643,Z1643⟩,⟨(R u45 Z2334 45),Z6796,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3582,(R (R Z7668 u24 24) u108 108),Z194⟩,⟨Z1144,Z4600,Z1144,Z1144⟩,⟨Z1832,(R Z6001 u108 108),Z1832,Z1832⟩,⟨(R u113 Z2521 113),(R Z6974 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z496,Z3773,(R Z7769 u108 108),Z496⟩,⟨Z1348,(R (R Z4831 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u39 Z1984 39),(R Z6336 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7269,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z599,(R (R Z4013 u8 8) u72 72),Z599,Z599⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5007,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2197,Z6580,Z2197,Z2197⟩,⟨Z3018,(R Z7435 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,(R (R Z7571 u24 24) u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z1026 84),Z4431,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5589,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2385 45),Z6829,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3633,(R Z7690 u108 108),(R Z270 u8 8)⟩,⟨Z1184,Z4707,Z1184,Z1184⟩,⟨Z1863,(R Z6100 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z3850,Z7785,Z512⟩,⟨Z1370,(R (R Z4858 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2041,(R Z6404 u24 24),Z2041,Z2041⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7312,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z695,(R (R Z4048 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1493 93),Z5104,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,(R Z6632 u108 108),Z2235,Z2235⟩,⟨Z3042,(R Z7453 u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R (R Z7617 u64 64) u108 108),(R u1 Z100 1)⟩,⟨Z1042,Z4474,Z1042,Z1042⟩,⟨Z1759,Z5679,Z1759,Z1759⟩,⟨(R Z2459 u64 64),Z6850,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3684,(R (R Z7717 u64 64) u108 108),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1255 29),(R (R Z4755 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,(R Z6208 u108 108),Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R Z7153 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z547,Z3880,(R Z7814 u64 64),Z547⟩,⟨Z1408,Z4907,Z1408,Z1408⟩,⟨(R u109 Z2122 109),(R (R Z6468 u24 24) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2843 56),Z7364,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z790,Z4098,Z790,Z790⟩,⟨(R u93 Z1528 93),Z5142,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2260,(R Z6688 u64 64),Z2260,Z2260⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7470 u80 80) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3255,(R Z7510 u24 24),(R u1 Z18 1)⟩,⟨(R u84 Z924 84),Z4162,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5464,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2318 109),Z6775,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3528,(R Z7654 u24 24),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1119 u24 24),Z4552,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1820,Z5942,Z1820,Z1820⟩,⟨(R u113 Z2509 113),Z6875,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z478,Z3741,(R Z7750 u108 108),Z478⟩,⟨Z1327,(R (R Z4814 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1967,(R Z6308 u80 80),Z1967,Z1967⟩,⟨Z2681,(R Z7232 u24 24),Z2681,Z2681⟩⟩,⟨⟨Z577,(R (R Z3996 u8 8) u72 72),Z577,Z577⟩,⟨(R u84 Z1447 84),Z4979,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2179,Z6536,Z2179,Z2179⟩,⟨(R u62 Z2953 62),(R Z7421 u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨Z35,Z3324,Z7540,Z35⟩,⟨Z980,Z4346,Z980,Z980⟩,⟨(R Z1655 u80 80),Z5535,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2338 45),(R Z6805 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u65 Z226 65)⟩,⟨Z1148,Z4620,Z1148,Z1148⟩,⟨Z1836,Z6016,Z1836,Z1836⟩,⟨(R u49 Z2525 49),(R Z6991 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z500,Z3799,Z7773,Z500⟩,⟨Z1353,(R (R Z4838 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u39 Z1998 39),(R Z6356 u24 24),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u62 Z2754 62),(R Z7274 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4022 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5022,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2209,Z6596,Z2209,Z2209⟩,⟨(R Z3023 u60 60),(R Z7440 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,Z7588,(R u65 Z67 65)⟩,⟨(R u84 Z1030 84),Z4442,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1734,Z5610,Z1734,Z1734⟩,⟨(R u109 Z2409 109),Z6835,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z283,Z3642,(R Z7698 u108 108),Z283⟩,⟨Z1195,(R (R Z4737 u8 8) u72 72),Z1195,Z1195⟩,⟨(R Z1869 u108 108),(R Z6124 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2557 113),(R Z7074 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z528,Z3856,(R Z7790 u64 64),Z528⟩,⟨Z1381,(R (R Z4863 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2067,Z6420,Z2067,Z2067⟩,⟨(R u39 Z2803 39),(R Z7335 u24 24),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4070,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1500,Z5114,Z1500,Z1500⟩,⟨(R Z2239 u108 108),(R Z6648 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3080 124),(R Z7458 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R Z7634 u24 24),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4486,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,Z5724,Z1763,Z1763⟩,⟨Z2475,Z6854,Z2475,Z2475⟩⟩,⟨⟨Z406,Z3708,(R Z7729 u64 64),Z406⟩,⟨(R u93 Z1286 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1945,Z6224,Z1945,Z1945⟩,⟨(R u113 Z2605 113),(R Z7181 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3884,(R Z7820 u108 108),(R u79 Z555 79)⟩,⟨Z1412,Z4915,Z1412,Z1412⟩,⟨Z2139,(R Z6484 u24 24),Z2139,Z2139⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7378 u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z4118,(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R u93 Z1534 93),Z5182,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2267 u60 60),Z6704,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7475 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3261,(R Z7521 u64 64),(R u65 Z22 65)⟩,⟨Z934,Z4187,Z934,Z934⟩,⟨(R Z1627 u24 24),Z5476,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2323 109),(R Z6784 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3540,(R (R Z7659 u24 24) u64 64),(R u84 Z175 84)⟩,⟨Z1132,Z4568,Z1132,Z1132⟩,⟨Z1824,Z5964,Z1824,Z1824⟩,⟨(R u113 Z2513 113),(R Z6931 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z483,Z3760,Z7754,Z483⟩,⟨Z1336,(R (R Z4819 u8 8) u72 72),Z1336,Z1336⟩,⟨Z1972,(R Z6316 u80 80),Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z7243,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z581,(R (R Z4002 u8 8) u72 72),Z581,Z581⟩,⟨Z1451,Z4991,Z1451,Z1451⟩,⟨(R Z2184 u108 108),Z6552,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2976 124),(R (R Z7426 u24 24) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,Z7544,(R u1 Z39 1)⟩,⟨(R u84 Z1018 84),Z4384,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1659,Z5546,Z1659,Z1659⟩,⟨(R u109 Z2359 109),Z6813,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3614,(R Z7680 u24 24),(R Z244 u77 77)⟩,⟨Z1167,Z4656,Z1167,Z1167⟩,⟨Z1847,Z6036,Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R Z7002 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z504,Z3827,(R Z7777 u108 108),Z504⟩,⟨Z1357,(R (R Z4843 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u39 Z2002 39),Z6372,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7284,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4026 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5046,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2213,Z6608,Z2213,Z2213⟩,⟨(R u124 Z3029 124),(R Z7445 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3405,Z7597,(R u65 Z71 65)⟩,⟨(R u84 Z1034 84),Z4450,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1749,Z5619,Z1749,Z1749⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6841 u108 108),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z293,Z3649,(R Z7704 u64 64),Z293⟩,⟨Z1199,(R (R Z4741 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6180,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2576 49),(R (R Z7111 u24 24) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z537 u15 15),Z3868,(R Z7799 u108 108),(R Z537 u15 15)⟩,⟨Z1391,(R (R Z4871 u8 8) u72 72),Z1391,Z1391⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6436,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2831,Z7349,Z2831,Z2831⟩⟩,⟨⟨(R u79 Z767 79),Z4078,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5118,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2244,Z6664,Z2244,Z2244⟩,⟨(R u124 Z3087 124),(R Z7462 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R Z7640 u24 24),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4511,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1782 39),Z5738,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2485 u80 80),Z6858,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,Z7735,(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),(R (R Z4767 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1949,(R Z6248 u24 24),Z1949,Z1949⟩,⟨(R u113 Z2615 113),(R Z7193 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z565,Z3970,(R Z7824 u108 108),Z565⟩,⟨Z1419,Z4955,Z1419,Z1419⟩,⟨Z2148,Z6496,Z2148,Z2148⟩,⟨(R u49 Z2895 49),Z7386,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4132,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2299 45),(R Z6741 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7482 u64 64) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3300,Z7525,(R u65 Z26 65)⟩,⟨(R Z959 u20 20),Z4320,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5516,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u45 Z2330 45),(R Z6788 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3572,(R Z7663 u24 24),Z182⟩,⟨Z1137,Z4594,Z1137,Z1137⟩,⟨Z1828,Z5988,Z1828,Z1828⟩,⟨(R u113 Z2517 113),(R Z6944 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z489,Z3764,Z7760,Z489⟩,⟨Z1344,(R (R Z4826 u8 8) u72 72),Z1344,Z1344⟩,⟨Z1976,(R (R Z6324 u80 80) u108 108),Z1976,Z1976⟩,⟨Z2734,Z7251,Z2734,Z2734⟩⟩,⟨⟨Z585,(R (R Z4008 u8 8) u72 72),Z585,Z585⟩,⟨(R u124 Z1455 124),Z5002,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2188 u108 108),(R Z6568 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2997 u126 126),(R (R Z7431 u24 24) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,Z7559,(R u1 Z43 1)⟩,⟨(R u84 Z1022 84),Z4426,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5571,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2381 u126 126),(R Z6820 u24 24),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z264,Z3618,(R (R Z7686 u24 24) u64 64),Z264⟩,⟨Z1177,Z4675,Z1177,Z1177⟩,⟨Z1854,Z6068,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z7013,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z508,Z3837,(R (R Z7781 u64 64) u108 108),Z508⟩,⟨Z1362,(R (R Z4850 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6388,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7295 u24 24) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z682,(R (R Z4031 u8 8) u72 72),Z682,Z682⟩,⟨(R u93 Z1488 93),Z5091,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2230,Z6620,Z2230,Z2230⟩,⟨(R u124 Z3033 124),(R Z7449 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,(R Z7604 u64 64),(R u1 Z90 1)⟩,⟨(R u84 Z1038 84),Z4467,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1753,Z5656,Z1753,Z1753⟩,⟨Z2453,Z6846,Z2453,Z2453⟩⟩,⟨⟨(R Z297 u72 72),Z3675,(R Z7711 u64 64),(R Z297 u72 72)⟩,⟨(R u84 Z1232 84),(R (R Z4746 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1920 u103 103),Z6192,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2586 49),Z7131,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3876,Z7808,(R u79 Z543 79)⟩,⟨Z1402,(R (R Z4888 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u109 Z2110 109),(R Z6452 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7356,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4087,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1508 29),Z5137,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2251,Z6680,Z2251,Z2251⟩,⟨(R u124 Z3096 124),(R Z7466 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R Z7644 u24 24),(R u65 Z128 65)⟩,⟨Z1101,Z4527,Z1101,Z1101⟩,⟨Z1800,Z5778,Z1800,Z1800⟩,⟨(R u49 Z2492 49),(R Z6864 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3726,Z7739,(R u65 Z447 65)⟩,⟨Z1315,(R (R Z4802 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1954,Z6272,Z1954,Z1954⟩,⟨Z2628,(R Z7199 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z569,(R (R Z3978 u8 8) u72 72),Z7833,Z569⟩,⟨(R (R Z1439 u20 20) u60 60),Z4965,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2156,(R Z6508 u108 108),Z2156,Z2156⟩,⟨(R u113 Z2927 113),(R Z7402 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z904 u20 20),Z4143,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1568 29),Z5434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2305 45),Z6753,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7488 u64 64) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3242,(R Z7504 u24 24),(R u1 Z9 1)⟩,⟨(R u84 Z921 84),Z4152,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),Z5455,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2314 109),(R Z6764 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z156,Z3505,(R (R Z7651 u24 24) u64 64),Z156⟩,⟨(R Z1116 u24 24),Z4535,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1817 u103 103),Z5902,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2506 113),Z6869,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z471,Z3737,(R Z7747 u64 64),Z471⟩,⟨Z1322,(R (R Z4808 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1963,(R Z6300 u80 80),Z1963,Z1963⟩,⟨(R u124 Z2668 124),(R Z7228 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z574,(R (R Z3992 u8 8) u72 72),Z7846,Z574⟩,⟨(R u84 Z1444 84),Z4970,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2170,Z6528,Z2170,Z2170⟩,⟨Z2942,(R Z7413 u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,Z7534,(R u65 Z31 65)⟩,⟨(R u84 Z971 84),Z4336,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1647,Z5527,Z1647,Z1647⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6797,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3585,(R (R Z7669 u24 24) u108 108),(R u1 Z195 1)⟩,⟨Z1145,Z4603,Z1145,Z1145⟩,⟨Z1833,(R Z6004 u108 108),Z1833,Z1833⟩,⟨Z2522,(R (R Z6975 u24 24) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z497,Z3793,Z7770,Z497⟩,⟨Z1349,(R (R Z4832 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u39 Z1986 39),(R Z6341 u80 80),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7271 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z605,(R (R Z4014 u8 8) u72 72),Z605,Z605⟩,⟨(R u29 Z1468 29),Z5011,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2198,Z6584,Z2198,Z2198⟩,⟨(R Z3020 u60 60),(R Z7436 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R Z7576 u24 24),(R u65 Z64 65)⟩,⟨(R u84 Z1027 84),Z4432,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6830,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z272,Z3637,Z7691,Z272⟩,⟨Z1186,Z4708,Z1186,Z1186⟩,⟨(R Z1865 u108 108),Z6104,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2554 113),Z7029,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z515,Z3852,(R Z7786 u64 64),Z515⟩,⟨Z1375,(R (R Z4859 u8 8) u72 72),Z1375,Z1375⟩,⟨(R u56 Z2042 56),Z6408,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2796 56),(R Z7320 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z696,Z4050,Z696,Z696⟩,⟨(R u93 Z1495 93),Z5106,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2236 u108 108),(R Z6636 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3044,(R (R Z7454 u80 80) u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,Z7618,(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4475,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5710,Z1760,Z1760⟩,⟨(R Z2460 u64 64),Z6851,(R Z2460 u64 64),(R Z2460 u64 64)⟩⟩,⟨⟨(R u79 Z340 79),Z3686,Z7723,(R u79 Z340 79)⟩,⟨(R u29 Z1266 29),(R (R Z4756 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1939,Z6212,Z1939,Z1939⟩,⟨(R u113 Z2602 113),Z7163,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z548,Z3881,(R Z7816 u64 64),Z548⟩,⟨Z1409,Z4908,Z1409,Z1409⟩,⟨(R u109 Z2128 109),(R Z6472 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2846 56),(R Z7369 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z793,Z4099,Z793,Z793⟩,⟨(R u93 Z1529 93),Z5147,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2263 u60 60),Z6692,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7471 u80 80) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,(R (R Z7511 u24 24) u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z925 84),Z4167,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1594 93),Z5468,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2319 109),(R Z6778 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3531,(R Z7655 u24 24),(R Z165 u20 20)⟩,⟨(R Z1121 u24 24),Z4556,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1821,Z5946,Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z6876,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z480,Z3756,(R Z7751 u108 108),Z480⟩,⟨Z1328,(R (R Z4815 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1968,(R Z6309 u80 80),Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R (R Z7237 u24 24) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z578,(R (R Z3997 u8 8) u72 72),Z578,Z578⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4981,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2180,(R Z6541 u108 108),Z2180,Z2180⟩,⟨(R u62 Z2965 62),(R (R Z7423 u24 24) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z7541,(R u1 Z36 1)⟩,⟨Z988,Z4347,Z988,Z988⟩,⟨(R Z1656 u80 80),Z5537,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6808,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,(R (R Z7677 u24 24) u64 64),(R u65 Z227 65)⟩,⟨Z1160,Z4650,Z1160,Z1160⟩,⟨Z1837,Z6020,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6992,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z501,Z3800,Z7774,Z501⟩,⟨Z1354,(R (R Z4839 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u39 Z1999 39),Z6360,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2770,(R (R Z7277 u64 64) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4023 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1474 29),Z5023,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2210,(R Z6600 u64 64),Z2210,Z2210⟩,⟨(R Z3024 u60 60),(R Z7442 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R Z7590 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1031 84),Z4446,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1735,Z5611,Z1735,Z1735⟩,⟨(R u109 Z2411 109),(R Z6838 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z290,Z3644,Z7699,Z290⟩,⟨Z1196,(R (R Z4738 u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z1870 u108 108),(R Z6144 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2558 113),(R (R Z7075 u80 80) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z533 u15 15),Z3857,(R Z7795 u64 64),(R Z533 u15 15)⟩,⟨Z1383,(R (R Z4867 u8 8) u72 72),Z1383,Z1383⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6424 u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u39 Z2804 39),(R (R Z7336 u24 24) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4071,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),Z5115,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2240 u108 108),(R (R Z6652 u64 64) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3082 124),(R Z7459 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R Z7635 u24 24),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4487,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R Z2482 u108 108),(R Z6855 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z3710,(R Z7731 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),(R (R Z4761 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1946,Z6228,Z1946,Z1946⟩,⟨(R u113 Z2612 113),(R (R Z7190 u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3885,(R Z7821 u108 108),(R u79 Z556 79)⟩,⟨Z1413,Z4920,Z1413,Z1413⟩,⟨Z2144,(R Z6488 u24 24),Z2144,Z2144⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7379 u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4119,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1552 u126 126),Z5418,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2268 u60 60),(R Z6708 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7477 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3263,Z7522,(R u65 Z23 65)⟩,⟨Z936,Z4188,Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),Z5480,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2325 109),(R Z6785 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3543,(R (R Z7660 u24 24) u108 108),Z176⟩,⟨Z1133,Z4572,Z1133,Z1133⟩,⟨Z1825,Z5976,Z1825,Z1825⟩,⟨(R u113 Z2514 113),(R Z6936 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z485,Z3761,Z7757,Z485⟩,⟨Z1341,(R (R Z4820 u8 8) u72 72),Z1341,Z1341⟩,⟨Z1973,(R Z6317 u80 80),Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R Z7247 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z582,(R (R Z4003 u8 8) u72 72),Z582,Z582⟩,⟨(R u124 Z1452 124),Z4993,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2185 u108 108),Z6556,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2986 124),(R (R (R Z7427 u24 24) u80 80) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,(R Z7545 u64 64),(R u1 Z40 1)⟩,⟨(R u84 Z1019 84),Z4420,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2360 109),(R Z6817 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z247,Z3615,(R (R Z7681 u24 24) u64 64),Z247⟩,⟨(R Z1169 u24 24),Z4670,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1848,Z6048,Z1848,Z1848⟩,⟨(R u49 Z2530 49),Z7003,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z505,Z3829,(R Z7778 u108 108),Z505⟩,⟨Z1358,(R (R Z4844 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u39 Z2003 39),(R Z6376 u108 108),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2783 u120 120),Z7285,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4027 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),Z5088,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2214,Z6609,Z2214,Z2214⟩,⟨(R u124 Z3030 124),(R (R Z7446 u80 80) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z87,Z3410,(R Z7598 u108 108),Z87⟩,⟨(R u84 Z1035 84),Z4451,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1750,Z5637,Z1750,Z1750⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6842,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3651,(R Z7705 u108 108),(R Z294 u72 72)⟩,⟨Z1200,(R (R Z4742 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z6184,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),(R Z7127 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3873,(R Z7800 u108 108),(R u79 Z539 79)⟩,⟨Z1395,(R (R Z4875 u8 8) u72 72),Z1395,Z1395⟩,⟨(R (R Z2082 u72 72) u120 120),Z6440,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7352 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z768 79),Z4079,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1505 29),Z5126,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2246,Z6668,Z2246,Z2246⟩,⟨(R u124 Z3089 124),(R Z7463 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R Z7641 u24 24),(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z4512,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1783 39),Z5742,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6860,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,Z7736,(R u65 Z440 65)⟩,⟨Z1304,(R (R Z4799 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1950,Z6252,Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R Z7194 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z566,(R (R Z3974 u8 8) u72 72),(R Z7825 u108 108),Z566⟩,⟨Z1425,Z4956,Z1425,Z1425⟩,⟨Z2150,Z6497,Z2150,Z2150⟩,⟨(R u49 Z2902 49),Z7390,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4138,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z5431,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2301 45),(R Z6747 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7484 u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3309 124),(R Z7530 u64 64),(R u65 Z27 65)⟩,⟨(R Z960 u20 20),Z4322,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5520,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6789 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3574,(R Z7665 u24 24),(R u84 Z183 84)⟩,⟨Z1138,Z4595,Z1138,Z1138⟩,⟨Z1829,Z5992,Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z6951,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z491,Z3765,Z7761,Z491⟩,⟨Z1345,(R (R Z4827 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u39 Z1978 39),(R Z6328 u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7258 u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z588,(R (R Z4010 u8 8) u72 72),Z588,Z588⟩,⟨(R u84 Z1456 84),Z5003,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,⟨Z2999,(R (R Z7432 u24 24) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R Z7560 u64 64),(R u1 Z44 1)⟩,⟨(R u84 Z1023 84),Z4427,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5576,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,(R (R Z6822 u24 24) u108 108),Z2382,Z2382⟩⟩,⟨⟨Z267,Z3619,(R (R Z7687 u24 24) u64 64),Z267⟩,⟨Z1180,Z4676,Z1180,Z1180⟩,⟨Z1856,Z6080,Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R Z7016 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z509,Z3841,Z7782,Z509⟩,⟨Z1365,(R (R Z4852 u8 8) u72 72),Z1365,Z1365⟩,⟨(R u39 Z2035 39),Z6392,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2787,(R Z7296 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z685,(R (R Z4032 u8 8) u72 72),Z685,Z685⟩,⟨(R u93 Z1489 93),Z5093,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2231,Z6624,Z2231,Z2231⟩,⟨(R u124 Z3034 124),(R Z7450 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,(R Z7611 u64 64),(R u1 Z91 1)⟩,⟨(R u84 Z1039 84),Z4468,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1755,Z5662,Z1755,Z1755⟩,⟨(R Z2456 u64 64),(R Z6847 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z299 u72 72),Z3677,(R Z7712 u108 108),(R Z299 u72 72)⟩,⟨(R u84 Z1238 84),(R (R Z4750 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1924,Z6196,Z1924,Z1924⟩,⟨(R u49 Z2588 49),(R Z7138 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3877,Z7809,(R u79 Z544 79)⟩,⟨Z1403,(R (R Z4889 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u109 Z2115 109),(R Z6456 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7357,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4094,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5138,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2253,Z6681,Z2253,Z2253⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7467 u64 64) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,(R (R Z7645 u24 24) u108 108),(R u65 Z129 65)⟩,⟨Z1102,Z4528,Z1102,Z1102⟩,⟨(R Z1812 u103 103),Z5782,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2493 49),(R Z6865 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3729,(R Z7740 u64 64),(R u65 Z452 65)⟩,⟨Z1316,(R (R Z4803 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1956,Z6276,Z1956,Z1956⟩,⟨(R u56 Z2634 56),(R Z7200 u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z570,(R (R Z3979 u8 8) u72 72),Z7834,Z570⟩,⟨Z1440,Z4966,Z1440,Z1440⟩,⟨Z2157,Z6512,Z2157,Z2157⟩,⟨(R u113 Z2928 113),(R Z7403 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z905 u20 20),Z4144,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),Z5436,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2306 45),(R Z6757 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7493,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40114 ok40114)
