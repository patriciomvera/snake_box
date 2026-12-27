import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 129751499767816) (lf 57349)) (node (lf 11745452171) (lf 1080963977066709046) (lf 9002947965552190685254) (lf 11745452171)) (node (lf 128107132035271) (lf 9150449846254446313516) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 8855401035659521736776) (lf 6912794663) (lf 6912794663))) (node (node (lf 1122313) (lf 3350935) (lf 6789140487533087719438) (lf 1122313)) (node (lf 1482805) (lf 1144026466477916236) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 9298059828740921819182) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 9372026969911710318676) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3556941843) (lf 3457393) (lf 7231862349700968775702) (lf 3556941843)) (node (lf 1515701) (lf 1144046257687216240) (lf 1515701) (lf 1515701)) (node (lf 5839167561) (lf 116560312827956) (lf 5839167561) (lf 5839167561)) (node (lf 16309182643) (lf 698140415546802196) (lf 16309182643) (lf 16309182643))) (node (node (lf 1843393) (lf 918828892922937388) (lf 9076689887159191650340) (lf 1843393)) (node (lf 581699) (lf 112160789856286) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 109964048269376) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957162926262) (lf 1130533262130511942) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1335435) (lf 3490065) (lf 8559955859918876213260) (lf 1335435)) (node (lf 15906218149) (lf 1008911880586788928) (lf 9003074085033454960744) (lf 15906218149)) (node (lf 15772262603) (lf 116559775957036) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 8265096220299510841420) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 3293511) (lf 7231952417295469838350) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 16643981347) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 139649654702126) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574823) (lf 9298276037806919712880) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256632915856606773254) (lf 3375485) (lf 9076545764274534137878) (lf 10256632915856606773254)) (node (lf 1564851) (lf 8264916051025648255006) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 9150666023434607001652) (lf 1007709) (lf 1007709)) (node (lf 139104664576213) (lf 1130511268676403222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773348927598900822020) (lf 1135014320024813612) (lf 8781532975879558823974) (lf 10773348927598900822020)) (node (lf 112713432342661) (lf 9298113863140357341214) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 116561118134336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775456441) (lf 16846225512) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 7674728317161321299980) (lf 9463472261)) (node (lf 16040452267) (lf 13423370312) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114897932) (lf 9150666019036560490540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081641) (lf 9298276018015710412876) (lf 16712081641) (lf 16712081641))) (node (node (lf 112161729912970) (lf 3391835) (lf 108861181181966) (lf 112161729912970)) (node (lf 135802102669491) (lf 1080980471888609364) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 9298239972726016966702) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144046262788341934) (lf 1130534357481406472) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782210711) (lf 810734798842003486) (lf 8707754997987748134934) (lf 118209782210711)) (node (lf 4094074925) (lf 7084360459103108497438) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 8265042165009354391606) (lf 1728667) (lf 1728667)) (node (lf 9298262528114529304756) (lf 1130504672680280102) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10847144912192639614982) (lf 1144021519413788718) (lf 127554489745446) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 6715398563727063498796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 9298122889031309770816) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675347516) (lf 78074452492296) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 7305577264003856629774) (lf 2617368583)) (node (lf 1581229) (lf 954875276826345539) (lf 1581229) (lf 1581229)) (node (lf 8707854109071898132676) (lf 9297978763947629002798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 138553498501216) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5435940873) (lf 3211625) (lf 7305649324896429572116) (lf 5435940873)) (node (lf 35737953558581) (lf 1135024764781297750) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 9371810779537410097204) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194321) (lf 1130531059214909452) (lf 16175194321) (lf 16175194321))) (node (node (lf 156136825323532) (lf 1116982328389730334) (lf 9076897045045469675542) (lf 156136825323532)) (node (lf 12819292319) (lf 7379562407478526738462) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 139650191573046) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672215) (lf 1044936279022436408) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1351817) (lf 1116991674574110772) (lf 9076897063737167347768) (lf 1351817)) (node (lf 7047028807) (lf 7822230229749414133804) (lf 7047028807) (lf 7047028807)) (node (lf 15906676933) (lf 8855355999663247949896) (lf 15906676933) (lf 15906676933)) (node (lf 140204310388927) (lf 7674728314962298044424) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 5460875833932270125068) (lf 548871)) (node (lf 1417261) (lf 1144014371850010678) (lf 127556637229126) (lf 1417261)) (node (lf 114912455598217) (lf 109962706092076) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 9298239987019668127816) (lf 15638257831) (lf 15638257831))) (node (node (lf 1122439) (lf 3473729) (lf 8560027918612425900046) (lf 1122439)) (node (lf 64325255864357) (lf 14227767363) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 7896125293534955274286) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057627309) (lf 8855446079352376918102) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10182981059645083369476) (lf 3195253) (lf 8707601875600417259542) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 1144050655733727352) (lf 16711688377) (lf 16711688377)) (node (lf 8120885321) (lf 136351522422836) (lf 8120885321) (lf 8120885321)) (node (lf 68727329415221) (lf 1130504671472320532) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 13087637548) (lf 127554355527716) (lf 319523)) (node (lf 1630403) (lf 9371864810638310735902) (lf 1630403) (lf 1630403)) (node (lf 6510338129) (lf 8855337980866691924032) (lf 6510338129) (lf 6510338129)) (node (lf 8121147509) (lf 13288562758) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 82472767504396) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1116998271643877440) (lf 134155988795496) (lf 130303739076749)) (node (lf 1679437) (lf 136350985551916) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 9371900864724097204300) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3293515) (lf 9076626824669780443150) (lf 1155085)) (node (lf 9002857884217955877012) (lf 16912769148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933397) (lf 9150539919346505515054) (lf 5704933397) (lf 5704933397)) (node (lf 110621361578709332567834670) (lf 698134917183275016) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282159251) (lf 3473789) (lf 7674674279463350894614) (lf 12282159251)) (node (lf 1466539) (lf 9371720695450234617886) (lf 1466539) (lf 1466539)) (node (lf 12765696389844770111562) (lf 9372062981116543303732) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028053) (lf 1130531059885998102) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12148056197) (lf 810743601377476654) (lf 8560181054193896308774) (lf 12148056197)) (node (lf 117111747289221) (lf 9298122870339612098590) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 136352327729216) (lf 1876163) (lf 1876163)) (node (lf 136905708437688) (lf 15838699628) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 7674737324360576057356) (lf 11074117765)) (node (lf 12819226767) (lf 954873085252239432) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 9372080991117006307372) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 123159530176596) (lf 1925227) (lf 1925227))) (node (node (lf 2080497675) (lf 3375457) (lf 114358739402766) (lf 2080497675)) (node (lf 135802102669463) (lf 1135023662652096579) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 7379517383576880857140) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856946257) (lf 9127813128) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416376981) (lf 900806791725080606) (lf 108861718052886) (lf 12416376981)) (node (lf 8389107757) (lf 7822230222052832739358) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 9371846809433940754486) (lf 1810525) (lf 1810525)) (node (lf 69827109511255) (lf 936839992360697894) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15503646887) (lf 918833290969448500) (lf 8560172056890246201400) (lf 15503646887)) (node (lf 963880284776317062) (lf 7822203208151649861676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258149) (lf 9298167925027583557696) (lf 7047258149) (lf 7047258149)) (node (lf 139104664527037) (lf 7305586267904576503816) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 6051207674188580175886) (lf 4765048839)) (node (lf 131954281660588) (lf 963882483530252364) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854107422429315212) (lf 105564793733166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 139654083887216) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 149538950201352) (lf 3178861) (lf 7305793440084505690132) (lf 149538950201352)) (node (lf 1405189058262908980) (lf 1080987068958376032) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804116164759) (lf 7896107282434980642868) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175145169) (lf 10403020812) (lf 16175145169) (lf 16175145169))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 7305658340891777351716) (lf 1302559)) (node (lf 17114325151) (lf 7896071241543333707806) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 8265105215404137693238) (lf 16980353229) (lf 16980353229)) (node (lf 136905775308983) (lf 1130537659237564472) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1908921) (lf 1144013269854871604) (lf 9002902928456405270596) (lf 1908921)) (node (lf 57729796874309) (lf 9371756731943835041836) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 116561655005256) (lf 15369543845) (lf 15369543845)) (node (lf 1148555359906676926) (lf 107761266884616) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 7305550241306580729868) (lf 1204357)) (node (lf 11068532857727317475340) (lf 12886237248) (lf 134153707094086) (lf 11068532857727317475340)) (node (lf 936859236700815496) (lf 9371846803936382615596) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781959) (lf 9372081006510169096264) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 3178821) (lf 6789149494732342476814) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 14362001475) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430984) (lf 9298077843139431333934) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127393965) (lf 9372026971011221946454) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147925125) (lf 3162487) (lf 6789149499130388987926) (lf 12147925125)) (node (lf 1007677) (lf 1144052856904466556) (lf 1007677) (lf 1007677)) (node (lf 8120967241) (lf 8855392017465150701620) (lf 8120967241) (lf 8120967241)) (node (lf 68727329300533) (lf 1130534358286712852) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1368227) (lf 963864889196724268) (lf 7305739406784581795878) (lf 1368227)) (node (lf 46734412161093) (lf 131951999451166) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 112163071557696) (lf 15101305041) (lf 15101305041)) (node (lf 8121147449) (lf 13959913552) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 7305649320498383061004) (lf 2483101701)) (node (lf 61026049810471) (lf 1144019866924638272) (lf 135256305746036) (lf 61026049810471)) (node (lf 44535388872717) (lf 8855392013067104190508) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 9371909871923351961676) (lf 16712016103) (lf 16712016103))) (node (node (lf 630797) (lf 3178833) (lf 8781532962685419290638) (lf 630797)) (node (lf 31339772698647) (lf 17046683715) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704818709) (lf 8855401021365870575662) (lf 5704818709) (lf 5704818709)) (node (lf 140203907735783) (lf 1130485978969063432) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 3383707) (lf 7305793441184017317910) (lf 14429708439)) (node (lf 2056363) (lf 7527055295275178770462) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 105565330604086) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 10403102742) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8412526040113556504708) (lf 900815587817930787) (lf 108862791794726) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 9298167906335885885470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 8265096213702441074752) (lf 1892547) (lf 1892547)) (node (lf 1024123) (lf 1130538762775740532) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 114358605185036) (lf 13221798021)) (node (lf 131403384938639) (lf 1117002669690388552) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 8264952088618760306734) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960523) (lf 139652204838996) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938911367) (lf 3514795) (lf 130851414065166) (lf 96217938911367)) (node (lf 135801968320663) (lf 1144030866671910996) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 7379562419573154644020) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1657386792662171728) (lf 1130484879725854732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1220745) (lf 10940039198) (lf 9002947939163911618582) (lf 1220745)) (node (lf 12685058221) (lf 9150395795362336374814) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 8855355989767643299894) (lf 794717) (lf 794717)) (node (lf 69826975162455) (lf 1130534359494672422) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1368229) (lf 954862087988478004) (lf 9076689898154307928120) (lf 1368229)) (node (lf 1646665) (lf 9150368781461153497132) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 9372026958916594040896) (lf 7852564549) (lf 7852564549)) (node (lf 1139548160517701820) (lf 90169080578056) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 7305586271203111387150) (lf 13355786375)) (node (lf 7717969971) (lf 1008918479804039244) (lf 7717969971) (lf 7717969971)) (node (lf 5436448841) (lf 8855301942174068244526) (lf 5436448841) (lf 5436448841)) (node (lf 110016382146554406048989228) (lf 8855401042256591503444) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 3309933) (lf 8560181044298291658772) (lf 10134659219)) (node (lf 12416639157) (lf 1135030259721961507) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 9298059832039456702516) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679251) (lf 747682759824424974) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671546511) (lf 783720904101576748) (lf 7305739405685070168100) (lf 10671546511)) (node (lf 175926223011896) (lf 7527172388865490616350) (lf 175926223011896) (lf 175926223011896)) (node (lf 8523620447) (lf 9150593966940080570422) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323415) (lf 1130512371275055172) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1400875) (lf 918834384642531382) (lf 114362363281476) (lf 1400875)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 136352864600136) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 108860778528776) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 6124985642184786214924) (lf 1204359)) (node (lf 11611234445) (lf 954868679756505152) (lf 129756331606096) (lf 11611234445)) (node (lf 1044949476249731208) (lf 8855355984270085161004) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 131955086458956) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3342661) (lf 8560036925811680657422) (lf 2885787659)) (node (lf 134702591025301) (lf 15033983072) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 123156980039726) (lf 5839151123) (lf 5839151123)) (node (lf 9298226494919463764140) (lf 9372026976508780085344) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3424633) (lf 8560036930209727168534) (lf 1237015)) (node (lf 1548467) (lf 7527046288075924013086) (lf 1548467) (lf 1548467)) (node (lf 1549304248956272712) (lf 8855446060660679245876) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 112434676557187076642734132) (lf 738675561106538518) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29140078338053) (lf 1080971124496269356) (lf 7305793449980110340134) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 7896161313535881281566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 8855355995265201438784) (lf 827427) (lf 827427)) (node (lf 8121032761) (lf 1130534363923857512) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 91268860657676) (lf 4630618117)) (node (lf 1360147563759878158) (lf 918844288233209928) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 100344237589254090412032012) (lf 8855446056262632734764) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 9371954907919625748556) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835717) (lf 3211609) (lf 8560181040999756775438) (lf 112711552835717)) (node (lf 65424633258007) (lf 963886881576763476) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 8855446057362144362542) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203773452463) (lf 1130512367248523272) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488019) (lf 116559171977283) (lf 9002893895968383074326) (lf 100615985488019)) (node (lf 4362575925) (lf 8855220868584682405918) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 9298023804341949300790) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 11007123492) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 56628003266567) (lf 954858789453594670) (lf 9002947947960004640806) (lf 56628003266567)) (node (lf 56630687883271) (lf 9372026940224896368670) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925283) (lf 9371900858127027437632) (lf 1925283) (lf 1925283)) (node (lf 2089211) (lf 7305541231908302716936) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 134149814779916) (lf 1543577607)) (node (lf 16174669997) (lf 13690830883) (lf 16174669997) (lf 16174669997)) (node (lf 130306155323533) (lf 7822239238048180518958) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 138552827412566) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988618) (lf 3228003) (lf 6124994653782087483412) (lf 95668115988618)) (node (lf 9076626847213796245654) (lf 1080981571400237142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667591) (lf 8265006135112823734324) (lf 7986667591) (lf 7986667591)) (node (lf 132507192107217) (lf 891797947766325260) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302683) (lf 954849988058832926) (lf 9076843001849941131286) (lf 1302683)) (node (lf 12953575607) (lf 100066161770526) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 123157516910646) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672243) (lf 16845684774) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1908903) (lf 1008905279020367907) (lf 9003056044246666379320) (lf 1908903)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 112163608428616) (lf 16443580645) (lf 16443580645)) (node (lf 1720444884832141422) (lf 7231952413996934955016) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 8781325797102559870990) (lf 11208417415)) (node (lf 16308936883) (lf 1080976073842098252) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 109962840309806) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 9298167936022699835476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161207443) (lf 3285391) (lf 127553281785876) (lf 14161207443)) (node (lf 1515703) (lf 1117024659922944112) (lf 1515703) (lf 1515703)) (node (lf 1108003719927611542) (lf 8265060178308352278580) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662547) (lf 1130531059349127182) (lf 16443662547) (lf 16443662547))) (node (node (lf 122606218043535) (lf 819749701120606252) (lf 107763145932836) (lf 122606218043535)) (node (lf 1581247) (lf 8855337962174994251806) (lf 1581247) (lf 1581247)) (node (lf 8523603999) (lf 9372026953419035902006) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968363734) (lf 13154607172) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 90068884478223274941366282) (lf 954863182198366262) (lf 134153572876356) (lf 90068884478223274941366282)) (node (lf 7047028745) (lf 7527136367765052981292) (lf 7047028745) (lf 7047028745)) (node (lf 7449927751) (lf 8855392028460266979400) (lf 7449927751) (lf 7449927751)) (node (lf 3285391) (lf 114358336749576) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 130851011411976) (lf 155653)) (node (lf 15772016811) (lf 1116992774085738550) (lf 9076734941847163109446) (lf 15772016811)) (node (lf 114912455614601) (lf 9298023798844391161900) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 9150548940839411433544) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899020807) (lf 3375425) (lf 7231862345302922264590) (lf 4899020807)) (node (lf 29140480991253) (lf 1144026463994478659) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 9371846805035894243374) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057823917) (lf 9298276022413756923988) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704425491) (lf 3482023) (lf 7305649325995941199894) (lf 5704425491)) (node (lf 16711622837) (lf 1144046255204073539) (lf 16711622837) (lf 16711622837)) (node (lf 8120885333) (lf 117659824472116) (lf 8120885333) (lf 8120885333)) (node (lf 9224480056519836713138) (lf 747682760227078164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958558) (lf 918841537910636588) (lf 108862657576996) (lf 15033958558)) (node (lf 614467) (lf 7822338308443889827870) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 7822320312737077985344) (lf 14967038111) (lf 14967038111)) (node (lf 9372058511608756486326) (lf 1130534361642156102) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1597579) (lf 3358995) (lf 8707529812508821061644) (lf 1597579)) (node (lf 12684992653) (lf 1008911876090257472) (lf 129757942218856) (lf 12684992653)) (node (lf 13758980235) (lf 117659287601196) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757368004680) (lf 8855392030659290234956) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476787339) (lf 3342663) (lf 7305739393590442262542) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 16644333688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 7896161322331974303790) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 9372063014101892137072) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777031044682629126) (lf 3391869) (lf 91269531746326) (lf 10256777031044682629126)) (node (lf 1564843) (lf 8855211861385427648542) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 9298239976024551850036) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 1130512368188047382) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414894044026257412) (lf 1144008874291871788) (lf 9076680881059448520742) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 9371900839435329765406) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 117660629778496) (lf 1892581) (lf 1892581)) (node (lf 136905641238713) (lf 1130534364192292972) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 8560172032700990390284) (lf 11074084997)) (node (lf 12819226791) (lf 954873077803057187) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 9298239971626505338924) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145161) (lf 9372062994310682837068) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891447050372) (lf 3490139) (lf 8560226076996030562318) (lf 918828891447050372)) (node (lf 135802505339063) (lf 1117009266760155220) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206549) (lf 9372026949020989390894) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144045712696983726) (lf 1130537656016338952) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026205551422750854) (lf 819744752982736926) (lf 8781541974282720559126) (lf 7896026205551422750854)) (node (lf 499765) (lf 7379508364282998194206) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 8855337975369133785142) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 1130511269750145062) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282355879) (lf 819754099167117364) (lf 130853024677926) (lf 12282355879)) (node (lf 118210990497927) (lf 7084333445201925619756) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 9371909865326282195008) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675216444) (lf 8707529810309797806088) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 7674512145478718750734) (lf 4764852231)) (node (lf 1974445) (lf 954875284275494988) (lf 1974445) (lf 1974445)) (node (lf 8117504253868195217548) (lf 9371765740242601426990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 139653010145376) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435924489) (lf 3260777) (lf 6789149498030877360148) (lf 5435924489)) (node (lf 66524279136309) (lf 1135024762163740739) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038389123694614) (lf 7527172400960118521908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856721) (lf 1130533258238197772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 156136825651220) (lf 1116979577060089886) (lf 134150485868566) (lf 156136825651220)) (node (lf 17114325175) (lf 7527136360068471586846) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 8265096208204882935862) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672183) (lf 1130531062167699512) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1908901) (lf 1135006073083625524) (lf 134152767569976) (lf 1908901)) (node (lf 4899528713) (lf 8264952087519248678956) (lf 4899528713) (lf 4899528713)) (node (lf 15906676901) (lf 9150503904843137646664) (lf 15906676901) (lf 15906676901)) (node (lf 1148555360443678942) (lf 8560172030501967134728) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 5534662810227242549260) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 918839888039215168) (lf 129755660517446) (lf 59926403964941)) (node (lf 128106595131529) (lf 7822320301741961707564) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 9372026963314640552008) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004103) (lf 3506497) (lf 9002749776382260445198) (lf 13490004103)) (node (lf 64325255864341) (lf 14228676692) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 8265060175009817395246) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 9150593984532266614870) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925139) (lf 3228021) (lf 8781388851895389683734) (lf 12147925139)) (node (lf 2039993) (lf 1144050653250650179) (lf 2039993) (lf 2039993)) (node (lf 6510256201) (lf 138550545711156) (lf 6510256201) (lf 6510256201)) (node (lf 68727597867093) (lf 1130517865612050452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 352291) (lf 954857689941966892) (lf 130852890460196) (lf 352291)) (node (lf 1663171) (lf 116558836432926) (lf 1663171) (lf 1663171)) (node (lf 6510321745) (lf 9150485886046581620800) (lf 6510321745) (lf 6510321745)) (node (lf 66528440393785) (lf 16845946950) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1089541) (lf 3277079) (lf 6125057699778824273932) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1135012670153392192) (lf 135255500439656) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 138550008840236) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404873) (lf 8265105227498765598796) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 106507) (lf 3342667) (lf 101164599672846) (lf 106507)) (node (lf 9002857885867424645268) (lf 16912449603) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158293) (lf 9298113871936450363438) (lf 64327135158293) (lf 64327135158293)) (node (lf 13503521126143666995246) (lf 698136016694919176) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14429642899) (lf 3506557) (lf 8560117995003019984918) (lf 14429642899)) (node (lf 1466523) (lf 6641611579735509680158) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 9372080995515052818484) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 1130534358420930582) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15369412773) (lf 810743594935025710) (lf 8707755006783841157158) (lf 15369412773)) (node (lf 125908377182341) (lf 9371909846634584522782) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 138551351017536) (lf 1876131) (lf 1876131)) (node (lf 1121531563521933496) (lf 16846258284) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 8560181039900245147660) (lf 13221601413)) (node (lf 16040452239) (lf 963880277192015907) (lf 16040452239) (lf 16040452239)) (node (lf 112713566560397) (lf 6715425586424339398702) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 131955623329876) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497671) (lf 3408225) (lf 127552879132686) (lf 2080497671)) (node (lf 135801968418983) (lf 1135023667417153620) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 7527091336166825705524) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913489) (lf 16845438984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237129) (lf 918823944785068062) (lf 8560226081394077073430) (lf 1237129)) (node (lf 1024061) (lf 7896017198347805163550) (lf 1024061) (lf 1024061)) (node (lf 6510321749) (lf 112162400469046) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511223) (lf 1130517866820010022) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100617059360903) (lf 918833285130903604) (lf 107764488110136) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 7895990184446622285868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852630117) (lf 9371954901322555981888) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054703836) (lf 8707538817509052563464) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 79187223900077411688054791) (lf 3391797) (lf 6124994650483552600078) (lf 79187223900077411688054791)) (node (lf 1466419) (lf 1008918473160097827) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 7822284274044454305838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 138555109113976) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 149538950184968) (lf 3195245) (lf 8560172037099036901396) (lf 149538950184968)) (node (lf 1405189058732695606) (lf 1117015860944044067) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 135804653068487) (lf 8265042163909842763828) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919587536) (lf 16845471756) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 157232243326990) (lf 1144003926154002462) (lf 7674593222366639472676) (lf 157232243326990)) (node (lf 9371810785588483047582) (lf 9150449838557864919070) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1135030266232471756) (lf 9150548930943806783542) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204310421719) (lf 1130538758749208632) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1908873) (lf 864791194952532022) (lf 108864805060676) (lf 1908873)) (node (lf 44535120437257) (lf 7379517379178834346028) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 117661166649416) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9408965512754617893054) (lf 7674737322161552801800) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 7674485122781442850828) (lf 1335429)) (node (lf 11068532865973856059404) (lf 12885450816) (lf 135253218738246) (lf 11068532865973856059404)) (node (lf 8560226109437932765320) (lf 112161729380396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 116561923440716) (lf 16577781927) (lf 16577781927))) (node (node (lf 1646729) (lf 3195205) (lf 7231871352502177021966) (lf 1646729)) (node (lf 99517816152213) (lf 14362894422) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653896) (lf 9371864819434403758126) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007368016167084) (lf 9372081014206750490710) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295408773) (lf 3252619) (lf 7231871356900223533078) (lf 14295408773)) (node (lf 417835) (lf 6420241643651337650206) (lf 417835) (lf 417835)) (node (lf 1549291054145634376) (lf 9150539922645040398388) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 68727329169461) (lf 1130538756333289492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400995) (lf 1008900885470511148) (lf 7674674288259443916838) (lf 1400995)) (node (lf 55531042086981) (lf 136350046027806) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095056) (lf 7822338327135587500096) (lf 123709958095056) (lf 123709958095056)) (node (lf 8121131113) (lf 13959651408) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 9076536751577721241612) (lf 4630585349)) (node (lf 61026049777679) (lf 918844280247222307) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 9150539918246993887276) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 8855446073854818779212) (lf 15638257865) (lf 15638257865))) (node (node (lf 5167751181) (lf 3539285) (lf 9076680867865308987406) (lf 5167751181)) (node (lf 65424767508519) (lf 17047249022) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433429) (lf 9150548926545760272430) (lf 7852433429) (lf 7852433429)) (node (lf 132507192058031) (lf 1130494775062216712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159239) (lf 3408255) (lf 7674728322658879438870) (lf 12282159239)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 7822284278442500816950) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 10067337238) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 918829992434565166) (lf 8560226090190170095654) (lf 1368103)) (node (lf 8412670170696942895236) (lf 9371954882630858309662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 8855392024062220468288) (lf 1892515) (lf 1892515)) (node (lf 1040507) (lf 16375832692) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 127552744914956) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 1135017065582231619) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 7379517380278345973806) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 123159664394326) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3539297) (lf 134149948997646) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 1008923977362178134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 7527136372163099492404) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 738675560435449868) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1515669) (lf 10603749406) (lf 9076734915458884042774) (lf 1515669)) (node (lf 16980091061) (lf 9297969747952281223198) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 9150503894947532996662) (lf 6241820749) (lf 6241820749)) (node (lf 69826975031351) (lf 1130537658029604902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11208532105) (lf 954862082686738484) (lf 108863999754296) (lf 11208532105)) (node (lf 44535120453701) (lf 9297942734051098345516) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 9298276011418640646208) (lf 7852564517) (lf 7852564517)) (node (lf 9335178535360133824700) (lf 7305658325498614562824) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 7674521152677973508110) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 1080976068271767587) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192781) (lf 9298023799943902789678) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824868412175078228012) (lf 9298122900026426048596) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013707411) (lf 3162479) (lf 108861583835156) (lf 12013707411)) (node (lf 12416639157) (lf 1135030262339436640) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 9371846808334429126708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7718199347) (lf 1130494775464869902) (lf 7718199347) (lf 7718199347))) (node (node (lf 14966579351) (lf 878297596391964716) (lf 101166076067876) (lf 14966579351)) (node (lf 175926223011896) (lf 109961766567966) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510338079) (lf 9298167919530025418806) (lf 6510338079) (lf 6510338079)) (node (lf 140204310323383) (lf 1130531062973005892) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3154485291) (lf 12215148598) (lf 127556503011396) (lf 3154485291)) (node (lf 7047094345) (lf 9150404810258172526636) (lf 7047094345) (lf 7047094345)) (node (lf 7047274567) (lf 138551887888456) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 8560226073697495678984) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 6789068428839538032652) (lf 1335431)) (node (lf 15906218155) (lf 963875884313002048) (lf 130855843250256) (lf 15906218155)) (node (lf 1663051) (lf 9150503889449974857772) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 136353133035596) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033271307) (lf 3162439) (lf 8707610878401625505806) (lf 5033271307)) (node (lf 134702859460773) (lf 16107462768) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 131953073193006) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 9298276029010826690656) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47830836371475) (lf 3449251) (lf 8707610882799672016918) (lf 47830836371475)) (node (lf 1548459) (lf 94568603549726) (lf 1548459) (lf 1548459)) (node (lf 1549304248956256328) (lf 9150593965840568942644) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 139104933028083) (lf 747682760361295894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 55528894341157) (lf 1116987276527599660) (lf 7674728331454972461094) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 8265096195010743402526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 9150503900445091135552) (lf 942183) (lf 942183)) (node (lf 13872496543863466164280) (lf 1130537662458789992) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 7674674273965792755724) (lf 2483200005)) (node (lf 1360147563759845390) (lf 13422362659) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 100344827885064449117683724) (lf 9150593961442522431532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016101) (lf 9150666036628746534988) (lf 16712016101) (lf 16712016101))) (node (node (lf 94567463469188) (lf 3277145) (lf 8707754993589701623822) (lf 94567463469188)) (node (lf 65424633159703) (lf 1008922875703066708) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 9150593962542034059310) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788374758) (lf 936833943771676680) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118208171532435) (lf 136350381572163) (lf 107762206408726) (lf 118208171532435)) (node (lf 4362575917) (lf 9150368773764572102686) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 9371810780636921724982) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 11006861348) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10846928735012479320070) (lf 1008913530592428078) (lf 9076734924254977064998) (lf 10846928735012479320070)) (node (lf 12027736550504451858498) (lf 9298275992726942973982) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990851) (lf 8265105220901695832128) (lf 1990851) (lf 1990851)) (node (lf 2056435) (lf 7674476113383164837896) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 6051198666989325418510) (lf 2617319431)) (node (lf 1581231) (lf 13691543628) (lf 1581231) (lf 1581231)) (node (lf 130306960629957) (lf 7896026214343152943150) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 139652339056726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95668115988614) (lf 3309923) (lf 7674521155976508391444) (lf 95668115988614)) (node (lf 9076653869361651826838) (lf 1117010366271782998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839052823) (lf 8855301945472603127860) (lf 5839052823) (lf 5839052823)) (node (lf 16175194349) (lf 1130512367516958732) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269907) (lf 963859941058854942) (lf 127553416003606) (lf 1269907)) (node (lf 12953575583) (lf 7822239229252087496734) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 131953610063926) (lf 761933) (lf 761933)) (node (lf 136905775538391) (lf 882806692436803640) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12416508041) (lf 1008905283517022260) (lf 9076843020541638803512) (lf 12416508041)) (node (lf 5436416071) (lf 7379508371979579588652) (lf 5436416071) (lf 5436416071)) (node (lf 15638241477) (lf 7822338331533634011208) (lf 15638241477) (lf 15638241477)) (node (lf 1720444884832141406) (lf 7674674271766769500168) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 9076473702282449567758) (lf 13355901063)) (node (lf 12282388627) (lf 1117004870861127756) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 7822320302841473335342) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639725) (lf 9371954912317672259668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161436819) (lf 3309935) (lf 134150351650836) (lf 14161436819)) (node (lf 16711622839) (lf 1135039058432458864) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553853078) (lf 8855355988668131672116) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662515) (lf 1130538755930636302) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 864785697394393132) (lf 7674737337554715590692) (lf 8191210140077751713934)) (node (lf 1581245) (lf 9150485867354883948574) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 9298276005921082507318) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968363702) (lf 13154345028) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11745468587) (lf 963870386754863158) (lf 135253084520516) (lf 11745468587)) (node (lf 114912455614661) (lf 105564659515436) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 9150539933640156676168) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 8707908112678497615880) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 134149546344456) (lf 155655)) (node (lf 15771984011) (lf 1135007172595253302) (lf 114362497499206) (lf 15771984011)) (node (lf 128106595147913) (lf 9371810775139363586092) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 9298122893429356281928) (lf 16577798375) (lf 16577798375))) (node (node (lf 4899020805) (lf 3408193) (lf 7305649321597894688782) (lf 4899020805)) (node (lf 64324987412501) (lf 1144026468625399884) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178579145) (lf 112161863598126) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091597) (lf 9372062998708729348180) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3556941829) (lf 3506545) (lf 7674584207470803320854) (lf 3556941829)) (node (lf 16711622837) (lf 1135043456478969976) (lf 16711622837) (lf 16711622837)) (node (lf 6510272585) (lf 123157382692916) (lf 6510272585) (lf 6510272585)) (node (lf 2007157) (lf 1130494775867523092) (lf 2007157) (lf 2007157))) (node (node (lf 1335331) (lf 11544059948) (lf 114360215797796) (lf 1335331)) (node (lf 680003) (lf 7896125284738862252062) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 7896107289032050409536) (lf 17114587295) (lf 17114587295)) (node (lf 2039929) (lf 1130538759688732742) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3195157) (lf 8781316788803793485836) (lf 1335443)) (node (lf 15906349229) (lf 1008913531800387648) (lf 130857453863016) (lf 15906349229)) (node (lf 15772246155) (lf 123156845821996) (lf 15772246155) (lf 15772246155)) (node (lf 13282196226605860044872) (lf 9150539935839179931724) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13624270987) (lf 3162443) (lf 7674674275065304383502) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 16643981379) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 8265096203806836424750) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438324271) (lf 9372081028500401651824) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777044238822162438) (lf 3416479) (lf 7231952421693516349462) (lf 10256777044238822162438)) (node (lf 1564827) (lf 9150359766565317345310) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 9372026952319524274228) (lf 1007711) (lf 1007711)) (node (lf 134706483601589) (lf 936833944711200790) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12148121765) (lf 1144008871808360492) (lf 107763280150566) (lf 12148121765)) (node (lf 117111478853765) (lf 8265105202209998159902) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 123158187999296) (lf 1925349) (lf 1925349)) (node (lf 136905708437736) (lf 1130537662727225452) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 9002893890470824935436) (lf 13221568645)) (node (lf 11745419407) (lf 954873083104755784) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323595) (lf 9372026947921477763116) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712016073) (lf 9372081008709192351820) (lf 16712016073) (lf 16712016073))) (node (node (lf 112161729912964) (lf 3539291) (lf 8781587005880947834894) (lf 112161729912964)) (node (lf 101717107859607) (lf 1117009268907638868) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 9372080992216517935150) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 1130538755527983112) (lf 1974385) (lf 1974385))) (node (node (lf 1237141) (lf 864780749256523806) (lf 9002902903167637831702) (lf 1237141)) (node (lf 8389107765) (lf 7527082316872943042590) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 9150485880549023481910) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 891803996086911014) (lf 2023543) (lf 2023543))) (node (node (lf 11745419399) (lf 864790095440904244) (lf 134151559610406) (lf 11745419399)) (node (lf 127008023044231) (lf 7527055302971760164908) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 8855446067257749012544) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050138345532) (lf 81372987424776) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617434119) (lf 3408175) (lf 8559955861018387841038) (lf 2617434119)) (node (lf 16174817453) (lf 963882476215304227) (lf 16174817453) (lf 16174817453)) (node (lf 8707800064226900869260) (lf 7379562416274619760686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930661) (lf 136355548954736) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 149534520999944) (lf 3309929) (lf 7674593213570546450452) (lf 149534520999944)) (node (lf 66524816023607) (lf 1144031966183538774) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 109963242962996) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177961) (lf 1130537656284774412) (lf 16175177961) (lf 16175177961))) (node (node (lf 156136825651212) (lf 1134996726899245086) (lf 135249997512726) (lf 156136825651212)) (node (lf 12819226783) (lf 105563719991326) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 8855392018564662329398) (lf 14832804045) (lf 14832804045)) (node (lf 136905775440087) (lf 1130533261190987832) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15637717129) (lf 1135006070465912884) (lf 7674737355146901635140) (lf 15637717129)) (node (lf 57729259986953) (lf 9150395803058917769260) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 9298077857433082495048) (lf 16443547845) (lf 16443547845)) (node (lf 1148555360443678910) (lf 8707745983091911983112) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 6051171644292049518604) (lf 1106053)) (node (lf 59926403915789) (lf 918839882200670272) (lf 130855172161606) (lf 59926403915789)) (node (lf 128107132035209) (lf 7896107278036934131756) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 9298276015816687157320) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004103) (lf 3522881) (lf 9076536752677232869390) (lf 13490004103)) (node (lf 64324987297813) (lf 14362001443) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 8855355985369596788782) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127590573) (lf 9298167937122211463254) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408787) (lf 3277173) (lf 9076536757075279380502) (lf 14295408787)) (node (lf 499763) (lf 1144052854756982908) (lf 499763) (lf 499763)) (node (lf 8120967253) (lf 139650057355316) (lf 8120967253) (lf 8120967253)) (node (lf 68727597867061) (lf 1130531059751780372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 417827) (lf 954857684640227372) (lf 134151425392676) (lf 417827)) (node (lf 1728707) (lf 117658348077086) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 9298059838636526469184) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8121147497) (lf 1130531063778312272) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 872488965) (lf 3375389) (lf 6789140486433576091660) (lf 872488965)) (node (lf 1433647) (lf 1135012667535679552) (lf 135255768875116) (lf 1433647)) (node (lf 59928551710733) (lf 139649520484396) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145191) (lf 8855401037858544992332) (lf 16175145191) (lf 16175145191))) (node (node (lf 106501) (lf 3391821) (lf 7305793436785970806798) (lf 106501)) (node (lf 1499191) (lf 16913031292) (lf 1499191) (lf 1499191)) (node (lf 6241820741) (lf 9371900848231422787630) (lf 6241820741) (lf 6241820741)) (node (lf 140203907735787) (lf 1130481580922486792) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546503) (lf 3539325) (lf 9076626829067826954262) (lf 10671546503)) (node (lf 2056371) (lf 6715398556030482104350) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 7379562420672666271798) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 1130537656955863062) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99517413499013) (lf 819750800632234030) (lf 8781541983078813581350) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 8855446048566051340318) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 139650862661696) (lf 1925351) (lf 1925351)) (node (lf 136905708339384) (lf 1130538762373087342) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 108861046964236) (lf 11074183301)) (node (lf 96218744414351) (lf 963880284506996808) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 7379508373079091216430) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 136353669906516) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154370575) (lf 3473761) (lf 129751902421006) (lf 3154370575)) (node (lf 135801968418967) (lf 1144030864524427348) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 100067638165556) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129722695761) (lf 698136016963354636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1515671) (lf 918821190502998046) (lf 8707800033984021921814) (lf 1515671)) (node (lf 12953559221) (lf 8264952079822667284510) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 7822338321638029361206) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260759) (lf 1130531060959739942) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005875364007) (lf 12080930868) (lf 7674737348549831868472) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 8264925065921484406828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 9150666030031676768320) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703804) (lf 82472499068936) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 6789077437138304417806) (lf 9597689991)) (node (lf 3691421747) (lf 1008918477656555596) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 7896071250339426730030) (lf 1712209) (lf 1712209)) (node (lf 68726792429645) (lf 139654620758136) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1543675923) (lf 3244397) (lf 107762072190996) (lf 1543675923)) (node (lf 1405189058732695604) (lf 1117015860944044099) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 122609976533143) (lf 8855337974269622157364) (lf 122609976533143) (lf 122609976533143)) (node (lf 1990771) (lf 1130484879860072462) (lf 1990771) (lf 1990771))) (node (node (lf 157236471259158) (lf 1144021518340046878) (lf 8560036937906308562980) (lf 157236471259158)) (node (lf 1581121) (lf 9298023791147809767454) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 9371909859828724056118) (lf 1826911) (lf 1826911)) (node (lf 140204310421687) (lf 12349038648) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637880969) (lf 900819991971561526) (lf 8560226106682844512324) (lf 15637880969)) (node (lf 7047028805) (lf 100067101294636) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 123158724870216) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 8560181037701221892104) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 8559928838321111941132) (lf 1597573)) (node (lf 11068532865973856010252) (lf 13087801408) (lf 8707908152260916215888) (lf 11068532865973856010252)) (node (lf 1044945627757707400) (lf 7896125292435443646508) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 117661435084876) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3260741) (lf 7305658328797149446158) (lf 1138699)) (node (lf 134702322573477) (lf 15033720928) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 116559910174766) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 9150666047623862812768) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670933) (lf 3277175) (lf 7305658333195195957270) (lf 14295670933)) (node (lf 1414197357230571562) (lf 7084324430306089467934) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1549304248956272724) (lf 9371900851529957670964) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 112434676557187077582258228) (lf 9933119508) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1466531) (lf 1008913530458210348) (lf 9002839861568947552294) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 138549069316126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 7896125303430559924288) (lf 843877) (lf 843877)) (node (lf 66528306077753) (lf 16846028880) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 90169349013516) (lf 1409392645)) (node (lf 1360112928808026126) (lf 918844286085726280) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 59928551661581) (lf 8265105209906579554348) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 9150593979034708475980) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5167751181) (lf 3408215) (lf 107761669537806) (lf 5167751181)) (node (lf 65424767508503) (lf 963886879429279828) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 9298122879135705120814) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 1130504670667014152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 3506559) (lf 8560172038198548529174) (lf 14429642887)) (node (lf 9224227824150015983770) (lf 7822203200455068467230) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 8265006136212335362102) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 16845553686) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30239724199943) (lf 11678277678) (lf 8707800042780114944038) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 9150666011339979096094) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 9150539929242110165056) (lf 1990891) (lf 1990891)) (node (lf 1007731) (lf 16846323828) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1105927) (lf 3309863) (lf 129751768203276) (lf 1105927)) (node (lf 1433773) (lf 1135017070347386952) (lf 1433773) (lf 1433773)) (node (lf 130306960662733) (lf 7527091332868290822190) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 131955757547606) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 3162467) (lf 135249460641806) (lf 86871016292486)) (node (lf 9076653869361651925158) (lf 1080981569252753494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986667603) (lf 105565196386356) (lf 7986667603) (lf 7986667603)) (node (lf 1657386792527921232) (lf 1130494775330652172) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1515657) (lf 13087522846) (lf 114359276273686) (lf 1515657)) (node (lf 16980091053) (lf 9371756724247253647390) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 116560447045686) (lf 8389369941) (lf 8389369941)) (node (lf 113039213253971786519593046) (lf 1130538757541249062) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1515687) (lf 963869287243235380) (lf 8560226100085774745656) (lf 1515687)) (node (lf 4899528773) (lf 9371729710346070769708) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 9372062987713613070400) (lf 6778560549) (lf 6778560549)) (node (lf 2089087) (lf 8707610875103090622472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3178809) (lf 8559964868217642598414) (lf 11208351879)) (node (lf 12282405043) (lf 1080976071694614604) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 9371810776238875213870) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091627) (lf 8855446078252865290324) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3211631) (lf 114359142055956) (lf 14161191059)) (node (lf 136901614297269) (lf 1135030259721961539) (lf 136901614297269) (lf 136901614297269)) (node (lf 999917328870719638) (lf 112162266251316) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 111830139851395719213236274) (lf 1130512367651176462) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12819095695) (lf 810742501865848876) (lf 7305793448880598712356) (lf 12819095695)) (node (lf 21475369020) (lf 7822320294045380313118) (lf 21475369020) (lf 21475369020)) (node (lf 8523604055) (lf 9371954895824997842998) (lf 8523604055) (lf 8523604055)) (node (lf 140204310192311) (lf 1130533261996294212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3154468875) (lf 12214362166) (lf 129755526299716) (lf 3154468875)) (node (lf 5436416009) (lf 9297978762848117375020) (lf 5436416009) (lf 5436416009)) (node (lf 7047274535) (lf 139651399532616) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 8707800026287440527368) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 7231790286609372577804) (lf 1597575)) (node (lf 12684992677) (lf 963875879145463872) (lf 134154378182736) (lf 12684992677)) (node (lf 7181279307) (lf 9298077842039919706156) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820872) (lf 138552156323916) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5033287691) (lf 3211591) (lf 8781397854696597929998) (lf 5033287691)) (node (lf 134702859460757) (lf 16107044931) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309199059) (lf 136351119769646) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 9372063005305799114848) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371463) (lf 3187075) (lf 8781397859094644441110) (lf 47830836371463)) (node (lf 1548443) (lf 7822194193255813709854) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 9298167918430513791028) (lf 778333) (lf 778333)) (node (lf 136905641320661) (lf 1130494776001740822) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773132750418740527108) (lf 1135001675037114412) (lf 8560172046994641551398) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 8855392005370522796062) (lf 117111747322053) (lf 117111747322053)) (node (lf 843843) (lf 9298077853035035983936) (lf 843843) (lf 843843)) (node (lf 136905775554793) (lf 1130538761970434152) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 101164465455116) (lf 4630683653)) (node (lf 11745452199) (lf 13423108168) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947084) (lf 9298167914032467279916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 9298239989218691383372) (lf 15638241481) (lf 15638241481))) (node (node (lf 112159649513604) (lf 3342681) (lf 8781541969884674048014) (lf 112159649513604)) (node (lf 11437512781245968695334) (lf 1008922877850550356) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 134704470319253) (lf 9298167915131978907694) (lf 134704470319253) (lf 134704470319253)) (node (lf 1080995317913796782) (lf 1130531058946473992) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488007) (lf 774708756708950046) (lf 7674737329858134196246) (lf 100615985488007)) (node (lf 532541) (lf 9297942726354516951070) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 109963377180726) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 16845668388) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10847144912193109418018) (lf 1135002774548742190) (lf 114360350015526) (lf 10847144912193109418018)) (node (lf 12027736542807803314182) (lf 9372062969021915398174) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990819) (lf 8855401031261475225664) (lf 1990819) (lf 1990819)) (node (lf 2056427) (lf 76974940848136) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 6124985643284297842702) (lf 4764803079)) (node (lf 1974447) (lf 13690830915) (lf 1974447) (lf 1974447)) (node (lf 121509793800333) (lf 8264961095818015064110) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 131956428636256) (lf 1941613) (lf 1941613))) (node (node (lf 1006739465) (lf 3342691) (lf 8559964871516177481748) (lf 1006739465)) (node (lf 9076653868811560468630) (lf 1117010363385823299) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 9150449850652492824628) (lf 7986667543) (lf 7986667543)) (node (lf 132507192074449) (lf 936833944040112140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269899) (lf 963857187447791646) (lf 129752439291926) (lf 1269899)) (node (lf 17114341567) (lf 8264961087021922041886) (lf 17114341567) (lf 17114341567)) (node (lf 1024093) (lf 136351656640566) (lf 1024093) (lf 1024093)) (node (lf 136905775538359) (lf 1130511270958104632) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15637733513) (lf 1008905279020490804) (lf 127555697705016) (lf 15637733513)) (node (lf 57729796874311) (lf 7527082324569524437036) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 7896125307828606435400) (lf 15638241445) (lf 15638241445)) (node (lf 1720444884832075870) (lf 101164197019656) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 82472901722126) (lf 13356032135)) (node (lf 16308953267) (lf 1135019264605519939) (lf 16308953267) (lf 16308953267)) (node (lf 7583965257) (lf 7896107279136445759534) (lf 7583965257) (lf 7583965257)) (node (lf 130307900154029) (lf 9150666041026793046100) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 6125057705276382412822) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1135039055815114819) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 9150503893848021368884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 10403037198) (lf 16577880275) (lf 16577880275))) (node (node (lf 1581215) (lf 900814488306475052) (lf 8560181053094384680996) (lf 1581215)) (node (lf 1581241) (lf 9298059819944828796958) (lf 1581241) (lf 1581241)) (node (lf 17114603743) (lf 9372080996614564446262) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968232630) (lf 16845930564) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11611234443) (lf 963870381587324982) (lf 8560226107782356140102) (lf 11611234443)) (node (lf 128106595147973) (lf 7822284272944942678060) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 9298113886230101524552) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 127552476479496) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 135249057988616) (lf 286727)) (node (lf 8633859947400709554314) (lf 1135007169977540662) (lf 9076843028238220197958) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 7527172396562072010796) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 9150666034429723279432) (lf 15638257863) (lf 15638257863))) (node (node (lf 1188989884648439812) (lf 3440961) (lf 7674584203072756809742) (lf 1188989884648439812)) (node (lf 31339638464533) (lf 14228414548) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 7822338317239982850094) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091565) (lf 9372081013107238862932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704687637) (lf 3391859) (lf 8560027923010472411158) (lf 5704687637)) (node (lf 1581241) (lf 1135043458626453624) (lf 1581241) (lf 1581241)) (node (lf 8120967255) (lf 131953475846196) (lf 8120967255) (lf 8120967255)) (node (lf 68727329415253) (lf 828747553519894548) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 303139) (lf 11543273516) (lf 9076843009546522525732) (lf 303139)) (node (lf 1614019) (lf 9150503881753393463326) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 8265042170506912530496) (lf 1843297) (lf 1843297)) (node (lf 66528440393833) (lf 13288824902) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1597587) (lf 3277077) (lf 6051207673089068548108) (lf 1597587)) (node (lf 15906218125) (lf 1080969474624847936) (lf 9076897090125446414440) (lf 15906218125)) (node (lf 1053954476615417994) (lf 131952938975276) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282196226605860028488) (lf 9298113888429124780108) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7453250302387237781643) (lf 3244363) (lf 8560117990604973473806) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 16644595832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 8855392014166615818286) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 9372081032898448162936) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 3441021) (lf 7305739397988488773654) (lf 10671546515)) (node (lf 2056383) (lf 9297933719155262193694) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 9298276004821570879540) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 1130517865746268182) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15369347237) (lf 1144021519279570988) (lf 7674737338654227218470) (lf 15369347237)) (node (lf 125908377247941) (lf 8855401012569777553438) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 131954281152576) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933496) (lf 15838961772) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 107761535320076) (lf 10000375941)) (node (lf 16040452263) (lf 954873077803057219) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 9372062976718496792620) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 117661971955796) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3318163) (lf 9076734911060837531662) (lf 1171471)) (node (lf 135802102669479) (lf 1135023665269669972) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 7084369478396991160372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946281) (lf 10402988040) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659209) (lf 900809546275553310) (lf 9076689879462610255894) (lf 10134659209)) (node (lf 499757) (lf 98966650126366) (lf 499757) (lf 499757)) (node (lf 9224371956932425629850) (lf 9298059833138968330294) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511283) (lf 1130512369261789222) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15503581351) (lf 900818892459933748) (lf 7674728341350577111096) (lf 15503581351)) (node (lf 1035945575462789314) (lf 95669054717996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 9150593972437638709312) (lf 7047258181) (lf 7047258181)) (node (lf 114852565098911132447113276) (lf 6124994647185017716744) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 81373390077966) (lf 4764917767)) (node (lf 1974465) (lf 963882476215304259) (lf 1974465) (lf 1974465)) (node (lf 8707854109071898132620) (lf 7527136368864564609070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 138554572243056) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 149538950201356) (lf 3342697) (lf 101165002326036) (lf 149538950201356)) (node (lf 66524816023605) (lf 1080987066810892384) (lf 66524816023605) (lf 66524816023605)) (node (lf 118211661586583) (lf 7822320306140008218676) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177937) (lf 1130538755796418572) (lf 16175177937) (lf 16175177937))) (node (node (lf 1279072875734794252) (lf 1134993975838007326) (lf 6789149506826970382372) (lf 1279072875734794252)) (node (lf 17114325167) (lf 7822284265248361283614) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 9298113876334496874550) (lf 16980353237) (lf 16980353237)) (node (lf 136905775440055) (lf 1130534360702631992) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1515657) (lf 1144013272338382900) (lf 8560181070686570725444) (lf 1515657)) (node (lf 5436416069) (lf 9297969755648862617644) (lf 5436416069) (lf 5436416069)) (node (lf 16443547813) (lf 9371864833728054919240) (lf 16443547813) (lf 16443547813)) (node (lf 1148555360443547838) (lf 9002893888271801679880) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3490055) (lf 7231763265011608305676) (lf 1138821)) (node (lf 11068316684945203691532) (lf 12885426211) (lf 9076897071433748742214) (lf 11068316684945203691532)) (node (lf 1044949476249747652) (lf 9150485875051465343020) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 9372062992111659581512) (lf 16040911015) (lf 16040911015))) (node (node (lf 1122437) (lf 3547567) (lf 90169483231246) (lf 1122437)) (node (lf 93091568025198314593337380) (lf 14362632278) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430988) (lf 9150503890549486485550) (lf 131956429430988) (lf 131956429430988)) (node (lf 130307497500845) (lf 9371954913417183887446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283283) (lf 3342709) (lf 90170020102166) (lf 117110136283283)) (node (lf 499755) (lf 1144052852273938499) (lf 499755) (lf 499755)) (node (lf 8120868937) (lf 8265096207105371308084) (lf 8120868937) (lf 8120868937)) (node (lf 66528305913909) (lf 1130533258775068692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351843) (lf 954870334929666092) (lf 7231952430489609371686) (lf 1351843)) (node (lf 1613893) (lf 123155906297886) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 9371846814931498893376) (lf 15101321425) (lf 15101321425)) (node (lf 66528440295481) (lf 1130533262801600592) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 7231862344203410636812) (lf 1409359877)) (node (lf 25841409253391) (lf 1144019869408149568) (lf 134156391448686) (lf 25841409253391)) (node (lf 59928820162629) (lf 8265096202707324796972) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 9298122895628379537484) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 368653) (lf 3457357) (lf 8560172033800502018062) (lf 368653)) (node (lf 31339772796967) (lf 17046986878) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 8265105211006091182126) (lf 7852433477) (lf 7852433477)) (node (lf 132507192090799) (lf 1130484879457419272) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282224791) (lf 3359103) (lf 101165136543766) (lf 12282224791)) (node (lf 1400987) (lf 7379481342685233922078) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 7527136373262611120182) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 1130538756467507222) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125906229502117) (lf 864786796906020910) (lf 9076689888258703278118) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 9150593953745941037086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 7896161332227578953792) (lf 1990887) (lf 1990887)) (node (lf 136905574121656) (lf 16846274670) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 8560226075896518934540) (lf 13221666949)) (node (lf 131403384971407) (lf 1008916278633300040) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 98967723868206) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742763) (lf 138552693194836) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938911371) (lf 3490145) (lf 9076870019049658892302) (lf 96217938911371)) (node (lf 135802505322663) (lf 1144030862041055299) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 8264961099116549947444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 698139315498287116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416376969) (lf 918841536971112478) (lf 8781587010278994346006) (lf 12416376969)) (node (lf 16980123837) (lf 8855247890182446678046) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 8265060179407863906358) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260727) (lf 1130533259983028262) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8486322024707295297670) (lf 12080144436) (lf 8560181064089500958776) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 8855220876281263800364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 9298239982621621616704) (lf 7315693605) (lf 7315693605)) (node (lf 1139548161054572732) (lf 8707601867903835865096) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 7231799294908138962958) (lf 10134560903)) (node (lf 3691405331) (lf 1008918473160097859) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 8265006131814288850990) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792233005) (lf 139654889193596) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10109185075051545919507) (lf 3260781) (lf 7674737328758622568468) (lf 10109185075051545919507)) (node (lf 106115288719541) (lf 1117015865977405536) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 9150485879449511854132) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986913395) (lf 738668412469018638) (lf 7986913395) (lf 7986913395))) (node (node (lf 157236471259150) (lf 783720896249823267) (lf 91270471270436) (lf 157236471259150)) (node (lf 175926223011896) (lf 9371810767442782191646) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510338135) (lf 8855446061760190873654) (lf 6510338135) (lf 6510338135)) (node (lf 135805995245751) (lf 16845832248) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1044936279761125512) (lf 918834390481076278) (lf 9002947964452679057476) (lf 1044936279761125512)) (node (lf 4899512329) (lf 7822239236948668891180) (lf 4899512329) (lf 4899512329)) (node (lf 7449944167) (lf 131954818023496) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 9002902895471056437256) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 78074720927756) (lf 1138823)) (node (lf 11611234469) (lf 954868685058244672) (lf 127557308317776) (lf 11611234469)) (node (lf 1044949476249747592) (lf 8265060173910305767468) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266164902) (lf 123158993305676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3293509) (lf 7674593210272011567118) (lf 1006739467)) (node (lf 134702322573461) (lf 15033172035) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 117659421818926) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 9298240000213807661152) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087049461892) (lf 3342711) (lf 7674593214670058078230) (lf 954862087049461892)) (node (lf 1564861) (lf 7379472335485979164702) (lf 1564861) (lf 1564861)) (node (lf 1549304248285167688) (lf 8265105214304626065460) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 112434528969722038816768052) (lf 16845537300) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1351717) (lf 1080958479508570156) (lf 101166210285606) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 139648580960286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 8265060184905422045248) (lf 942181) (lf 942181)) (node (lf 8121131065) (lf 1130533264412213352) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 7674593209172499939340) (lf 2483134469)) (node (lf 1360147563759878182) (lf 918844280247222339) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 100344827939109294114947140) (lf 8855401020266358947884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 9298167931624653324364) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552835723) (lf 3178841) (lf 7674737325460087685134) (lf 112711552835723)) (node (lf 30239992635415) (lf 963886874261880899) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 9371909855430677545006) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773485231) (lf 1130511267736879112) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429905047) (lf 3539327) (lf 8781532967083465801750) (lf 14429905047)) (node (lf 1548349) (lf 7895990176750040891422) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 9150449851752004452406) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 747687708499165220) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 56628540203047) (lf 11677491246) (lf 8781587019075087368230) (lf 56628540203047)) (node (lf 1630279) (lf 9298239963929923944478) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 9298113881832055013440) (lf 1925315) (lf 1925315)) (node (lf 2072827) (lf 16846340214) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 130851279847436) (lf 1006706695)) (node (lf 12953444525) (lf 1144024264971190339) (lf 12953444525) (lf 12953444525)) (node (lf 121510062301325) (lf 100067235512366) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 136353804124246) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 3195235) (lf 6051207677487115059220) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 1080981565829988419) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151127) (lf 7822284277342989189172) (lf 5839151127) (lf 5839151127)) (node (lf 132507192107241) (lf 828747552983023628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101165137297544) (lf 954852741804097566) (lf 8707908120375079010326) (lf 101165137297544)) (node (lf 1135012671898681516) (lf 7084369466302363254814) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761941) (lf 117659958689846) (lf 761941) (lf 761941)) (node (lf 113038991888536552793096246) (lf 11141341222) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1368201) (lf 963869282075697204) (lf 114361557975096) (lf 1368201)) (node (lf 57729259987013) (lf 6715425585324827770924) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 9372081002112122585152) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529118) (lf 91268592222216) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355835527) (lf 3211577) (lf 8707538820807587446798) (lf 13355835527)) (node (lf 12148170899) (lf 1080976068271767619) (lf 12148170899) (lf 12148170899)) (node (lf 7583965261) (lf 7527172397661583638574) (lf 7583965261) (lf 7583965261)) (node (lf 132507057873101) (lf 9150593983432754987092) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 3244399) (lf 8707908119275567382548) (lf 12013723795)) (node (lf 136902151184567) (lf 1135030264486920288) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553951382) (lf 7822338320538517733428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896691) (lf 936833944174329870) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966579343) (lf 810742495423397932) (lf 8560172045895129923620) (lf 14966579343)) (node (lf 21475369016) (lf 7896107270340352737310) (lf 21475369016) (lf 21475369016)) (node (lf 6376054815) (lf 9150666024534118629430) (lf 6376054815) (lf 6376054815)) (node (lf 135805189939383) (lf 1130538759554515012) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7181033515) (lf 954863187500105782) (lf 130855037943876) (lf 7181033515)) (node (lf 57729796874249) (lf 7379562415175108132908) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 7896161336625625464904) (lf 7986864231) (lf 7986864231)) (node (lf 3260675) (lf 9002947931467330224136) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 7674512144379207122956) (lf 1204363)) (node (lf 11611185293) (lf 1008911876090232867) (lf 135253889826896) (lf 11611185293)) (node (lf 12175328511995280900106) (lf 9371864818334892130348) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13282196226605860044900) (lf 139651667968076) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9597722763) (lf 3260743) (lf 9076545759876487626766) (lf 9597722763)) (node (lf 134702322458773) (lf 16107724912) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 138550143057966) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574827) (lf 9372081019704308629600) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47832447049751) (lf 3219847) (lf 9002758787979561713686) (lf 47832447049751)) (node (lf 2056381) (lf 7895981169550786134046) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 9371954894725486215220) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 1130504671606538262) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10773348923200854310916) (lf 1135001672419401772) (lf 8707745999584586399782) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 9150539910550412492830) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 9371864829330008408128) (lf 942147) (lf 942147)) (node (lf 136905775554745) (lf 15570526312) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 7305793435686459179020) (lf 4630814725)) (node (lf 11745452175) (lf 13422362691) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939107644646129676) (lf 9371954890327439704108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803273) (lf 9372026965513663807564) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891447050372) (lf 3359067) (lf 9076689875064563744782) (lf 918828891447050372)) (node (lf 11437512781245968695318) (lf 1080980466318344259) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 134705007206597) (lf 9371954891426951331886) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788374702) (lf 1130533257969762312) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118208171532423) (lf 810737553727979550) (lf 8560181045397803286550) (lf 118208171532423)) (node (lf 8389140541) (lf 9371729702649489375262) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 7896107283534492270646) (lf 2056403) (lf 2056403)) (node (lf 9150688575524852891828) (lf 828753601303609382) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10847144907794593103878) (lf 1144009973803499566) (lf 8707908129171172032550) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 9372080983420424912926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 9150548936441364922432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072701) (lf 6124958618387998687240) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 7231790287708884205582) (lf 1543626759)) (node (lf 16174817455) (lf 13691805772) (lf 16174817455) (lf 16174817455)) (node (lf 130305886822541) (lf 8855256906177794457646) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930667) (lf 136354475212896) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5435940877) (lf 3178857) (lf 82473304375316) (lf 5435940877)) (node (lf 1515577) (lf 1117010368419266646) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 9298023803242437673012) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175194345) (lf 1044920335097200652) (lf 16175194345) (lf 16175194345))) (node (node (lf 156134677839884) (lf 1080953531370700830) (lf 130851950936086) (lf 156134677839884)) (node (lf 12819292335) (lf 9297978755151535980574) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 138550679928886) (lf 15101305045) (lf 15101305045)) (node (lf 140204444672231) (lf 1130512370469748792) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1515685) (lf 1008913530995081268) (lf 130854232637496) (lf 1515685)) (node (lf 44535120453641) (lf 98967589650476) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 8265060189303468556360) (lf 16443613413) (lf 16443613413)) (node (lf 140204310388959) (lf 7305793433487435923464) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 6125057700878335901710) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1135019269370642508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096337) (lf 8855337970971087274030) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091621) (lf 9298239993616737894484) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220629) (lf 3408241) (lf 6789140491931134230550) (lf 1220629)) (node (lf 12953526453) (lf 1135039060579942512) (lf 12953526453) (lf 12953526453)) (node (lf 6510272597) (lf 9371864822732938641460) (lf 6510272597) (lf 6510272597)) (node (lf 16577880243) (lf 16845488142) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843359) (lf 900827139401121836) (lf 8707755005684329529380) (lf 1843359)) (node (lf 565315) (lf 9371846796239801221150) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 7527172407557188288576) (lf 15101321375) (lf 15101321375)) (node (lf 9150697582724241866934) (lf 1130531063107223622) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15772000427) (lf 1008906383028650038) (lf 8781587036667273412678) (lf 15772000427)) (node (lf 110514274869385) (lf 8265006130714777223212) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 9371900862525073948744) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 9003074032256896827400) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p36349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ce31181a12616238246ac3fb25f51fbe2f4805107611aa62fb8009000e170c363864b0c46237c3f788d511e616843a786a8912f231c44b47fda14e0ab4071805900b6017402a87fd21b244f49669116a1b3038c041805b00ba01540a2814d21b2469c8e68191039e183c30481d123fe4bb48fe50d981c6020c02d805700aa4b3484b90e5232605c4069801f0286134c27892b08ffb429c156808300b2016c02e805525f21ff488a8191039e184c307860903a207548a39143227e440c98491268ffb0ab485392f900b2016c02b8055259a41ac06b80a5003e003c06c817f02fa4bd488c838f015202043fe81532222447c88e860d0dc21af4134848f0ca607bc23481a50aca045a3fec055055a4b3402c805b25ea44642e3808301020024003800102ae43642588399112e1ff442580af033e077c87e52f9828a053497c92c725f9433e25890ce904b04244128516a617247c42253098f1e2132976c79925da213425890e0a5fb020c02d805d00ae015484a9061214606440e784b10c1e182485e92ed21714be602a92cd0712020c02d805700aa002400092f5258e417484890990962171c3cc92ed07324274449860d0fe60f3c45c84d30a2d4b1e0b880d8a23f020c02c805b0f324bb4963884d095e10d487e911f2236063c02685e304420a7c0d852f588024bce30392fa909b17bc2e3800700024b1c31180b311ce067c400c8011099029e0ae80a68487427425892ec847b090c11e8334912b1754143889507314bb600480010b8e17bc3cc92f2a14f4be497690a702fe4c22976c0e30106016402d805d00ae4c0c0a2814d25da4bd485b8245234d4bd602a800900020e241e492fb09e217b430a860721ca46ec8d984b10f1a171c979c62325520e62976c38f01c6020c02d808100aa1064208860707120f3c26984f103b243948c992b1a37612c43c890cf81624ac2853d0a700ae016483e805900b6091489150a7a5f205140a693090b22163c853825d0919429e1c7805b00ba015c04090a7082a433c0ec9094a19f016c02e82452361429e1c782ad00b6015c04080550712100498590a702864bf41e7801f02b603e477985ad084e151a853c05500b60ab4985808300ae13c48539099213e02c497450a78106015c832c0b1048e433c97a90a725e64192867d2e9219e4bb4854530ba54e091406a9301003e050c2738f590a8d4c2612e848ea60f23e445d5301814a035297fc28b1a254be61c780e300b2016c02e80570102015497c92ff260605c40989301216e4c161c483c8a60741cc1229116a60305c409892fd212d4bfe0bf92ff04ba124297fc429071e016402d808100aa4bfc891836502b209140bd858325f94bfe1c7808300b6017402b808100aa05c4098814d25fa4254848838908020f3c84c85ed0f324aaa97ec1c703b24b4c20a52f9815e4be297dc38907954be607180a925ee15841c7808300b6017402b808100aa4be4231838b0846035485b90970c2a0f2c0ec8418a5f3120c12a8c08a5ef096c0c152e387124b8a97ac24503a2076484452f3850e4ae2978c2950bce1bec3a052ef8ae6309296ec01f028520e696e8838901b203441c52ed8f324b1a975c6530d754ba63c685f125554b9e122906ea5cb1ee40e7860f0c261faa971c61507954b860c881cea5bf09545fd52dd9262232296dc10d022600a296cc5b50e754b5e2b284c8a5ab1844969c389079d4b4695d858ca59f0e2430a83cea59b064430a81cea597224c48f8876a59315842418462a58f17bc955489582122254413c8f9104d23b648988eca58b1bdc39c48318ac2118a412c83110494b0e2b1835325831edc3e852bf923e224a95ed2831195217e492885e901b2034464858ca577248c46552b98012001c00085d5072e068495bc897118e212a95ac56908d14ace3228418a563002400083950a2e4abe4498831923e22e2417c86d123620c2401c803105e058a956c6450f591f963dc87e4a557002400085c7072e188c954c893123e2382953c15902ba0352952c70d068a1f0a47ec8fd0da14a8e436891b124d4a863028646a53f168c3bd529d8b5e16d435d529b8b46169435d5299906a24aa497c60b0ef523f6497893111f924063688807900e240293cc34724f14a5e9268920a52b248c944c34325114a4e16e92918652094a947c193032a0cd2946c4230a8d4a2e3db83550d221f4a936c7b124d94a263d8855d0e1a1f0a943c807103e039a942c885250724944174821a4e20dc2404c80910414a06442886b924a21aa93fc38b071a151a93ec0ff0e0a132a93dc669042549e62ae86690f8949de13a927583f60d4419a52738aba058a938c923110949be13682bea4db15743e1526b8bca0eca934c8430d83247442746bf8d7e16b436040d981b2005c06d526791060dc2932c937111b0dc4405c80b1119498e3f788d50b41218e4988862a4c3126c265525f835207ba92ec6d10f8a23fc491c9251245496e03680d4a4b30dd492bc16f24ab220c929c931107149460b7924f926a20fe468883ea49b24c4497524b91be247446a524986ea491e49789311105491619e8375015e222c0b28835901220d2921c0af02ca4906073923f905e249440e523d8b6e16d42d284b9094a00441da523b815e02c460d52398aa20cf40b152378ae605b291ac42108c148ce73284731c35) (ReplayFast.packedGroup 6 0x10d48c7910884930b5c27b82750936045a121c00500b2015c122824303b2075483a879920d9090e12281c3000a020c02c805711aa07640e89075109a41a2002c0e300b6017402b8055000a092485b8243234d0926002805b00ba09248d844b9897212fc2a342c58b0e060a124c00500ba015c02a819104921bb485e82470c1e07640e790b9058a0b4485190bf0be21e3c02e805703b242e41e48083000e00040e881d5210a428c2e4862311c2238c3f987f9108a21e40cf82eb041208341b682690dce42ea376c00520c2092602a824382e2091406d4009803e0352002c7fd0712038c041805b00ae01540048005000205140a68243212e43948c982490f221e648dd91b309e218441e683fd03c6466c8b584b1112909260a6814521ca1bb412448258aca119a124c17123260e2402a92c7079e0354124824b0b4616cc3088607001e007c8db91b30286467416a916b04ea09540d846ed829a464c0a290e509a6433c8cd84e709da134c0b88f4b1e920e2402a92c701aa4c0411f824b001e00842a391b7104a426c8da865b223e0e248ce905f22d61bb42f485bf07820eca121c14d0ffa016c02b805520e2424412187910f32427c84c84f11de1090e3fe805700b641c40a69091028a41748438242a12b1cc43d54ef18712100430383cc8487015c02d8ef11de60e24041805525ea450c1e790992126183412150878ffa015c02d9071028a41747788ef30106015426990cf2286424a838c14d0ffa016c040805502e24b1c06a9301254e0924007801f004241c497a838903de096c12a9087214e0f3c84a8142a14f13b427884e70a8e3d343c68f54a0e301540b880d50042003c963824925ea05343fe83890792020c02d808103de096c12a908720e204dc1e790958b4618440d8827505a941c602a817101aa007c95392f5260205340a2814309a613b427884e70a8e41c41fd87ad1a89421e2c88182a0e33d0c8678f049e370cfc1ba47fd8ffa185478d5063a61621da82fc5ef0012001c32586c70b86168492586248ffb1ff4071808300ae01549668245048e07640e881d5214a43148619087028a467483148bb8ff222ec28b47fd8ffa417a832c20904d1417e30a8055259a3c6e1c48055026e0f3a3fec61503aa07440ec82471e361ff40418057028a015497d905f21613c6e30a838900aa3c6c1e74f458baa002400084b1050e0e6496582e89e3713c43fe805525ea3c6c09b92cc9e37020c02b8f1a8fd71ee43f54f1b83aa051483247fd848a4b1a354c36d0305115647c887887930ab4071808300b2016c02e805700aa001c00087fd08aa0f2489e9071226244541228191039e168c2d685ed0c2618240e881d5228e44fc88191270b921e3c31188e10fe621140cf8209041a46848a043c9855a016402d805700aa0f2488b930325990f261c482ad00b2016c02b805511aa444c78d906b1e3a0fec1e490a725f6168c3068611223a4484888911b0d52036c06b8177001e02948dc46a980b6016402a92f52232020c116878d0d51235602c805700aa185496688d525cd115615680e30106016c02e805700aa11547a290b7234e09140c881cf0c1e18240e881d5028a47fc8fe917b239a46748774f4588aa016c02e8057233e4254963805b00ba11548cf87fd2332016c02e8057212a092c8d6822d02e20ab4041805501aa053400f919102863d142c784ef235e1e4495891ab0d5246a4374840709214ac6228918f8dce123a7a2c2ad00aa016c02e8057212a05c406a801f028605348c8800f2602092c8d6822d070e3d1c7a28083256246a43cc92f909d2126c8d786a9231e46aa97cc5470b22113c24792ed84be060a958c387080e176c85391b98766468e24d8546a33f11543fe82ad0106017402b8055000e00040c8919f039e168c2d685ed0c26182496390ad217e42e40e881d5210a428c2e4878f0c4623843f98845033e082410690bb234311443738694a33f1154122805700ba091c85e906180ba015c0a2814d20c2428c041805d00ae07640e890b9210a467614388f3800e00042f787990b9223ca8c7c5e108a20ed222ac7fd055a038c02d805700aa1154966918f258e425a8c7c2ad259a4b1c8498ef31de2450e1fd838925f60f242d185ad09da139c85385470886109c00783b0a14f1644227848a88ab429c11687fd01c6020c02d8057028a053422a919b212e43948c98171049646dc7a58f4907120ab402a80d52602003c00f814309a613b427884e72376151c3c88825213646d4354911fa36642761fe92f2a137178422d83b4904b129c25f8825051646e222ac14d045a020c02d805708aa424c84883fb0106016c02b805525ea4bec84c860d0c221e6484e909f0d52426c888c45121b31b9c2464455829a08b41c482ad00aa05c412580d526024bd4953800f003e050c27684f109ce11541fd92fb0b460ec4228844f0a8e3d447a08f4d1eaa3d3c3cc86a888ab46847a1918f233a468c2a387990d5216448cf86e708aa123a858c3fb215d429e071808300ae001c0008145029a42c41229063214a091c0ec81d1218a430c84387990bde429a412c00500022092858c0550c2a1ff402b824503b242c446a90aea163185404187fd03a20914123814d028a015c82fc38900aa001c00092fb079e0fec278905f2162428484190b30bee1e64853c5c9050e)) (q (ReplayFast.packedGroup 6 0x4c72995c5fd256222e2973c05d220b4b9c043491f89661c5a45cc1892209224e44984b1123e22e428d53298c9619c2092c0ed02494c9e0b880d4a64b0e0415d84e125f24ac695888a0a64705c4888532180b6021a98fc893123e204c043531d88be0ec2225c45d0896151a272c4e50a8d4c6e2fc83bca6331d642df42cf80ba17f2165c2cb059e0cd248bc881122d235e48f88d70b41244648e8910a62f027c06b53158312016c882c5ff22094c4e1bf803307314c4632986bca61f1b5c30186bca5d71b5c975530da50620ea984c203066942c68588892a60700cc27d52fd831217fc15d81c0a5f3062430081c0a5d3228495881bea5cf206444088a321c917f61c085fd09b20efa971c04f02ad239e4738856a59717d415887992356429c93552b98446086419a52b7a57e2272958c8c710a94aae29b8460a4d7170c311525d8c161e0c2da86c2a497478431151ff877a478683c88de89f70dfc2e884af073113e627c853509f5473603e92e2a377126c27b51b98dee17942df51b789620e628dac38724d5000e02c81250006021a88cc047223146ce15d91aa91cf2204473861e89c317f427083bea35f451c02e88e5010e205e463881685b7184403883cc85b30b6419082daa0e3061c83851ad8e7209e434d51ab831246728d3c189056607048538624a34306240df919fa17a021a8cec5f500ca07028cdc6f70f3e1dfa1e3c389078d46660c480ed05620704092919390a620ae47c882a855701dc1e542a785560c641535191a49e05b28c7c1310b0613da8bdd17b19be0d245ec517b867e0ce419d8be68e8714c429583630fcd1cf63b180828d371d0c2d3873c8d2f1a6c2d28696a2d70c7c18b87e8a2a3120c2b0846aa29f1ec42ac80b31e4e19bc109892910c3240c430514d8e1a1c3c6db51478be6188a8a1c1f3047145062f481b0a27312ec2a35137813e02ea895c6f70e750b0e37b85e50e750b0616182c1066944a61af82d2a24b11fc23b8e16a243220447340bf813e02fa3c0d28f066a1bfc13f477d8efa16bc3c041cf8c26073a88fc0d703fa027c115511d870e157c2b083b490e7246c439511b8ef61de416884f4a233027c05e511782ba02f2889c49d0e05242648f8908a223027c06a510b832607f4014510585660702877c01b0b7d439630083bd87020ef286ec7930f32478286dc38100d20efa867c849121b23e448650c584ea0cd285fc1910c1e16fa85ec6c1102142ee18e8546908b2114858c91f1025429e36088dea14741e4458489b91362474408509b8032002284cc7b124b9425e2df87bb0dfa151a843c00b108624743f641a3830e4adc0d14919867a0dca402c80512310e5e1bf8396a0f3247444d50778a661514231419f830e067a3e0c7b10f8141d63018646a0e71eec37c8546a0e30a1c2e4803b034141be2e383ed0c45213e174884f123a21d2830c7370f9d417e098858302f503162c283690fd10306060800f0189417623a80e69e9315941ce84629e8b1ee42c087750fcd3cae39987210b7d3c9e1a4866f0f893c9619f854f0ade3bc62c688f386ea1f4646788d11115147e3dc835d0afa1f9c305834f0ac61f4432987f8888315f444a443b8876147c22048eb8f6e159c39487d291ab1564333925c912b1ee41ae87e890f312cc0b1484d8ad21f423fcc7b70f9e1f4437b85df0b7d1fce02783ae8fe3204c376c00b0fe61fc2261c657084d092603d8248897f1ee43ac87e70a6a1c0a1e7c58d0fba0f2692688c884930e242788611079d090e1b387ea82ef176c1d640078b92067a002c00500b2001c02e914881b70bf43d6408386c61f92003c0050792038c041805900b6015c04080550712090c83991172606185496681d9229607440ea910522521e6400380db01ae0f3c97d800f003e0294839817702ea453c8a584190b923c9c792838902ae09243ba84e50d7e1b0c2a386c50db6169432484c10c4e45341da88e1041a10a43f988eb0ce1001e8a585ef0b9244a41c4800700022134311913311c2238c3f987f9108a21e40d0819f05d60a041438289041208341b690db22a24534134804f098a17941da86850e861d043ae87ac8487016c121800500b2448a121c2430c2a0e24002808300b2015c02a84bf259a0764261907920ea1b8437683cf25f61af43ba83fb0ca641ec8379077086a4ba2261c0050486130a3fec6bd0ca608aa261c05500ae016425f80d7014a028c00f800f01b605dc0ba861525f60fec1c483cf254e07540e892cd010602040ab82490eea1bb4795910b098644da376c6e10d7d12fe122824720f1090e002805903b20754121915b0f3244ba121c24303aa07440ec80050792020c02c8057000e000425f907520d241b42f785c90c46238447187f30ff2211443c819f05d60824106836d04d21b9c83b44bf80aa18540ea81d103b20014041805925f60fec25f91252256213487f44bf80aa090c06b80a50146007c00780db02ee05d430a92fb07f60e241e792a703aa07440ec92cd000a0f240418059097e441c79491351e8a4374261c01f001e015430a8389079e07540be817f04920b2c27283350a8e130c08a85650ace123c13183568987007c007811705020d4c95c84290ad512fe002808300b202040bf81570492139425f91011e42151c47982810512045c2619138897f17bc955884d0852) (q (ReplayFast.packedGroup 6 0x37ac31384db22d1189e158926f22fa43843cc92cb22fe4df2254d10321ae441c87e87990bea43949b290792202237c98e926b2211048e302879d2681026e13d80fc8073026c0a59185024600e4806908320d210c4254908509b637740a8905b09623bbc6fb44a980e2418483f90888073461404d8123029612a497281510c4e017c8c2935b22ea40c4870837f0072025c21880ed09620e5444887ed1466290c777c5651497132429e84628c4f037c81344a9a30a026c091814b09524cda2c5c4db09ba4602254d1850136048c0a5807105b60f340aa82d90b16017c31380df205e40b481984a92055189e8c3916d05764cea2c5d10721fe440488690fd0b8e018448a44a98b8e2452091d1a100e241848bb409b8296189c834900d253a461404d908925ca4d6c842409ba0d23bbc022907f210a0e0403384db0be6292c1df889d113e20ac983908b0b12162c0a8815520b6420407680350f32048c3768517013605bc25488410a51422e28c85130f26129c845507fa0d201c416d83cd211a41fc15d84dd0f1a34fc701934d85fa0b6299dc4dd1a7d189e974929d02964cdc8c246258c4e165431253379bd64cdc06f84db204d4cde06f9030a64b13148da52e980e24c12498c78f12614b960389060a56316140bd529d83d6461494e807122354a9621180a682430484415800aa5270d7c949529da30a4c1488d517787e60f9c8bb517fa63a45fa94dd25302d949ee2f983bca4f3171c310526fa1ca492e95892f8a4871ebc37b87aca37317841d851afa53a1de283ad29b20e9422e1d985e52115469e29a84caa3430f9c1ed9174a29f209c005511b87e60f6c8be43cd8c2a0f32830c607079921e62a8887881f349fc07c4f278c26446a498c5f5234d249602d91a0923b0f948d748d58f62235248dc347248524562fa9366922717e4974490780b64d0a481c069266d23e61a4914e91bb064497248db869249ea46cc387249523461f0934c8b3301942cc48cf870e46e2463c069264913861c084e0918b01a499d4007830e001a461c7b11e4d147e3db90608883147c22047c78f621f1a0cec187033906860c381a0872b0dfc1ca439b86fe0e6a460c2e124dd06ee0c481ba877f0e041df41bf831206fa0dec18903791f663d987d88fb71ecc3ed47d78f661f5a45fc7b124f122be3d892a48f871ec43e147c58f621f123eec7b30fb9223e1f693749083223c4204837911e20da43ec8d110f901ae468806a9103234446747ff91021ffa40cc8811031208e46388228ff7231c3fd48a1918e2282456c903115d207e481881e90db246c43646f5924a1bd2434c92510d1203e492880e91572494456487f926221fa077c93101dd21be498886e84e723e413948a991f2245242dc91310b51fde48987f690b3247442c47ed923a1fb237ac9070de9168646e85a0914f236c2d048a591b21682294c8c50a5121fe45f852890fb230c2944869918214a220fc8ab083d216e453841e90b3229420f48239152107a18ac87f0629203e43e831484e721a413941f990b607e23fbc85903f103be41180ee80d7203c035400b8fee002a3fac7f500151fb63f6800a8ff71fec00547ff8ffe002a9bfc60d078d4c6e031931aa5f301a497c42db87120b6a167c3e3059d0aae1c482aaa283063c8a051138f76444a872c06921c945ae2be916aa0bf056482f44c38716130a426c7b710991fce1c387f282ef0e1c0bb40fd82b603f2381c7bb0e05081e0c982068fc71ee43f147e78f721f9a3f4c7b90fd1109e1c584268363063c0d843af870e0eba1dac3870769196e3de865a8f9f1edc3e747cd8f6e1f323e5c7b70f950f361c483cc84ff065413f44a5871a12920bdc15902f51f4e3db87d2a4db0d2c93643b1870e0ec21d6c38707594d1e30893469e8b0d8c7a240c58f720312966c07d25991fbe1c387eea51715a4945537da2d245d49bdc5f526c9492e22983b0877717cc1c0924b07754de624d84f2a6d3049c014536587da4da20e0c5f503124d940e0519d87fe4bea8c9c065031204948c9919ca36f0fb48db537780e24bea9bac03d236d4dce03893718c1a4bea98ec5e1263949de1af927690af220442b536f8846119a9b6d0a70c41090e2c08242a6d70db41765369807a41bc95491b6a6cf1e3c45c9365a14e188a9b1d1e10c4146de1bf85c7236d4d860198086a6bf06440f7535da50a0dba998c3812661466e30982c7233503e6839854701f2129289cc0f50a8d13062609138a6b7136c6f55359831208cc0df535780f64b4a1ccc37f07314d560c481c0a65b06242fa932ca6a70d4c19a5351848e073a974c189263608cc974534f8c164c420e7c07903220b440e7534d8b8a1e4c8a3534b805e021a9a4c07725a54b3e03e92cea243448440c44e589d613929a3c38900f613c41e6519980ca46629a2c56509950f3e2b883cea6870acc42788b891ef244c47b487b926221ec18a53418dee1de299bc4db266d1b5e2eb86530dae1a5299fc5b50d794cde1c09336a67b0d4c15053378c024cdc99dc2b125f10f2e1c48607080a0f2a48bc757122e215a268c76905b11336266852d09a14cae034932aa6731da427c43b3870e0eca99bd2b1077d4cd62d286bca66714f429b84f2a663136c1df4829923a20a296ed2dd01a54cbe26e87568b3316642ca932d8562070298ec3870096) (ReplayFast.packedGroup 6 0x17540cf50ef803a43baa3ac40728e945c62ea9170a93b0feca3a549b87f6526a968d2d10f89526e22887eea9331b6ca4c4227844e116406054998c1e091c988412580be0492a4bc6bb04a552560ad815d0b6e16e401454938c161af287ec5d3051a43f2a48d269033d523e12580d8a91b01dc20b53e18af205ba77bc5c30c413b762ae834b0f893aee2ae87c49d5715749f04ea99d563aa406e80df1d753aa675480e11db93aae7558ecd01c63bdaa45c1590305522641b892d0f89453e8a78108a90f1d84279548589b6226aa41c601233152062d58028a8df1784022840928dd4c3e329930ea8ff056c0ae8387008a00a2a3ec71b0e054b6696c8692a8930134a245395805a4e52a3dc05d077d51e632990bea8ef0e1c1c48414a8eb1784a3754738ca61fa2a38c5f10f1a188aa37c451076151b602e8086a8d716b434c546989b2226aa33c0b1180d519621a83f1072d518e02c81248a3f159c1a9851ea8c302d40b2545f822a517618081568cef19dc34085bea8b70e341c484f4a8b317842ef84c6a8af153c9f054558b061da40a084f690e70dcc4398886a8a71ef4a28c6570a8d04fe09d813f0051513e24286850ad2126c1ce830f098e48d4795544d8ae21ecc2a88868a897126c2645449853e50b2a23c38707161182a22c67f0cea16faa21c7230e6a16faa20c5af0b461cfaa1fc4190822181c969543d8d0a11a2a1dc551286d50e62a894370c574af42c6430f8c560f0420742158a7a14dc27b4211842a0c3c1085437868e02bc0b2543587d60fa47fe5433a3e23fa41fb91f2a8631954213542f86764ffaa16c5e7036150ae32087aca8530d9ca13c7610b021f9aa12c68508c1508e0e182d8a8431ad4a0e540f8e8a0b526a2c775281d33266a28cef05ca33226a2c2e705c23512a0fc57d283b0d9c3f4541b92464ec2a0cc371282f491c3ed54158ac64b0247cc1f311f1504e1a792c0a82314b427b540f826e0b5aa06c5790fb94f1607f93c4a81715643e25409a80a08e2a03c7630fcd501641f8866a8071a8c3ec54018ae24ea29ffc1f30425230e2ac88c2a7fb1c4c95153fb8e561f3a0e5c1cb22514fe63fd88a6a7ef15d49e653f58e0a49b29dec4770da123fe1a287130f8523f647e86d10a464ef447f53f3832e197411553cf8ac60d542be836325821f9c3f4867b279d4e9e2bb8749274e4ec29e9c35527a54fc60d282a0a7df1a8c3ee53ed84ea0a929f5c72927b14fa629b8466a7cf49c43e153e58bc20eca9f1c74502320b629f0c37127bf49c43e253dd89964f6e29e8466a7b30d549ebc5630f9d4f5608a84caa5470d1495187c2a7a7158c9df53d18bca0ec29e7c60b0ff103f624f80fca79b1d243ed53cb834a0a8a9e4c8070da54f1e24d84f4a78b1c1415253c381fe0a9a9e0c6a311f9339e385870d19cd4efe34392c091fb23f43ee53bd915610f29ddd2510fb54ee630883c6a5474a8c14853b78936131a9dac5550e161f0a9d9c52308794ec6385926ca75f4a5c3e153ad90fa24d29d5c7530fb54ea63a587daa74b4e9421c4167820e059a9d3d2970fb54e964568832a74718449bb53a1884e151a9cfc929115a10f28dcc4cb098e013c8dc51158e8a0b5a82ec07b26093f4e05980cd02de41747e4c81f10793f1e88a8fc900d2019c7e34fc9a22a3f4c0328fc8a22b016402d805d2229226e02d83e30c02021c44d83bea5cb1014972539da53a0a24831539b8c0206fa9a9c73f0e7209d49a95399845a0ab42699396a11701d4845539782e24b7603992dca72b0014043539390ca08e29c2c47727094e462be87e6a36f01dc9b844fb80664c7c27d50b1805e4d2c85891b6a71f05c40a1538d9022439683c90e4a71717d43cc906ea67f16bc99f5101805e0fbc880538990f64e1e4418374a70b0e5c95b90e4a6c717a49b14845908a06829c1c6fb04fd4e0602583ae89db13b4969537d8bd201441da53758cb2081a9b3c031010d03d607a84a4a6c701441d9535ba0f2421287ed0fd03414c5e1229316a67708cc86b533787f62362998c21f226d45de2f786cb22ed4c9e0399326a65b176c20388d8a64b013c99248d9809623628bfc5db22fd427603e909ca53b0a2494e52cb80f64bca954c5d5072d46063039180a53b174c0d0526f822a0a928ffc4210cb546be13a82d6a0c7418c17450fda1fa04228d0c89b2109461e0399316a3031004155517f87fa0ec28bbd363077945d61cb92a90c4145c601e8287034145b603282b126a945a613a835f05ad443629584f6a213168c97d5107822a4982881c12b01f944062588398879701c41e548bba10a136c45d889ea1ff01c497950fd904e2122870c24b01ad435e2fa81be90e3204c408930b0d8206840cf81bf26aa0d0414181f3101e21c415f446b80b64d2a232c4650a5e11aa1cac03d0729422e128860f25c112a626d84a8a11317cc8ff508580ce4cc2841c71b0b7d41fe13a82a0a0d3033464b506184fa444a82dc5df0f5d40ce26283b48b17162c88150318c1646ba817c47f1ca90e562588394a05b0d8c19a502b8ac61f2a813c60d25a54036032932c9bbb21fc41648939126223a01cc0930071290e2af84c894671584230410f821e03f2448c5c50f2a188a313c5db076100e60f581d7007112a626c910c80730554974929d0072052c0a884a921fe4d6c8b844a98952)))) (q (q (ReplayFast.packedGroup 6 0x1d4131956101ae029404f958b29fe0cfc78d88851246546ca628c17185e12147a4558ba9fe30eaac4c7390549561e06b92b0ab07218c41655618c7e1d8c3d6555f867e2fc461d82e506ea5584aaf88852a0a248c9fa5581a50a0dd2aa0c5652a6954be9299386aa4b22141bb46b5873a119222ec6b52a810a5e12e8241867e559c6828e630482117414b952506ea1fa44428321062e4f123f0c0930232055a14bd5832b0209a43dc87e129160d44a9781a50c160cfc1ba8885250609e43bf8093052e53bc1534297852e055c0988182ab03560c3f087b904d209d4a4583512a5f54bc19a445d9cc61174aa048dd839e237403a92b0aaf34fd43d75525818a15b4a9f9259171d422e2d1933488bb398c68295670482117203cd08b11ba01e40bd4995a9ea2f323efc2752789117622e85a91329117613486450f5e1c7c3d687e10fbe522c22e53e7834a0a9a22ec7610c160d443dc928f067e1c14398845d0b7e49fc78d854927cd11761a887b90ca607fc32b83352af209dc14a84a50456151c22e84572a6d090673182412a8102360e2808d03dd53f6067802895d3051415249958b561694a9248d58c8a1eba2f5d4fd107509067318d052ace2354ac1824115d226540d5863d0bd509063ef88d50d6e1ae41b395810b7616f437b876b049609040c195712aea05ec04982a725a6049c0d481e3082e1054014844308a6029a4cac5e30bae2652ac2c2790e05560ea66818295d3179c2ec8995848e024c0f74993932626542df4ae795ce2ba42df558195322a542df48d58d3a095434b848f067e560489288d5243219a460b55819c66545c61c557f84f21c7c25f557386a20d9c3dc957326320cac0c782a2aafb2a6498c557baa2a1f12121c761048554963979524aaf3123ca9b9569076955de13b8028a7934f2444455758b0a04b40bd55718b0a55c2ab9c35124ea4a3c13c85beaae305140bd556f8aca0e74a8384c6856f08d415b816aa9130d242ae948929f555b61a485590cde1f14495883528c155ae052809f08c554a63b99528aad354dc006804525a6105a404c8091115559e1808d04aacb10842118206aac708041295561867e547460b555f867e30ec61788212989557603b8414aab74a141bb555983e208aaaabd0ef0b7e555601180d6aaa70534958555184f20cd2aa7c3870712103aaa6c0cd02dd552ea5c8e20aa93169c2d1877eaa8f53c41545545a1961e4c869554380f22372a9fd53f193155060628182aa7f03345c7548da23e5234036911eaa7b012c1da553b8dfa16faa9cc06d256154de20c840f00e24b4a9a7d4cd269e0312a9ac39d08c154ce0518206aa635334a4980c4aa5f182c0ff86bcaa5b16141b487eaaa571ae42df54ffa9fe3c6aa94c76d0b7d02ce33780b2aa4f07fc8ff55258f5e1ea431c9318aa4749b407f870509995486054939aaa3f15dc0b7551d86e62214a8dd2832971546635b91feaa2f0cfc4619515925a544e4058374aa230d8419a550f83fe196aa86c2df06ed542e08f95098aee05b2a83c53d08c1502e333940aaa0b0e74a81c11509995406a5c8e38a9ff2214a7ed28329f71574a1b54f984ea04bc16b45eb873e17aaa7bc39d099953d645f855d253250daa79c5bf29d6073416a54f1865208aa149c293045553be07f9272a9db065c10854eb8eba1d9c2df40b38166084aa74c2390d67218c44146af8d5e1acc2df538588fa4e12a59c05101750f3e3d983cea17715a485d54af87ae52caa55c3dd29553bde2fa8ef6a8af0cfca2b546d87c651b2858c3ed216145de1ee917691270fb444954ad8b8a52baa1ec5d3295935161b18d44a79715a4a1e53bb8af24eea99dc351279511ae1fc846a8f6b016c99d46f58f6a1bd2139c18d04e507e60c581f88fef062c3fb485b8706216a20fc383083d208e1c1882290b30e0c42c54e7868e5182a63c5790fb5530e1a994c6a7370d2ca61531780ea4c5a954c03f25514c0e034939a91ff155447f44ed87de4c0a270c60d09d9019e03384e0a1bb1e3486e42298bc608a2079c29701e540ce2f29032a82b0d3ca0a43cd80fa0f328a0c051228142ee3db8451088642ec96054e5a4a649342bc87db02da1d1408c84f6a9c71534239858ca8c3156ca3054e18ab60dcc9429460a78b0d2c2ae92831246058c9e2926ca537046494d54df86a6045439b82a4a9bb070c89453ab8aea4eaaa6dc57d06c61f9aa6cc561090e164aa6bc33b06dd53562ab9436a9a715e4929924d02da0ad43ed54b98ab652e2a68c6b50189453e04b8035229d533e1e487daa99b16141b487e6a99714ac29a93d58e624f523e8c7d10b195326097836105a5531e39587cca98b0cfc9da54c38aba0592a60c35d1b0152fe3b087a8a97b156c05893b381ce206c40e925311564ecc0b754bb8d222132a5cc0b102c94c663af9318a96f0da42c280c50fce1ac498c52b186d24ac2a5ac1f306de0c5415782348453012411481b088b7112422d8546a8f3177ca3c54b38066171c2f98087123a204c40892bf20f20e64281947a82eb05d41b380d8a70700c42e4891c81e703cc9c150d780b6435a819c04f206543fe20590fea963183435d54af8be21e1c31154ad851a0682a55c06922ed52a600692faa6db4db40df54a78d761d849dc54a585620702a51c7290f9d52860a584f6922701a4489549f807e) (ReplayFast.packedGroup 6 0x2bc19d83532506217c95c955715e14ece0ce934f0cb24eccab9c3530e560c14a6187cf0a5615a4a0e95732afb1b5c3d755738e560d4c3e7852b283a0d9c3f386b70d72530c182868d153255caaaac63f082d52deac081628e871d8c3a187cea69f067432c872b06a64d3c65f93b3187e07cc057833d06ea4914442854910be1f4c32e8212a7670cf4395928b2afe38e29a7c659033a530c9d9934f030551ce15382a50bc60c84a398694a76719640ce872b06a61f3c29994c3060a569caf7867f2766060ca6683692ae21d649479554a767530c33a867f0e560d4c3e7852b054e0a940c783212afa1f9a99ac72f03560a9a93bc60b266926ee06286ad296d1966ad38e608aa711dc715424d88ee154c9d9423da4a6033411ac2b70a4a05ba0ced5a72bde08f40ce827505e608d41af8e6106a6537c93b824d187e3a6473d833d015e5354a458833066a21840f882130cba19ac4268e38849b0bcc13a835303060d7c0ac812f29920cd412692b0846b06741798275047a569caf7823529be26ecaf4827506a6060c1b18159018a533419a8659292526eead395ef033a08d41a994bb137638e4ac1c33d2aff5604a5c49bb83060cf41b1835305e609d40ac94c9018a53342c2928f066a06cc309869d0cb207c4a7681a526761524150944301fe26ec0b19583046d35162bb9258846b067417982752b4e57bc74f8cbd06c6351419e8e8d291657941ba835111060cd4929886303e208d2a76d27f0ff10676180957f2b4e0674a768e610a3e576461f8e7b067a56d2aecc36706a6060c06294cd0d72092c82f95710efe09e439182a4ab6b0dbc94294d4ab2706a41535591a5064ae419e94b910be0d4caef8c170e6e02bc578555781fe04540b1815f0aae02bc617550190be4a0c1a98c391cea02bc95c8737022a2bc2a76c255033938ce19e951d1c65067611e819d04d139d661c94d51ce94ae62b485672bbd237661d94d5286e07cc73b852111b93db61a98bcd015e53540af8ca501fe1cdc578c7d3054e1974a7648dd95e221ea03cc8dd00f254b2578c26b29bd067611e95a72bde0d440ce8e9f1aea3a74a5d82e5067a547471c419d86020672535c48f23ad06760ce81828ffb02c4920419d834a0cf41a895a7018a53342c2836900f2182c3fe851f297606745358a6f1c6a575423b80b11066207c07380c720be55c4ada4a6f85ca5604ac84a6b9ade0b9474a419d867a0dbc4418885250652e464595912a9629ac537855702ca06748cb47fd82b20da406294cd0c16161403c833d1ae62bc457a8e9b197a0b941b88883110a465c941819d207a059495c85490aae09e473c94930efe126ca29419d836a45cc7b6835104120a0405480ab015a067442187ed04de21ec0f887fc9c930dd444292832b2511762ab8e48847b569caf7950104ea0bccaf6845d1d3e0d4c0c18159047a5322a80d5a72bb2540412c82df2bc15406aec82df2b4e5784aec82df2b4e0d44a8095a72aae060aaf7c7b90f6e3a7aaf6d5d904ea098caf687b706a6537caf4818306c6056409780c5066a4ac43569532abdb098cad395d904ea0cf4af255eb83865322af4cc3f1cf6579e2ab9244abcb3a7c65e8c3d1a8a07cc74683751106494c4318235852e2ec409794c9256206cc0638234abc70cf4a7055e1923239841a9851f2bb6221494195df867a552ca5c94d5182d576e342884caa03556ca8055578f720d440ac8369018a533494786ad0d62398434387cd0e461cd4aab55d9ab4e577caec8d7306a60cf428f83751ac622142ab9283286e5644aed8bf0abbf3a6c19e835306ea147c4428e7725065354aea8c3b2bb71a2442655d9ab4e0b941318377110a4a0ca4581832bb65764aeec33d2971576e7b780c506d21ab435886db1cc20d4c42687cd251e0304a21903d016229c2aecce9f187e38e41a9868529aa15a473d87370fa5540674f8687109a0cf4a8055d78aae0592aead4b91c69569e18095a6aba714743ed55d18e8a1ea2ae7cb212b9b53d45d655cb826a0f0c27c55c9a322531aae3c52d0a7a11a2ae2c36520bd568e08a82772b45570e1078197054d57060a592b1030556fe3e295bda5324e6aaddc52b27d149dea459276932b265465c54ef92464fd494194eeab731ef40ff8334835f0d440d7872f05450ade9298863056e21eaadbc5792a99202640480e8ab6318fc3d55369825a4da2ad3d5b12b4d56d63bf8279054156ceac09272ab6356c4ac7cf1b01fe0cfcac78884ab633c6c442892327ea4f9aa77d4ef27cd1ace11d86b31e3556be4428374ab5b1cbc31a87aeab5706bc39782a6a50f4a1c41e55a9a9f62f32ad3c33f2b4b0dd444295a1a5065682ad1c12701f95686a7d8c24ab3f047c2bb959d86de566e92a816c862702a44124231862608c415e559997fe53d46e2559782b609dc93a55678aba0d2c1208162a9fb0344a7e45eb819a15dc2f5816eaabf065c1504297819a547a120d29924d901d6ab38d051cc6090414b80752abe060aa17d42f2b2b2184419557f9cbe0b946ac555faafe098c19f8375110a4a0ca7d955eab2752e470b5591a972353a645d4b91915555e3bf955720bd563e9419272aaff0da431f957f018a53343d786ad0d621d8439790ef25a61b84ac6c093082d55861ce944aaaab031435886ad296e43bcaaa4075830609d4a64812f2562)) (q (ReplayFast.packedGroup 6 0x1c7ca7953098f7a4c22aa8c49b0aca0e74263413da9ea397209cc13d027200a2a88c2752bd50ae62bc94c7057205b2a6fc7bb2aa151ce0238049054d501e1a993faa34715948d1537581464dd2977c569109a19e4b074079abee01e27e4c6f7253e1ce261cc18f032a0a8a5d8ca6d14e200a2590d247275523f61b1940682e70a842f382a481f305cc07c486184ea544232cc0cd0cb256da36bd565066906de04080e881cb3f24072419d8ad21b5a03cc19d00f206dc1a988610a3e1f343e7865d0ad22ec4aef419d80f2067236bc6850fa501e6b0692ef193206dc1a988610a3e1f343e7865d0a5615242b48bb11872305c23b80b111fa30fc44a94730ca61b5c07f86952c0e06ac41982a3103e09d407380eb019a0204590807903dd23f605888fc849b033412653f9a49a531a977c1b706a6218428f87cd2bb6197464c92ef17630d1c05781f32c32084eaca8212847b0444ac941b7a9be08f20dac1b7036a4fe2118d24d10de08c443d49958e8a1f6246dc58302f508f66d2960d04ce26541a6886102fa2ec4977834703e656a4aab8275047a35cc46d95cc932b265465e55c38c7e1ebaaabc0af068e5834416885d2aae570aad4c0af068e583415182a5032e56a4aab55e18c821eba0cec19d18dd577eb06819d17fd2186430955ea81f49c49364e998c821baa73ac56508c12f362c1814102f52ece308877a90c305f45e692ef193221845c7835d03e61cdc1a680cd173621744168347015e58641098baf8cba21325cdd25310c605bc11c856d2bbd21869778c9903e61cdc395960d04ce2ebc13a835910c22ecc5cd8bad105a1a8c9268863046e1f640d9940e90c303340f98347015e39d474c8e7b0aae535448d882d1066218c43082390d92084a73ad5b710764a0ca5b8e74975f586c5d78bb317362eb45ae882d249a5782b0dc1f3068e586c41694d51cea52dc73d561ba4a608f4adb8d74ac330d1ca6a954aa5df58346124bcd82fa1c14b068267179a4bbc73095cf8e0a090246dc3490f6203340f980af29f620b441982b710c2236c6b752efac1a30f4b068b21019a1c1497747f18fe2021a977d26d1242494c977816e84830904a7d55a9ab2a083a65cc7450f592f3665e8bcd197256a42ae834b0cd21f1e41b87c69763573c5d8523f815e48faa99d5330669585e35887e4ac2b14ac2644211906621841085613905a494cadb56118b0a49fa3f5c6030fd523f623b86a311f9575e19e95d6826704cc0e5560f8f6e533406285850c1653b2b06c2612abd582e2d885b70d7558263a58d58ab931d1408c95c8a97b11dca5e560781620582b02c34b2971580e15093f5ac0220dc49693f4ac0303fc848c34b24e541ae84882b520d557fe250875b0e3e56123fbc7f70fe9554e062824b2aa546462bc91912819240632e8900aa7309d4169406f80de54e2af4c0a92bd156fe1a5855d2b7d1f1e49687c6abfb49349d555fb8e720a8a3f5c6050fd557b608c95ecabf31d2c9dd55f7a9be0df46d255f59dfa3b1c06e8ee8a69f4d3c81e55f38c0a1deaaf8c61b0da548fe9cd923f01c957be2bb93ab023e4642af6c0ff02ad57a641a939aabcb09d43b182d4abbf1a743f455918c8a07baaafd4df1b4953be1a594eeaa030f4431154df86da0672a5bc6a32b6e493ca0654098ec653329f8c57527dd4f763a2811905b944562ac84330f8938d607f8e349edb15949ee4af18aca4982537d0cf0e2d01e62c2836900f1237619f87c28e6b1dd43f546598d4650220cec65914de067439a82df123222149418883249a0bcc182851f27e11cd653786590e6a0cf4ac8473594de0cf40ce86592bbe0dd444292831106493446e83530f6e1eccaab8af104ea0d7c152872b0e461cd4426948b0cf20cd40f8955f1876264c9fb81cd186a04dc8944af194de0cf432c8375110a3db43958af118493db60ce8a6f067a19641ba88852506220c926851f296e02bc61248dd867a23742b4959091bb0cf41ba88dd11062214929924d2506217ca80827529be3db4adb86a317361f6409783612229237619e8375110a54041ba888510be4a0c441924d24a63db4aab95b70d464fbc3ec851d0aea1d149228bf1186a2c843a5813111ba1cac15387ab03ca055aac8c3752b2222129f8d3f1286e3092aefca6f067a19641ba88852bbe5646941833d2aae5642aefd5d50cb12e6e59094d5173557561a995da94df1964537872b25160cf472455d38d0e530a537c30114dd52de0b293f18aae39dc28e85570fb61d2c6b14a6f8cb20d4ca5d8a6f022a03fc19e8375296e221494185572a95200e40188849c6b02a40af4a6f8cb20d4c537827527e129be12a8659033a0d4c0d282a1297629bc1358e352ba529be6b88d4f067a52e4537935caba7574c172833d06ea4a14aea55d386ee220c442924d2506577cae955e18e96500a71ac353034a0a8413580a927661a4471a80b11a9d38d6af082e51c6957861bb88852506578419e8c8aabc30ddc44292831106577e19e886f249a1eccaea887b0e9608c611887d8aa3b0cf4a8e55d399761d2c19e95d302c938d60588e34abb31a7437555a78e6255ce08a82a6aabf02bc441888510f64a0c42f826b2aae557c10754f18c161e0a9d9c35129e20a829a7c0dd1fb906760ce934f0cb24ecc182872b2ae630fc578957f910a4ae619d837495e3) (q (ReplayFast.packedGroup 6 0x2bd43ff54039ae6500c94cd26d0e8a2892731d637253223fa0d9c1b31cc539ee19e83550d2223ac73d946186ea4a14b1b41b3993204f4131817d03660d5403c94bb27e23694a308d1919f20cf4a51c0b12cc5518619c8375110a4a0c49bd6372a9522361a58933126e58b444653ff86860dd29c3c7690f593a5eb16888483670bec0be807903663a7c68f8dcb068a3c6c4429283124658b4939926d01fe0a3409793fe836705f417d8079025e06cc65e8c5118de0d0c1ba88852506248cb169460836701e4682817d027a098c17d8e9706c20d0ca518dc903664e1aa51c3432c5a568274bc12f02fa04f413182fb2cae3a5c6e283431e362214941892328c349cc93680ff051a4ffe8b993f383c2055a9f8c567294520be083882ea797035c0bd4e8d8bea4d525e6c28524d906ce431924d1d2e3a343518bcd0282031cb2c81b304753a3674b93f11d194e4e3d9874b046104f609e8c24a6a70b9c1b952938d0a1f2a841c2e105ca346a80fc2e71ae1404e2c191ba8ecf494c92693e1281a031c3b34b4d8126055a226c08f02ad066e3a39318827b2d340cd813d089911761f18601124911366d2834700f2113467c958128c111366ac834705c2538470b4283870e0e2cb1293ca827b2d340c1828306ca056412e813d0ad2066c05787b708ba420c2c280c5299a092c35c95712aea417c958877f25a6052c2d386f70dfa1f2c22d8547089a111420896190c8e404c7dd901f2082413c02b90b0a1072d3472f90831cc544961e88490a10736941a38375110622149269283286e1474b0487da88bb2d340ac8283027a15a40cd87b70e8e11742c280c5299a49fc35b8a952631117618580af068e36941ba88852506057c22e80ff0e52598426592610f5218c424e87828e8f15a43a34bad8ece1f5a0cdc19b018202bc141825d22492e6e6e582e71d392e3e39487a883372d340cd81828ecf1a74129419b85062d340e180af027a01e454c8d0503360b7c09794c92846065418c87671cbe0b9c6d2419b9a0a2a641af81c3045a2e3c17c81590ad210a415687b7207a465c09794c9225e0c64194827d00ca21343e781bb0d1608a422f885126a645cc8e592bf094e066c0cc839a971f070c17d812f2992508c0ca83190ecf1d9c32c4b5d8dee1dea5a6c25b050526560e6929285070a0c612485d869e1f3a141d57f0506060a3a3c68b0e4e1f2a39ac3630e6919662b4884d0f9e19e434590828507099c0578347027a0d3cabf807905062d3468c8c51019a07cc32c8d1f06ba2e6c9f9885d27fd1bd63a386f51266531a141c2831931219630385be850755fc432953f03e60a0c9c9883b0d3a2e3c44a856d02dd219673181f32afe0a0c432883b12660d1cadb8bad0d4608dc0d98307132a50dc28e93ee932b1ecc416887b04d609b45ae8359132a0b52abfd57f1849598e1ba8883110a493494193ef0a3a0592abfd57f1931598639487aeaaff01e4abf8d04acbf1ca43e5539383e60a0c9c9557fac7a07cc141957eac7b05f46d24283815e4a0c1418521286d58ee00680d6ab330d845e6558ba7fe5654a3055798dee51043bd53f38cba19ac4268cf885070d1c941885f101e057c107c283041d2ffe0e19292827b04f473046a98e0a498209ecc2517fe1aa409e82671b4940ee133818297ff39840be959900f215745ff8cd9248a2f8a5ffcbff207658f4173958a97ff40ecabc8bff27e65492abcd4fb250622141bb963ca07701e46829579207658ec5f882e117fd58ee1a594fb2506568644283751b4940ee1a595a1110a40ec9cd834b2c7540ee1b7903aac5b0d2cb16565d84f65372abcc2fb0c8255e44428f1b1b4955e64919578ab3305f4acc55a5849609a29bac49f093a09fa127c24f26e956661a595a52b31596e0f187ae8fff040408287fea5b3177c96c565985b213443a28e8d0aea1f5ab2bc6a30d7e477ab2ac6c90f891ad624286b4aca71b943d65651ab5214f47a45295a52a20ea512c7050f5121ce43988c0944328945108d971b624c641d3872d2c35593e396871d2a5558ee941963a8087010c0ab564d8bb21d02b25cc6f197659261b79647a4e24a223fbc64f0fed591693991732c870a3493656418e5a1ebab1fc6df018958de1a18557020e058a9f9d283124658da3e0c3450f824fcc14753fd8aba041c9fe563d97fe58d46e3563b910a0dbc6d25639ac0a4a64a055637a9f64a2461d56358e1a0902b19c70b048158c62d1873aac5f18143c150e3851a438aa01cd6f280635d2b16d283124649cc145926ca5030dbc940828eac57176439d5629867e503ea07836e905f20bc148558781ee007c00c9586aabf1cb42df47c7815215741a587c727354fe60108013017942961c68387098d40ee0578bfe8e334fe444147158e32165c38a4fdba0763f6c06e90a4aa571adca9555118602544203cc0792abd589e152804d05454496247912520a1117622e943680f3096c03c56258046005405d54d3a9a620b2b11c57902d958861a987370ace1f4ab0fc1512c3b07841535125a24a3972b0dc56508d214f426756199cba11f46f652a987a24aa2ab1c5b10c16558c014560d8782105a9e1c705278557de3a295b0abd717742ec82a6abbf16d42d6877eab9b126cad4c39d25ad564e2ef8692a4a350342bc9250aacb01b488855578bc61a4aa79c2750e5e) (ReplayFast.packedGroup 6 0x9bc65d85be9b8b03dc19a4781849e1e02166c303266903de16680f69ae7415406e90cc9ae34d3c855400980e600240a14d19801e58ea687c00f001a0352667d27f2a76151a65ec0cd297932ee877802301a5322e2f2874098df1a3439387cc979b10542484b9b82b21ee494792ee81ef03dc576c6ff04fd059e1a1855702cd2bae2b384c6944704a4b2e4a218e6249ba50fc70b1a1d2776136837093b30d3c9f8493786720cec5f148c18eb62302493c75b094213ca460c7650ced21ce3089096868307cc1a0880e90df0d7c0e1857929ba572416a482f86aa52ea3e0c3550e361f3a09ec355066901d609e825500e90c560e182bd85f25322112c65d04471c140f8d3450a7a07d203ad01f00ea060a0d9d62d10750486b21927280eb07c418b81b30b0a1fa434e813d06aa0cdc80f87d500f2098c0908cd91a3a346403a837519d62214444847d1246201c369926d0c32186c3828d1b04370c2c3d7412183e204f410e82630366161418b87e70e8a0d5419b901f0242086c111837511062214437928312461f04a5c8c8b1c6e49cc936828d057a0c2c8b942239b92371473d8d968437407c09081f1027a089411182630366161418b87e70e8a1fa41aa833700f2086c4398375110622144379283124658dc41782bd1cf207d42109492857b01e4724855d062a4e6c939926d115e3aec13682bd015602b408087110e123a545768aeb1735048609e81f106aa0482439c5850fce1d143f494090eb20c2ca4985a5084207d43a088d5092211941d9800f001a035c958811910da35cc7318d6290db0b8443941f58aca11a40fa8466905f32f49448cba8f830b84b168d7286e30d0c1b841f1a03e07c40c146b3832e55621b8c82f2c6d0afe986829684df008400d80d283e301e468281b303e204f4137821a84e30294213426f868652ecac089370ace08e61b487b902b24a3c94092c0846f007c00c80d68437407c6d242198ec246ea0f8d01f030604f4131901f03661f5403c86b30432347466c8d19069601d41ba8ceb110a4a0c71c80ab015a0d2c03c8cd9199e31441ba888512463aec32f86651112201c441886308fa1ec44ee89d9018a1a74369861b1a3631bc0f8887b046e09c413781b4843306cc359813d04c6407c03c8343043232f46e48d7306ea220c442886310de4a0cb1b94b91cf238dc2b2858506d205643dc80c5299a1a743a288c102324ac4063823903e20cd49ba94532925086635987b1068606cc80f813d041201e4a66874504323924b25821b273649cc05480ab015a040418a826d057e0dd4441888510de21ec4358923057a062c0f881f70f824a24388870915da06d215fc26d0686287c5118dc70e1a4a24490892710de21b440282bd057e0a3c3cd8065210e001a18acd712c8e463210dc343250620dc442892d06e24a246e34219a99a1ec41a1807918de07c410d81ff043228849418835110a463413683149443398c3d88343297249cc07f8a2106ea220c442887b12462f328c6cf1b1a6931bea66875906d21ee40ac83352b0e09fa359c1b3027a098c80f87d500f2048468e8cd91a320d2c03a837519d6222423e8807018a502434e95f11a35048615681b302d204f4131901f018a5334a04876d025e0be495880c7024239820fac39d0921048634e834300f2398c090870d251224ac4968835101649cc0fa94b91e36365a0fac0ff03ea478c17382871b8a36c48c694f703c6361c30d922883eb49dc39d4121868632ec5768aeb1b8e3c6c3598883110a218c9418c6f04724e6c939912f03ea02b4080806502414a0633d960ea4e30b0c26550838e1e39e280fc26102793a7e2ef84689d3b1dd48dd4e7b869658e2724ce4919b2420c6674e499c92420c80f4e499b8e0b8c69a41b38366095409e4e39a7363472719c88d0fb9372e2d985b90d7536ee19c93529aeb0cf41ba4937868624da0d9c1b3027a09840c14c5d84da4e4a5cdc65f036908c6097856902b2160c24d91bb0eee151c2108f2a836705f409e81b306aa52ec03c823119b2560c67c423186aa52ec1a18e491b4906ce0d9817d04612bc619e928924e24d4a118c0790462347c74e8dcb17363a7c19e9648846308c403c833d06ea220c442924d2506248ca5c8c5d1a3a33e468d926d24e64fdc9d8870501fe345c5788d0e98bb08c419e8375110a248c62e4c6f85ce58b474d4c5d9cbe4a24730423180f233646e38dc906864a247318921125636c4926883527ee52e49398dbb1b2e03fc24d856509961324161918e836705f409e8079036608c46288cbf18ba31bc19e82e106e6220c442924d2506248c9d58c8b2c6e32bc6528565052232f4354c72925150a46939926d01fe1aa2118c1b302fa04f403c82311aea347c6e5833d05c20dbc4429283297238e473d8e9f06160cf41b78885250649cc491926d0e0a0a343d781e322e508c6b1e81b3027a08c41aa94bb27e2098c1484d6f84da0b84940429180f20cf41488d19294633e2148c33d0522598c1ba80b1110a388457ad2832c6d0a466b782e11c6508c6b1e81b3027a098c03c830b067a0dd44418885249a248c1188d1d1a3249b435187052ba21f62118c33d06ea2214491886b2506220c1859637249a0cf43d98785280609b417093ab046221ec3a2818b03ea14543d687a9117a07ac0ec87051fba465c936829100b6))))) (q (q (q (ReplayFast.packedGroup 6 0x34c7d98f31213a3d5c0bc81eb1d8d05e6158802d273a078c79c40d387a200dc069803707a21814a5440ef806e4cb4077909d207103be996851707a200dc9a390291dd21e7482c8eeb0f0a0ac4069802b00a24e7481a40d3813218ec3ce860507660ec4227844309825a1a04cc4eb277100de0f5879d0a2e4cb49c68037101200b404c92dd10a1026601b932d10121e143ce863b0a2e19040ec817900b6034c04c82ad0ec64be49aa81bb0bf608b435f920c81a700b40bc805b271a0f441d99363009e478c42782890ba64a74424890d01ba034c11681bf0b36247a069c3e3232e43040b880d2813300dc99688090f0a1e7428b864103b205e4277844f271a129c2ca80ff005a016c0c481e323c60a242e9929d273a210c42482af0562115448682ed0e2a1c5c3d8833f0b3e1bc41ba888301de1fb404c887a8b2b129c016879d271a145c3c29261109e0a2c8b685950b361c5c48788011d9145b602d916d037e08b41f1914901ba4e5c86052dda6163b2694e81e323c5213e1f190f290130f8c82644ef87a212320bcc3e3236100de3ce938d0f0a18ec28b864103b24cb41e88fbd1fae3fc40f191e30512174c01b884f03420ab415782b1108621247e686c108aa243498182ed091a3b240bc822f067a4e220bcc443045a3b1c765846d1f8220247e2804f07661304277817925b92026259871510123c6ab4bd08725b9213e42792f8ad270ab497c538da00a0f8c9085335a66a0f8c1fa9204a66b3fe41ed8ff0a3c73f441f19182913f227c90283e723d543ee143828921f5465e90891b1266a4522873c3ef23d542ae8558fe907ce3fe2855c3f507de47c245dc3d507c63fa244fc3b707b65a4a44cc42108cd145e28b88990f4218ec0f58fdd07ea0f8c8eb91d3266e5a6228bc7a10a2e3f74b4b87a11132145c7ee90ff23a618ec3ce91e30816439c3c281dd232e180445d45178f4222649c6912f2156474c26d879d23c618ec3c281d9232e436c44f93070a2e191487350ab8f42226430283fd2d324cb48eb80e1055642aab4cc081207a35c4071918123ad5a1e93083c6a1cf129c25983b3009e439a9c6c8990f424e348e983fd268d4e363d081d9232e1e849c6805d2696051487348998f42472c3ce91e303d63f742768899103200ccb4381d92642465a86dc60121b55a5e0a5912ead0f1e848e5860507a25a1ab4ad1d307aa472ab49d1f107aa4812b48c7170b3645b2867d0cf03415a3e2fc9262ad1b01c497a568b867e56cab44d5812471505e2ba94171e355a1e1ea83ef1fba4ddc8e95685862e0c649a383cd05a55a0e2af84c6ad0346c41ea91a4acff14f429784c6acfb15ec9e3567b8a6a164a6f0c47b08ea3782b3cc84b095e225c1cd55c98ae25722b3bc565098d068e0d1839aaceb461490e828923ad59ce2b092ab0b2559c68c183d522f159be1a787ccacdb157c930554786a20694aa3566b8612570a937c27505e649ba9efc33f0cd24f7c95c56698d0a39e20cdce79299a19e40cd5667869e576ab32c3670fc9598e30383c69d2b0ce41738e94acbf19e48ff565d8686058ab2cc80b06ed579617a95e4ac0f156cb0348d586162352a57c05d295d51b6018946c9bfb0cf46fe4c6f86aa31ba511c2f9144508f6180823caa33080ca8c543d807650f2270c07b09c152d6018918490e300ec438486790ce52d2968c54f25a1590e19e9642acaf0a8c99282a0ac970d243e15587868e0592a01c137267139cea3b9403083137f61a3958696af2d5c9d58b6e949b293470284ff1bf92936282850b1ce52926b238a4d09fe2922b24c6110f05569e18295a6ac8f14142858ab8ac874d740b251038216440ab1ec5710ae615bc5d5563b8bca0ed2b1cc017001a02ea41cc8390b19586630a85be9b8336dc27f8dc0a69f117c9a74205840a196ab04c33d1de157ee29e852f09955726a67858cab4315c43ed558b86420c5c15155898ae23bc2ac3c34b1805043e24f810e90c30564430557f8d0e5882abbc551123555d619e8164aae34d8c2325473a8e602fa881c4a32205557e09b95389bc711ec23a8ddb0a1a378aaacc7ef075a1fcc2f282a6aa97176c1d94dbf8e961d4c6df553fa4aa4ae2a9ec0b11b3d54ee1a994430fa554562b48460a9c319fc34283b4a6bf063c9af54dd8352014aa5ec3b1002616fa6c2cd850a2236faa5dd50b143509de13a836305a5043e13b810ea20709dc881546b8b4651aaa51c0450761319ea5c8c66a9030c8488940d3801e00340694a5194a214442868a4494a329442858ac2a80752041da5393a506539a9bac5e107594d3e2f0953c907320e40b6533585624e72816c7b904ea40b2843c17102ad36be8438dbf0a1a36ba986c13109e94bbe947957706694a062b9858ca4ef16bc2d18738a2e7063c0ca9172a4e71c148c65265977614345d0518d867e545446e51738b7a16acafd50d7a98a0cfc41050bd8b1a20e40b75097a12e36d42858d8aa12f14442868d82a10f141c27f8db482e705ccac450838b7616c43bf40198032003408b501f8e3a557a75dd4e7250a4ae274ad26527ed2e6e1b48b9a9cf3159cb2f4211816a19ac10894e69c9302d4335958a9b8b05646e2817a9c73159c79587ce86e31c3c1b84e3789462bb2235d0d7217a11aa68ec5e70e75287e50f90831a39287e3868a1e9b93432c3cc90aa9977) (ReplayFast.packedGroup 6 0x78c7d086170b2e019c174889110523d3c2e186c707f2000a414c2e911221e3c2f8859700b64c5442a86c1102e237c6a38907050220a44628f74905322448a0821f1dc60fe49ca42e98f1e17c42cb86c504c60ba4312861f07ee0fc41f285c31a923df441491409a933d2c7a18f4729363d3a174c78f11be238c47286c108aa205c98a8f1d00b20ad417488c5050245047a140678c2e165c7ac8067118f016c1fc893090530a0448340038be21e3c30f800300b62452001c8e5102e237c4148f1d056a137400140678f1e17c43628891118e3d3c78e8f510b8635b431188df20f2019c6a44d6d87ca352643a8f4691231ef43db8890918f016c45c86c111be215440b878f0be2241c14083f9122a021c9ca926b0b8200ac0d88221043e3b8a43ac7bd0f7252c22cbc1e303c23af47598eb10f1e21d42cb89031d82183475c83e1118d165e8d986c111be214c45482b30f1e17d430f8597265d240e3de87b70d8a1b1c75f88918442555a43ad1b30d82237c2fa81e10f7a1eec3dc818f123e3adc2e388750c3e3ae436283890b7e178c75f86c70d763b0230bc1e3065a0c9c16981e10f761ee430b88911d7a3acc7588ec50bea403430886c1123e1dec46f8eb70f0a41ba448c3890f7a150c19985390a62063c4488f4d1e3a3d5402c861110e6247c2f38f431ea63524462489180b622442f686111f3a3cbc80688550d82205c46f83f9120523161f893609123016c1c487bd0f761ee40c7891f0b7e17042f388911ada3b2446287829d933cbc7d88795294923162fa805b0f7614e43dc853f09ee1dec3c294a50c463c8479688c511c135b64488f7309f63e6a6a4c813118b4afc276489187f20fbc7b9461783c60cb419382d303c2185c48f8ec91f8e1eec3dc8d4911223af47598ec51d6e0ac43bd85c70f0a0702448cd49118a22426a4c7bb0f723ca47978f231e42243c3c1877b09a61e141df91e110e923161588d49118a40347bf4d498f761ee442988551056205c001808709a600cc3c18f7691231eec3dc8f4d1e8e3d547a1877b0b8e00cc3c2891c8c2f07847e381e30bda185c7a68eb31e3a3d1c1f291a107ca4e540438ed5005e087c78294491ea6224462dd35b11bd185e2f681e11f8e078c30b860b1f3a3b147978f8507ca403442a86c1102e237c481d395010e2244773802f1f62087ca248f128c2f07847e381e3065a0c9c169861712060ac479a49038a7214fc27a85ed26aa1b0446f885308aa168c0f181e10f7a1edc3dc877d0f0a3e2c481822d04aa09743498c5b1a923af47608ebf1a8f170c363861e98b717b40f08c5b1d7a49ac75f4c5b8b4617b44928c5b05d1240e3dc877d0f0a17b49aa86c111be215440b885308aa20ac2d181e303c23cd448186c504c6351c6a483e11d7935260f083e505d2243414091409a8f07843128ebd05d2021c62dc281005606c2481cc5b07a2240a62dc7b90efa1e143db8c5b1ada3b047cc83e500060bac6a394171a9135b63dc8f3909b635b279cc6a31ab5316e26d8c5a9dd73d0478f8f5f118e3daa764cec91d6e0f8c7b84ec987aa0fbc75c4c398f1a1e647b549718c2213c43c1491f8f7a1eec0c783870bd216fa487c5f30bea3d1a486cf7f1ee60f6475e4909a6c6120c9be48bb8bca59b243bc4730cce4b4243ac5c707ae451a428c4af0ba21c5a427c5f50c4521263ce912a901317d49b648018d460f3a2ccc47f019a166238ac5731de1166e1a4866925a116662b9854f217916562b992d089df0d4c2b193fa89d72214249d28312460abe43c926c83470b941b740ef8baa068a069c35124ea56e435e40378a2e1e743c283d10c8200dc06980ef055e07940ee91bd234a47148b785d1095e5a0401f929d25ca212442584d3260e225c28a839b0b0e10a424942af806e03bc15781d907de3f5a227c8bb21ce3fc2195d1cd1fad0abe0ec91a481df1e143ce8517006e0f4407791f903d6078c45d8fe922f247ac0189347273a0ac489d40ef87a20fbc1ea80ef268e07ac7f840ef855e078c07742af8f3a00dc06983d507de484490e968d200903be3c28517006e0f5425780ef2ce245240bcc28905d903be3c28517095e0fbc077828905da07ac7e640ef87a218149bb8fd081a711b40f590aa806f00dc06980ef07b605e499a81dd236105e687f83f5213a3f5a077d1bd03ba427499a40d3806e034c0f5933481a700dc3ce832b01de034c7c88f3907ea079476340d38f3a00dc069832b01de0f449a382af0a2e18ec3028785089e0fd48c2818f26c61fbc25382ed051643d41e3838702f1113e06990ff0f3a00dc19580ef07a24d1c15783870a2e18ec30287851fa2063c9b187ef094e0bb41458fc5078e05e63ad84eb02f216fa176c2b105d221d417686c10b310cae90e83f521fe4012077c517006e0f449a382af056218ec3c282890ba603bc1d984a705d20bb643b887512121b04b4842afa2aa0fd487f8fcc83770cac19282d282f3108426040ef80564e72069c037070e0f4428b863b0f421e74302831f0f761ef47da8f950b7e0fd41ed818f032230e47658f8b1e7a3d64972934705121da479a82b1138500de1c3864107a218ec302932d006e460407780d3064e0c7c3dd83310f7a3bfca5385bf297a3ebc0c7819108a208ac79e8f5904a63eac106823312e1034e077803707a24d1c28b879d0f0a)) (q (ReplayFast.packedGroup 6 0x3c321cac7bd0f6e088434c944908520e54786404983c20e3c1cb82e90f7a150c29887b700923e5c11088910d3209743738f8d08c603848c38ef8872f0f449a3890c80933e6c2e882e9063e0cb410f8ae90cba3e6c1c785430a6214fc0d8804d00923c342678ee108d20a2c25a843519ed087e019805b043e3b8421a931f072d0ba602d81e10f761ee42d185e70bd23dcc01983e51efe243430082e926aa0ab43c184d311350f9646a934685d300cc8cf402d83c602fc0008f6f00061ef43dd87b9031e00b448f8f7306fe0ba41c485bf0b82178c2f381a71f2e3e6c1f284f10ef10f967a68189064e1edc19682d51f3a17fc15993150f161bbc42b8d7b17e6198c2d042e983c60004016891f1e9a07847bf890d05d20e663dd87b90ef21dec26982ad037900b605f800103c63d3402d80030f7217b42d885a305d218443058f7f1f3200b43be82ad26aa215440b83991dc20f8c9ca43999f323dfc0f083991df2244c1e883df121a23647c643998092063c039809f005204e484d402d89a60f8c44d8913005600b477c93311dc10ba600081e31e9a3dbc193832d05aa3e7415987911ab90b3e6648d2d19a20b8c6c541bda496436a05fc00103c2078c75e40678f7a1eec1c4886480033dbc00181e1064e0cb416780671d663adc2fa85c7017e3ae4174800100c23ab412482d51d8a1e3c15981bd109e187c1e88903236e3b020dec1e11d8a171c2fa87bb0f6e238446f92bf0d8224440de822d272e134c3ab86ef07da4d9476183991d5e179c43a42e983c202fc75c85f50f761ee49c588df0d8222e49aa8ec5055a25c205fd38b07ae01a48444067859e1ed403380bf0066171c48e40bf87ca17cc05f82e90c4902fe1f2805d2111019e3da82cf1ede000c0c780671e86016c05f93150d82237c1fc85f512620ba693586c511223dd205fcf710f761ee47bb82e909e218449a385c10f060f4415681c080cf1ed47b780030b8e0fc40338597017e4afc4708623109e243c1248f54817f3dbc3da806707e2171c2e2881711ca213c05f45c59ede1ed403385c5017d165e1f885c70be2188c47088df257e1b0498a80bf89da3d4a033c3f10b8e00cc3de87bb0f6e179c2cb85f10c46238446f88e5257e1b0440b9313072e4c5425384290e8206a40d286991e9e019c0438ed500ae02fc77945978bce0fc42e387bd0a861eec19985390a62063c2cb83890b7e21cc2f6862311ca205c30b4875894e0a7c3a0459787e2171c0198f47109e239440b85968f6b1e647b746179eaa171602d88c485d31ef42a183330a7214c47bb8f71071221ca167cf6f0f323dbc30b87b5118e21d41f282cf05d200b447385c30b8a3e9448a932091cf00b448e48c790ea131447342e985d2247c3db85c30b8a3b947d2821f08be51aa174cf6f0c2e1ed443a82cf07ca0ba442742cf87ca017448f88c7005a3b5410f914128923d4c2e288d111be41e41678f550c163d4498d91771de63d2c2299472918f231c48e82210b8a51247a9487587ca017443a8f050f3200bc9a588c7122b205c44888e50d8a189243ac3e500ba0edc48f861903c2245420b910507ca00bc43a8f0b263a4cac7878f130b86182ca558f10922b0f9448f8051122a00bc43a821f08a64cac05f8f131dda182c4898f10922b0f9497348e787ca01741db891f0bda17a4028861903c21eec3db83b526c61ce43a08417090a1e1414081a5053e114c2288875118e021c4928815045a11549b58268918f3d3c2e1891c90eb00b40178ed08f6b185c0f08f6f00063acc03481e1123e17b41f0879926563b143058ec11206244c3128ead11be1b0483c92f9037e4e641df461783c23b2c7c587b51ede185c2f483870f7a150c19985390a62063c4398875044245041408c391eb2241c7db48759e9e231c91647b59ede185c00187b5123e183429c85e9031e0e1c29887bd0a860ccc439807b0b8617b443a878f1052187c47283f9102e4e5476a93371e9603849918ef290eb170c48f85ed1eaa3eb402d83f9187249ac40488e50466205c77d939511ce3b9a3dac5c31ede185c48f85ed1e8e20a47c2860b1f0621d446f88e50d82205c3da8ef507f24e5476d88e7843e027ca59487587f23bda414c78f11ce4c5230bc91f0d8a224430b8f471f02016c2e186c71f06182c4148f848c2f247c2f483870f7a150c19985390a62063c439860d0c2e3eb4363922c8c2f247c30686171f463d442e1805b10530fe448a46178bd20e3c36386cb1a923e3c98a933710aa3b8c40b802d0b2f0fe499042e9a1ca237a001c1e1064e0cb416981e300063ad47a08f631e3e016c2fa85971ed6185c4148f5d10ea171c3dd87b924f2188c3628785112224bc1748f6490eb239440b88c49053078475a81e31ec6185c2fa87bd0a860ccc29c8531031e0e1c2f488731ebe316c29c818f070e14c43de8543066617a44398f5f03c23ad40f18f630c2e17d43dd87b711a23da441481a5044234747b2878524d520a629c818f070e14c43de8543066617a44398f5f28923c2401794848c2f0fc41f28f5d1ebe184448f459783c2000c75a8f4100b63c7c0f18f6323662154360881711be165c1fc94ad1ed251249a58f088b2f078c0018f6303c23ad413182211eca0fe42e18f411e3e46cc36088df0e8a17d4775862110ea0ba63638f6680cf00b42e194648007) (q (ReplayFast.packedGroup 6 0x520cb404a6387120e1cb4a49038a0a1424269887512062bbc486842d15ed1e561c48387157a1e5456949df8ac6264e2bd8592931f097406b497187c60fe41f791e6889f0e1c1c4844e929f16042a3491f87aa0f847f1490d8e522432077c03f01dd24361c3838d15d5240eb238ad30a022af225ac5810969226e1f68fec91230e2c1c68890907315cc41c442f8c7e103a216c42d085e21d643a83891206226c1ea8f86920721d41c483d51f15226e1c4838b070e0e3444f88918b22163c2a3487587120e1c448846d113d133e934929c885f0e1c1c4842f10ea10b444d83e7099e0fcc0f591e69137133c1c4838723ca0fb40f591fc90eb10b4267838707b60f541f081eb23d9133e2678389070e16ec7ef83db1fc116ee1f383d51fd5133e1f78874885f10bc44d8abd0b76133c53845bb91360d2c2db85b10b5216ec48188c32816264c1318ae6920724ac41a960491cf0bccaaf489b88da10bc44d88e711964a0c9cd80a912463b7432e909101fe0e1c93687052c3653ec4c78263224a10b2473c42d0aba163428885050ada15c42678ac5157212d4568489b885a0f4424544578956581221cc18b031a203a217c42d0a162a62216c4391532009e216889b002a008c520842f017a115c0138a6311ce02c4244905091cf39ec56044cf870e0e3496b93f5129d12d61c4838d290d115e21c8903153110e6013855d08ae133c21c842d070e232c9418923096a42449cd926d1dba03fc05487050cba586c54544cf885a133c465928312464e6c21a8edc899f009c2ae84578b1a15b42b9856f07120e344734439804e157422b84cf0b1a15b421c4457885a0e1c46584b5123d10e61c4838d0b1a15bc2b88a69290e2a12216c439004e22442ae8387085a115c48688cb13be2a62255c0b12749115e4b884ab085a10e401388910696157455e8a6308ae163453dd51b119525c6255842d0872009c4488a410aba0e344b8926d125620d4440909101fe56a455e89df88ae16324b8c4ab0e0a2a2c4a7c56521491f1e1c483870c8a15ae0498414895710b421c80270aba15ac22b858d11964a0c4919091096649b2216c0270aba1ec41c583870a5615b42b5858d1192232c941892321224e6c9368edd0152197423487c7095621fc2168a5e8f8f0e2c1c3856d004e1574295856b0b1a232c4918edd0cba4a0c9cd80a908d224340588a628ad7009c4488a9888af0e241c6856f0ae22a4ca438ab28873009c448834b0aba0e2c1c38a9908ae1f1c9cd8833250620dc45688cb125a163476e85230cba10e42678e750ad62a9a3e3c0a908ae009c52087bf0b520e2c2dd838701622a9c52f8f490e721f1c545491f921a298a473c955261a2a4a267c58d0ada133c53d456ba76a2a2a267c389071a1634283857314d24c344a74457804e224454c834b0aba0e2c1c38f791efa115c93f856d0b1a232c9418923099e4e6c76e80a90cba11a42b593b52972298a22bc457154d15ae00a8387004602f453d80b1208d115e1c3802711222a643df80150046115c2b280bd208e02c452f4457870e143429585a90b76008c39c856b124a47e422b945b0f2e052c0a693271ae1224647385911121239e1c391f08f8f1c2c8f7442f8906239a013ca4108da0e241c3840f13be18fc01389030f8e0054011846d11ce02f42dd87bf0b521ce41c3842f14f61c2c44d91f8885f0e1c21747c7802a008c23688e7017a0e1c531842f816210bc823402788da0e1c1c4840f13be18fc48f87bf0b52009c00e80150b76008c5778adf157a1f1c5d8842f12e202f405880790e1a1cec8224adf9cc625c2473c56111cd277e236891f13be239c2b089711cc61f1c55e49df94be39ec54f497180f2277a48fc46d070e0e24207891f12e218fc48787c715b32b7c23f8ad895bf13fc23f8ac092e3247c2368931124a1f1c4b8847514f525c6283847514d124c627f850d15bd249655c85071589247e23683870712104448988e70a56052ca2d491586964a0c49191152735244e23a8a5e921f297c2398a9e921b4a0c4919523212110c62c1930c885f10c421795be896b4a0c4919091096a49b2481c387071a157c48193f50991240e1c3838d2d05133e1c3838d2506248c848926d01fe1c1426748e787160e1ca2384630cba231e05495be913712bc258956691230e1c7bc8f7d0b1e49fa3e3c38b070e0e342b284c71cea118c382865d0f8d21d61c4838707ea0f8c8f24873890a553a432c60b0db64c42428c5d3007e433c42847b580b24d9a310c5c90c411e5624d9615278d1e3e39b926e8f1713249e884ca8eaf1e549ce46638afa1242312c56310b9185e30888ce8c031d9427945e389b63cd22e2cf6f0f323e822d0c34b1d55165e1ff92e887cb37ac6fa8d3d2bde2dca1cbc4f50ef90e56364932885d3018c93d421f8c7e553a078c7bb0f72184c163877a817f37d43518dee80e71ffc2d040498f7a1eec1c49618800307440ef8000805b1eec3dc8bb2800720dc0b0400180063dbc00080bf03c63d3401687ad0a720ba40c785310f7a150c19980491ee60e1c4398f7f07c601247b9891f0c163e6429c82e9031e14c43de854306660e1c4398f7f0eca53ac0f0821f12263be403980f1271d087e4898ef91e1a00bc22e822d2d2d012617481e1071e00cc1cb80492642204c95f83951f2e173410f91012892) (ReplayFast.packedGroup 6 0x11547b780011e7a051c765831f065a13b47db85c51f6a0a8c3d482890dde33bc4f0890710a20f8c7ac8f7d1f16176c02445c5802a13b47db81471d96000479e80310f7a1eec2ec85c50b7e019c3048f8b28d23d622e2c4ed1f6e051c7658f6f05d611540008f3d03223d64159890713da0a1c1f78f17264a3df2276c01505d63dbc0008f3d0f7a1eec18f832d0c0a16dc31d879d006e16fc7da82a30512271a22acf6f0f0a17142db87911f6d0bae27685c5028e3b2c2768fa10cc606443688f8b0092000479e8f6f00620ab43ab8fb50bca3df41f883cd09a60c9c3db832d026e3cd416b87b50ed220547068455260e0bac28c87c78a9e4632276c66303221b447c580491ede000479e81471d9600c42ec85db1f6a3df494e884b112e13b2368c6630da207647d046d1876e198c0008f3d028e3b2c3dd8539064e1ee4196853f0da20b5c9c187851e4d1b460008f3d028e3b2c33182d118724e0a331c2ad00023cf40a38ecb064e0cb47ac82d505a64d1c7c592f910aa205ca3645b78f761ee4af944b58c161eec3dc892f0f06134c1df83e1006e3e820a3cf6f00023cf425a85b703ae3d640f58fa10bea02243cc83e107da3e2c7be937128de3ebc7d581471a8d16de33185b703d63e822dbc5b71edd1a662d18778896b3dbc25a81eb1f4216dc331c1d71eb116de0008f3d0b9217d43cc8623028f238446f930b0d8241c48068f17028e3cd225acf9503d60fcc7d0442f867a1544216d58102c90e3678d92552b6d0e1e23f8ef085070ca418d82a0804f03fc91c401d85e645a200ac027003a00540c1401d850610b45568387003a0cf4569838981fe5a2200ec38702fe2a642a8838915d221cc00e842f11a6202c6ba438987120e342c2930d02fe2a6425a801c8b530d8409782f3235d0e2e2be87e2870f005450a435986c61fa2061c35901850c1e2b893ee85df11fc400401584c20052165c5711571030e17791ae804718fc3d6401d9262249200ac0c30302099c3e3826704b6030c2368181153200540be8698802b1b441a78267004616dc12d8207060e030c236838703022a6400e85a9002a0d743f4821f071614ac29d856d0cc62a7c165902d2582024c0d8865d03de186436a8905110211ba368c0c308da060454c817d0da11f1e3e3849090e715c42b78ae48d33154434c46d192d215cc2a8842d0c563aba34cc699134e240c48d46998ae2163446488cb249a4a0ca1d899927de25ca237c5510b19113e92693a8871700741ae87e91766087e1ae87e48187030c54981811532030cb12838b089e3d24b33821f1581113e0618a93089e11ba2d8c3d9240911be06196671381030e0c08a9914f211bc53c844f002a008c061897f20a10e1e2db85a90f6e0e1c34c8fab121a0e1e0c08a990da216c4227853107160e1c2308a410dca21ca2d8c5310f6e16dc2d48693288e16c2368c18110ea123c3db85b70b5221d434985310da121d62278a4110ea1edc2db85a910e61a644488faa90eb1ba43db85b70b521a4c7d587b70b6e16a434985310da221d2486c7b711232ab452f866f131116c62db87b70b521a64298890d10ea3e3a00ec01d0507009c54c401d8506007434e8a8a88df297c2378a4085070a0c489401d8b62007455942838b620a0c2d8801d11221a745458b10843f143410f8b06912316c42368891176121d643a8aff134219ac53f46d1802a0e2c1c38023017611a235dd435286516c62db85b10d762ec40138a850da2060c247856915d51b462168aad004e2a642a88c5b150a11b434e834f0ad2582c575884d0cba25542c688cd100e1b4454f4d6d868e392262dc027091e2a12588c42d16212b66943816e952716dc2d4838b070e589423184650ad21a4a545c551079d243e17083392b3d24361c5838708da118448747158aa21c5225acbb1121a12d427f8a8a896b12d45494715867a1c5252ac47f1bc100767598c5b1ada0db42c3801d0046534406b95c115b22952759cd6d06da0b12758c8ad11993abea1d89a09d5b4e4c4654283905e0a0a755c355258139d6172837698b735b41b685870306533462d8131025e420a575c15915d52c1e2168b069af70da4a134d6d84ce28526a4c83b19934a0ca1d4c5b803a008c2c2836929a24f2a5d9c581210525562b98954976310b45564969885a25a257bd2532a992bbe1b094f895d71ee4b084ae987120e342184ae786aa1a1c3e64adf86aa4efa448c56911212b6631f947695970d345654929a816199c49488ad08752b4e1c3838d15a3159c2644acb84ea0bbc1524ac586b20b4a51cc30327cd25fe51c80b512fd2b062168aca94931b84062442f8b1a29241c4838708da10bc56c4abd86c6579255cc4750b192a9e398950294c71d14ad0489187160e1ca124027950a298c52a840d004e2a1452a8483003a2a9c44892a72be922463db8890954f1edc00a911711212a162278a4114f30e241c38093082129c62b18a698afa164a013c44f004e2ab2531c387071215ac52ac44f148127062168a5493074a5ca62496d8e821eba481c96d019a270243ac87514f219bc4cc48758cce19a44c147958af613d2227c44f02aa240c531844f07120e1c43a8a6923d60fb40a581512412452487981e503ba12c4b3896810f2a0a1c8b882b10a22418a534c389070e0f541f091f3029605440ee913b21da)))) (q (q (ReplayFast.packedGroup 6 0x1fa434e82b51a8e30e215aca7108da21d40c082df107620f49418807176639e4b30865d0dc61864588424d83020b7c56689cd0ac61edc0098025031e008415a93d327b220bc1aa8729017a4b0494781170cba09341708bb1142e02c40c8819513de2a041698bad8232588a50bcecf050e3b4a126ca271416285c12a80b1049a26ba15ac1810322064c6748d3f0af2351c4bd89eb068602bc6a1882d24a64934b1193e12b6e0ad40638bad135d351e17089f29a870b7c0098bb302be03fc57f4d3f945e0b845044ce983020b7c0c8819505a6052c62dc01b004203542dc85b30322064c0c781ef0c82525c1344acd830228444e68339062e4fc45d89581159930e6a5d89ea959b2ecc43a835f2c6e2b34adb89b8976320ec929928311064ffc5d84bb397620b84b1b89f6976358dc50b44d1826e1342588c6cf1ab60b845134b078e52498257fc5631cf21ca426687af099651d4b3d42198b020862575c191031e2bac1438f1905623cda575cf0305623c02574c5b3032216f40ca82d305b20d8c3bc4ae58322063c0f7864304d126a649f80cd13512b4e243846495830c5c1694ab3815e266a556c75f0eb216dc73c4a9f8cea2a7c3f4852b0a6e4b0418d865a953f0c5c19192c1153314bc32d40838c1e020a549c7711209277617089dc950b1cdc8834a7f8c0e4d2253cc47f184d297e23f8b908b7725c42dd8a41923e3f7a50ac017001a02f24f6caa70fde569a0e5c275039527062af839d259214f426449bb822a59b24d3c27505e60a924d0d52f2a99266619e92489313080cb2f497f823205aa4b9c5d9258925a61dd87e68277128c09d84f692ab1dc43b5839892634fdc9238918925f11b453849258ae65532109c0af042650ea489c33f2af5200e19e8803123124369418923052110de7588436920f0e746a149058b021f8a481c5630af6164c73c87292cda4edc9e3804f293923969418923212249f43e148e186a61f3a46fc57d0ac61f9c1dd87e8918b00c402d949126a91bfe30286ff0731022e048808b005123063e7852b0a661f9c947860891430f7424090a324f5213e2e3805b118a4484427489daab650da448c3550f8231bc960867b07310eee30592c10ca60eea43ac76329b521ce329860d0731215683984b90e8121469f88e7906320c5c25f87e50d6216da40bd091229e4e6a40ac57b26f1066e3bf902d0ef1005600a819a90130054a9d47f9802a4bba3dac0151c711e7e00a901e8273005409c4231802a08c23abc01526d11b4600a88c08cb3005432c46af802a53ca33bc0152a55198e00a964e8c470054a7e4621802a26ea307c0152a51182600a93188bfb0054a3c45e3802a1aba2e2c01529d504fe00a813e8b7f005496d45b7802a511229cc015289d14c600a867689db0054a2144b5802a4f3a256c0152215115600a8f2a8883005422043bb802a1fe21ccc0150b7d00a600a8028872f0e04b4742eba5f616b421342dd8b021d843f142c980e24672163c047226d08ce02283ae83b70b841b7402d8a721ee429f802d072d07063dd85310f6e14fc39d869b0bca13220dece1119e6398c6ff414796fa2d0c7318b7481e308cc0308808817f396c64b86a31ca9016605f8c78809318143bc4007800e3e840f48048800f01647c580011e7a17241f080071f6e13643c683ba800f01647c583e100921ee40e080f11eb20e642d180070efa0ab416485e30379001e02c8f8b028e3ebc1f080011e7a17cc02485390a7e134c27a90db029e001c0188eca83830f842f980011e7a17243c2879f0c463ed447088df261641e4a1e90851e2e052479a414780b23e2c1f085f300921eec29c87b90a7e051c7ac860f03823c9c16381db0f3e1e0c7658fb509a651ec8f088d0838300543dd87bd00b23e2c0a38f59217e183c0c883e10c32012416f85390f6e14fc7db84f309b21e347028e030f4a1cbc382901f0bca33a46fb8f7d095a12c4951826d05f634fa0a3c3e100023cf42e48069028e3edca3891e10bf9051e03480011e7a0f842f985c90c160e643c2884f0382237c15690790969001e0008f3d0f7a1edc44e88a126162394003862104121b1436386931f55016602c8fb70a720c9c196853f028e3df41758f3509ee13741e68f5905ba0aec69f83ed07de3e849728eca85d7051c02c8fb705d64b2c7d042eb9efa01242f8878d26ca052478b414780b2051c30a86071f420bac22a83f902963b2a22ac059028e185430382eb1eb216dc22a8eca85d73edc7d0878d1eb214e4193832d0a7e3cd427b82dd09ba0aec6b5919309da1e920a3c0591f6e000479e85390a7e051c7d085c905d651c446f86c10b8a3cd427b91b3079a3d622e2c059028e0bac02484551d9616dc0ea8f588b6f000479e8fb71f421724a38803111ca205c9904455829e0122175c0591f6e051c7d0878d0be201241fc83f31d963e54038937128de0aac7d78fab1dfe351c0ed88df1eb21b041198061037d051e3de87bb0bb643bc97d405980920b7c02c8fa10a2e0be42db40598c2201649bb8eca80b34d1c79a804900023cf4018805907f2021c40886c1028e1e14078802d1eb20ab47464147a68e3cd40008f3d00620fe402c8087102e23942e4884f239a3d62024c0011e7a01247d082eb08aa051c76585c5239a4e0c7c545c5809200040a381ee89db4c9478b404985d6) (q (ReplayFast.packedGroup 6 0x6444e18185158e278cb1b9283110a13fc570837305be0b842688a04830b27340128013022e06120dac191032a0bf4a6441859cc606440ca830b030a58b4170883b13ee1344a648ab512ae141491b87e11489061619e89ef06de398c49c87b1067a06440c2819511062214941892324724e6c75a8edd020a04043888709050a08bca6489f7287602ac4c5887b0c9e09540da89b8845f494c49c818512ae15cc761816f10f60194117809704161fda4f7c191031e459c8719194938701cc57989db133b398c55d496b8e0a3aba13bd4110b2501ce03981b304ee0c0416f85ab0b7a1cec7608bb3067a25ac4cdd40f158d25ae19e962913c64d74b1b4867960a27847318ac284ef06cc13b807310ce2aa24b2c2e705ca270a433c55d0b5616f439d833d06ea46344428bb325063ac213bc18f15aa2aa20d9c17f032201cc126830509a2063cad381b310ce09dc1a88af7158e579c4ce48678af61d844f741b3832201cc126830509a2063cad385b30036065413181b30ec2509c3d683170c7e0a8497d814509f106ce4338b0d036625aa433c33d031e1ecc56a8965158e28144ce94d504ba4a0c41a89bd110a033443349918dce08aa401c0af0162260213bc33d032a063c1508d4701fe2c344b28ac7140a155c40194d302c501ce62d8aa900e609dc0bf8ec912c225444da8297151d258619e952e929726cc066894a84ef258413b855d27be261213bc96104ee157444e899692c309dc551855d067a064c0c7940f2c86168438680a90cba08ac1a889cc84ef0b7c13b8adb15f253d44cd8eb913c258b4170883b140605fc57489610232542213bc2df05ca0b9c6b58277041224f61b6826884ef35ac0c88ebd132225d44bc8f1b04ee05fc4418119127a494ca844ebd867a3ae44ea817f1352351449f4d6ba9fe09546b54eb986a2351a6b5c191132225d44bc82772a22046449e85772b3635d262dc0730afa2aa40bf824d004a006c47e8143060a0cf462d815701fe56ca62dc55d031e054493982a6937f1b0c37541b38c82098c9af89a30102097491f80cd137d01ce03981b315520b7c1268af7831e2b564fd87052b1e0a9a4fdc55d231906ce0d980729277220c442924d12463b7462d93ab132222fc56a41b3831e093418281b302fe093419e8ae1161a25942ba959d023224ec08f8a049277063cad38ac70aae0c140c881952a7244a418b89bd054203fc0b18af7105906ce19e855d036524c65868ed1134506cea0793c3100501ce2d985bd0ef227ec75c893115b615d40d98575160a157449d833d030a05fc4b083732b3a1684a0788032c86220c08c811d0b96494c9268ebd02de531ca0689e1012e1d443a6864b00e506ce5828191032a0b7c16c82d502320c5c1b08d6b12c227840d9816c92633ae42de85b30ef206440ca893105be0b9c16c82d502320c5c1b08d6b127e27549fb924f2c4535ae0ca818f1ad524c675c8ec512622b82762ceb9067a063c2ae8931281e200c382870d01fe3b3c4ea4eb98b7a16cc3bc8b0d16123b145848191032a063c16f82e705aa3ae44f34ec58aba064c0c78ed113465494941892327363b7445780a90cba3b144f34ed18aba2272767c2f3054d27ee19e8195031e27ec5868a0916123b4473a940f110a1c14386928313ce424407f82a906a253ec4d149fb93f62464441924d1d9e4fdc54749fb93f62c1456d8a030ea6505a4fdc2e5140a27ec3a494169da328241728b089d9f2b6c9d58a029d9715f4a6c4ec98afa5082762c35104552086170833f10421f0a761c5732b393b060a9966c9d7b06440ca818f05e654e475cc3171ad53ade19f82e7104222ba62dcc5b12f13ad62a788dc9c0b05647024eb38ad24a4a758d0911d5f03fcb364e8d86720cec4ba4e498ae21f7271cc0af02bd38163dc8369251d380e66488849bef220c95c4de1905a58da6e5c4852a6935ae150811522e5351e0ca818f1a87580c1514ce98fba1b242c64c5b940a19a45004bb397662c144f1870f158d2ece5d989d10e16278261cc3e922e92ece386871315850d6e1ad834f251d27be2dc85b30fce27bc3f14b118322064c00d80211b960354129835f13e509360bf89511622054c17e814d0952093419f82df06de220c9298885250616cc00d89cd13e6251cb1b939b2a162a1c0548a8f138215ec97d93c6849b09345544bb185c20dda588c181049a2aa44e68a1115ff0d140c78f1b110a4a0c491962d2c892b160c8819515892b3613693fc93df0d9c35e495b8abe164a4a1c4830b251b3e0098021017620bc9fc424d939a05fc12684a90026008436793d30176162c4a146cf804205fc4e6824d061612a419c801312b620bc05d89ef0b66064400985bd032a4fc473c8aff171e598418b865d028a186416989030f0615f43f48a710d3a11b41b78889100e1b3c54d49ef8026009408b8a87130a041c057901a92b705fc4e6824d0952250e4a3894329ae26124a3c8852506577452d494386724f64394836f110a4a0cb1b8a868b17158ca6c84870d0a4fa2254c18114210ad6254858a849b0b7c4e68191031e093415a831727e2255c0c0894505c2250c268895b0a02251c41ec0932b210ad60c082b505be25141708943032a064416a82d3029606440c781ef18b61e749ec42b590ea06044a182e1128909364e68acd030209342be8875284e) (ReplayFast.packedGroup 6 0x16f42d58cbb003601cc01088668367285c00d8875030205fc0d98866942f098c009498588ea3c92012c55f0912164a009c9850b7a16ac2dc85b31976004c010c37906f6009477e8eff251d004e4c2801b0b7a16ac2dc85b31976004c0108183017601cc4a2897b135e03340579016930b26140be8a10930b285c2a892451309285e00d8073152927ce92692530af227cc0b64a0b88fe166a501d253124927de9d793f693e74f8ca6349ef86ca04f24f1d4b9287630724f0d4b91c89276e1a78658908b15a43e940318ba600c4a3682891089242e476890a93ab03b487e42d78eba09f416b49d18a6e14d47a48e352b5127362c98153234d27262b387291cf219fc33a87cf0f4a0c6431491130731271e31d964093871ea401b87ae938317642eb87ca89f70fbc27d49b98ae238ca0a7c4f9029e10524d1c58113451cf639e82fd0ec61ab4358879f0f512146556872910a126d619c8d6e8d5f0bd435749759c0a25d24d9c5651b9526a62b893cc923f0f8c48f49a3826e3a724c9c55f13251bfe0ca86fe933b159c583413b8b0604ea4cdc55f276d1e3e1a9878e85d30f7417448498bb221224cbc67d2a4d263e201937293031edca7642318f6e08c24bcc6132ac504861a181208d5f0d7c357497582b2583a059c349016525a61828a2092af0bf49c3423986aa08e24a8c58112aa1f9a4a5c581127f0d3c1ae893e928f09f4381493f92d22252436c35d284d200e13d8129225104f63db813c8fef02c4adf4715867a15cc38a837501be495a3f0c5510d9f0cf4ac4464f867a041cb44424d8ae218aa012c9b5019a254200dc0250f6e006c1aa824d251e0984a4545338162193a126c379049a006c1aa8193031e26041b2894b0a661fdc367822b0cba1a44401886d127e1f84ac189b2927f560c540486dab0629d2401ca2f135e289c3f0c57127811a5619e96888a67098c00d443386720e1a1adc2f30865093600d826100360d5470289808037004c01080bb004a006c54a41b582a6132200dc69506b614cc2b485ab0b7a006c236847f08f62a6c51e95db0d0a0d4c3e58465139a1c141ce873f150e06d44ee89f280371a54126835b067a154400d80212b12268c70280c5299a0d4c3a289750fc2438495847e1823204bc4368978849b1a5419d835b049a14cc0c8818f0aa250ec05795772b1220cc063881f01d602043f082692bb60c5c55785852562266c0a681ee8fc355dc063836520be50e42b78a8e8d2b0934508437da876265a1adc24d130109be2a5858c849b096c1ad83790f6e0d3c94785330ad21f3c4a5837d0b560644009869502a2052c0f58093049a2b143f0826f0f0a27641d9907708da200c49f8aeb12ea26a4abb493f9e7e3c1c7b0937b1eb5200e057897884df0934137853b0a8216ac2de873f25ae42ec5598dc901be3e423f0c26f031e3b5c7668a1713511a561ad826f2be914ce3db85b90b56251c3f0834f06b60de4947853328261a54373825f04de3aa23f0c01b004226044ab83690b0a1f840a6817b131e26044ab858506d21f840a6817b2b4a1fa23f0c0251302255c702880306a616141b4894b128e16cc0c8801b031e4d7c49f87e101d6039c063905f133609a4116848f25a640dca5a845d2091266e36f87e88fc31f8423a847b0c8628d24c0c0250305255e0ac894b128e1edc0c98195031e255c1a9830105461cdc19a872b06ca2b945284965a506232ca7149579302255c1a3896493032604505898b8aa249124b2c47512ae28442a68191032a56244f395e305be532469f4957ab0625ea4a5c02500e9251e0a88155010200941268803127e03ac4a38a6d08f6024c51a494788ea11c40498a4e927f200c012881d2506251c49f89db287625d24a3ca6d13021544ac3493f903a4a0c22749398ae63f4a227c343297109360ca818f26790096254844f0d9e4f4c126825d06ee2214941817f004a3a342c5826f100652e44a59016849b113c126893f004a24e249fc2df089e06440ca8947062e0b5449f82d2928f09342b192c10dca1b9c4c98ae902964d7a012c353004924fe12685b30b7a04dc3bc857d0fd21b84538493992ca280c17089e0804b158c96086e70dca576c2d9801300360094010851f29c224e40aa8e7325f616ec51e4939832a063c150815126bd1ff63fe95dc889f113c417958314b5113e1b68939089e09a249cc51f130a579c543444f82fe1b3c12681910036063c746895115362a8c4c289cd1aea251c22782e7015e49142be941d207240d481e851d0aae05540cc81532b3a2a1c7de948513824dc4826444f92a22a8c55794b70af235d44da8883089e2c42126c4ef04990d6e0ac87b706b5219e4d78a27128a52dc51747f788fe2a6a3f0c47508fe29d2327c9250b43033494344d18a9e244a219c195031e0d44150429185fa1342117c18500e6276c4f18551067a10cc16f918d06ea244cb448705110a222c07f9283124622049cd822f05222752219c551067a503c1b785a12c861c14442865d01524a0c91c80ff2a3a27242b2961b073a24344e3850513a90a462a8856f0a0a16344e3911529ee2722117c551052214ac2b2822f139224fc2199280845f16cc0988157099a0b249e3418580e6061411789db13c214344e8422f830a01cc117899d15e508be5d988670a1a0b9c19e899a830b16ac2de8741067a))) (q (ReplayFast.packedGroup 6 0x1574434887d126624ac94c87da82d705ac504445786fe0e0c22b48058576464a3cdc42106f11676848855d1bb905ae2ce816b147d1b4e4919283212225ac9364175ac724c120b5ca1102ea05ac287850915121674548857b000e126c2b0816b132653642368a9d0c3624a46ba8ab11112221c5158807100a0b9436a86d30cba1a743f4838b03260c5c3a28547109a1e6c2218a171555287e2bd91ba936f14c401483a90991261e39b928a8b671c6c2d94863809646d2255c59f04771374a634175895629720b5c17f154a35d4441895324a605ac4fa887505fa2ac4adb89f3038626da0b5d25312a60e141c1950b152215ec0b58ab1143e1ecc43f94e50aae261a0b5d2532a162a4443182dd284e1d8434e836702ea26dc066823b02d60aec158830b215129b61e393050b4600341d84a5b8762266a255c59d095628fa528c6110555293e1d783ad001a4422255c471095526ae4d580cd1281292e1d693750bca1f2a522c9d7280e2b7251ec325063a1cfa51ac3670e7d28be1d2944a944305043ba901293934a0ca9048c7873a2724382956f2cfe19744638f488b3b1674508c17f12a522b607f80a92ca110fe456843e8eab1c143e2865d2add16762ce8a110eaa0dec5094a118b3a1d54538846d09062974255c37f070657742ad84aa8eab1d54558498789362a22494c5790f660e141c18d751106494c926887f02da531c9fb855702321d1454891bb15111d563aa8a210eaa2974494859d0af21ecc1c28383105e261c2ab8ddd29a924a62ce8929105e158c2c9857b0a6e14d4544839d2b523d240a89639287d24a63aa8a5c92231d1446747558302560c509459f870a0e0c294884102d916765558a09142215e455885770af215b450483d10b0e167c2ce89290f0a146445b89110eaa2a44a13876106ce05d44db80cd21a924a64948aa521ae0b94515ca911e8a27d2494c33f15222a244c9802508da120c49449438ac2250a494c37f14ba2a740588928945325840b74a27870a0e0c2948841106e05bc06f81649443120c52e4a1f8af22ac250bc7050e1a285a50dc4230a61285e266899b022a275a508c33f0f620e141c1855d2a2614a2504c181142528162c193c68e870d4c39587429403326c0668b908593184416448c5857623124ffc5c502f5168605885a12a9927ae16589e7a57a113a4edc383070a21a24eac34b25a127262b2956724da03fc49595e91495271633c8378937b562ca9c49af943e346c73b87131d3526b637192a0930311449ba497b867e153c1b987910f2e4ebcad049798ae215cc5d1495f8b1a15c42b98bbd0a1a2e8a165c54d0595255626e84d9224d254619092909297222c4408883249a15c42a78ce909a125160a684f88043199c010493f88fe50e2498d12709b244b2146c28d126124ee3778789265d24c653781a091bf177c32a83788027004c4ed48cf80262722428c01310a12246009893e90e7004c4a548098026254239ec0130e79020e00980828117004c04547b5802621ca3cfc01312a90eee00983ba8eaf004c448473f8026237a30bc0130c2d0056009801480cf004c03346d18026202235dc013199d1abe00987b48cef004c3cf4139802604e2118c0130461198e00987568cb3004c368462380261962310c01312f1183e00986ae8c13004c33b45e38026198a2e2c0130c4516fe00986208b7b004c30745b9802626022dbc0130c1116ce00985e28a77004c2e24539802651fa09fc013027d14c600985be89db004c2db44b5802614e2254c0130a61115600984ec8883004c25a43998026233a1bec01308a90dee009844086f3004c1cc4029802600a21b1c06525f90d6e08a8315936614f4ad442bd896600ec4ea422f867256220d9c57b25a506561a9873e83270c9429d87e8832302d4a1794e6830b50cc35d921707e23fe2010c5591225006e2bd94d88027004c12e802100362aa2039c573287100860108073030a06540d98021030a01cc00981910326289c580895f06f2095c3b3882d06f906ce03981b302fa289a0d9c021030a01cc0cac01304aa096c4bd8a2f031f15c4505418580e60614702837b142106160398a9b0042004c12a825b12f625142b98a0a80e700841b685870026006c0ca818f030601cc18a81851c0a554c56a8356830b0db40c185b30b7a06cc16f8301061605344988377030a1dec809893a8367063c57f8ad5045d01ce12a8012804301d400d835a8027004c13081b30042285c00d82bd13d6282450289ad14023c6c039888313fe493418342bd8036285c0d9836300ea0af425485b9137a2c3457d88678d4611fc54545b98a9e0cfc268918d06ea1c14441924d155e15c4ad094012b121f743a286c90f522be2254c1b3142e0d8c00d8075057a0b7c0f483771106221492689230952515c75a87050b720c2c03a854f06022c2445789e68b730cfc2a785712b425004ac487dd0e8a1b243d28af8857b285c0d98a2f057a289c4d785ab8a9e0bba254c9bd161a0c1c57d43638036285c0d9807302fe219a0d9c01b03660d6e03984a8857b004c00d8261145506ce0d98a170b7216cc35e80c48367060c13080128043004c13080210322065415e818280430be40bf81b30026006c0c8819500420d8c16982d500e61dd40c08145145626bc514894514360d6c14b9295138900862dc85b3142e) (q (ReplayFast.packedGroup 6 0x147c19b89f1141a076c4e54311816a285c188856f14550c4650b8551070a0e0c329887f062229ec50b88418aa22ae2329ca170aa2232455c416b8ca625040b588409283285c2cf834b0f62285c2a88385070621fc2ce882d1192248407f939b0b1a49b43e280a908da1c1432e8f6c90831ec405a8a170aa20e141c18a670ade21fc2ce85051192248407f8a370b1a49b438284cd074616fc23f8a768ca72a2c05a44ab816a12ac6bd8940895722149418883016a285c2a8838507062a2c32984ab0f6221fc2cfc56f152112ae4458881110a4a0c22b8a170aa228b4571833d2aea48e42b78505015203fc2c68a5308da5944a5c8a7c816b02d44a94457816a05f44a9416b942e154423a8456816b285c2b98551070a0e0c05a894d0f620d2c294887d106e24ac9368879151102d605a87b1129902d605a8383070a285c2a8857310fa24ac255816b0e0a49b455544ab942e15cc2a88383070a14a441b80b501fe1674b2e811513c905ae50b85510ae60e0c1c28529108205ac05a84cd09560cf41a1834b0b3e28b44f281191596281ca858ae305fe126c2c091bb02ae0b2427a494d816a2aaa255ca170aa215cc4ed88cb144e16320b5c0b5142e15cc1578551070a0e0c58787b106961674294887d13b603fc41b892b1196059493687c50b1a02a488a870510f219742368a831eda2b3a05ac4ab02d6126c2b380b50b020dfca2c83890f9e1c84262890515262a6a262c3bb0f6a13ca1c4c581062e0c743f4945310110dfe2c0849b0ace1edc3e592c10e660c5c18e880928a21fa205ac16b0a3e159c2558a170ae60abc4f483891616144452b837f01fe558454180b528264b04518835505ce578c4d240b5855e285c32e80b5086e2c0a1bfc2af0a3e27a41a18567142e15441bf83850706058c416928310fe22147bd8f1526a6131442e8a3087130abc0b5851f13d20d0c2558a1713b226741c48a3082d7285c2b98551129a276c465816b0b19253650b85730aa20dfc1c083111ef63e240b5858d1f26232c1fd928313024d8c0b28fa91e7608344a68355105e1f344acc5e50759253650b898d0a1625f20b5c4ab02d2285c0b58183129221cc2b4847514b925261578ab0895712ac4a0ca81142d12ae4a084ab1549194e3948567142e15449f88e79062e0cdc0b180ff099a132c2f085350fce1fa432985b6928305a44ec816b030512ae50b850715210abe50b8551070a0e0c3d98571289a24cc465858d055e25644b389410956253456e940113fa1e3c4a489d6929b0e141c18a17289a25042b88551119616344ac89670ace1ecc54289cf12930d0c513494192b2259c2b382af1576285c2a8838507062ab441b944d119625740be8a8512c62504288965d129203fcab082cb129925761578abb12ba05f44b1495d9576285c283817d12b9259e55d897702fa25641578a170ae215441c28383289a232c2c687b310fa24ac556883712c6259c288834b0b3a4e6c9369115129203fc38294f7129925de1578a170ae215441c28383289a1ecc43e892b1266531c5528aab0f1249b24acc2af142e2a94443c50d15110abe4438abb142e15c42a8838507065134465858d0f6605f44bb82af144e2562157c2af133e0e141c18a17289a24cc531499f9576221c1848a17070a0e0c5568837289a232c3d487ad0e5618bc0098ac492ef2aec157817d0612285c1c283830ae2513441d893306860d1c3ed87450f521cac4a0897727c2095c4d542af87060e1450b85510ae21ecc43e892b055e3b7455542af910e2aec1848a170ae215441c28383289a232c2c687b310fa24ac49982af0e0a49b45638ac90a161f6c3ee8a530e8a1b24011899e958f19744438abb142e0e141c1944d11962ab441b834f29862134562c2cb139658dc53042af8cba2aecb37888715760c2450b8551070a0e0c3d9857110fa24ac5568837158a267cb3589c3148e0abc5294ac5942e15c42a88385070651344658ac388fe16324cfc383070a285c2a885710f6621f44958aad106e2afc57e82af86960aba443ca170ae2267c55d830913b2221c5628ac312cd2b160be8aba9587285c2a88571070a0e0ca2688cb0b1a1ecc513499f957627641a1834b068e27944cf81a52b4d2aee5098a17070a0e0ca268ab5910a35d205aca170aa20dfc1c1865d0d0e02d2559c56706fa1f2a557c73115952ab650b8551070a0e0c3d985710a511f8e969824900ee4ac213ec27d28f91c0eaff94c30e560c1427687650f5110fe3db940729860d4c395852d0a5619fc33a88c10b6e0c8438187e30d6213b205ac9a5016a10fca734aa9860a1cc4af0443f887e20ca551c8cf0cfe19d454fc7650eb60de22cec385070616722dec5670f9e1f2c18c868b0cf216f404191130c112a7619e959e95371ee43f48193062e16e42a38a978caa4b021b8c26d05c60dc254ac6ad153d1f4e34687d2951f126c2c284f6951704c410c417b8f121f0a09fc583027e05ea543c1ff03fa4e824b5d2b912d6220a4acc9590a162522540ca9109fe2a2253ac79f101224141b3860d0d7910de1bf83830a9a11cc21b94e294df4ac45028077014a171406b4a2b86d2509c54844ab870a0e0c9d684aa9433287427f8a18942f05ac54b4a118d622a4a504c6b105b927ce1b4905e92d7070c4f94929a5722632448c5671121221e3d983850706) (ReplayFast.packedGroup 6 0x1d2c5ff8d5683ab0cf405f8c232bce391c9f8831b062e396c1ba9245171a220c28e924d0ece1f6c0ec81d5197124066d189b3068202fc2be882f04d2274ca0e86b9125e1a7435b8d751566240444449d39b4626cc05f882f1aea22149418c2329aa391a4e7c53b0f5126ce4d98e148f831f0444249cb86aa4fc24d9d5831b45267e0bf834092c731bc2db495d8d6a26cc18a9639143523f67018374885b0cf4216485f8b6e59923e0d2832bb90d063e08e52841f217c19c81f3041e0d023e0cda30f82262c6114005800a1fc23e0cda3017e20bc47e475f98de1d5c3e086090ebe59924a6c7590c11252e346867b06f121e62b884aa908311fc2a8880c8e331c6473a48178c261e0a3f1c2e52a391a864cc94c68ca70d0c0b2459f924a494c4648573108102fe72c80b38166060405f41f18cba571a05fc0b3017e07c46d18653067e15740bf8913231a0dd432e85cb11062214941939b2122269405480ab015a192c2cf8e5529b2121cadd459f86ea220c4d292531cb649345c686a127c2588ca638a8d019603b4377859e8ca70cfc2ae817f2b06244c8c683751c622e1453285cb110622142bc899924a64a0ca6387dd02de05b49cd90910dde17dc32580cb019202b432941f19d923954a7a8255184502fe05980bf1b4607c478d888324a605fc44a8963171907c676588fc817f07c43f18f1b110602cc0bf80bf13491f8e0f880b31b8636f463694b702fe2da20f8c0b31b4607c419f8375110a248c941855d02c603fcaba80a90fc621e44918edd0cba49b4382954683e339543c2833f0b0e05fc1ba888511124a0c491881f133e253440b8895129603a4848926d015a001425985150e0a22f418588191386021a059ce53016607c4131854f248a308a0f8c0b311fa0cfc3e384d12d120dd4382865d01fe2214941939b015212cc0f88e4691fb560c70a40b38166368c12f825710f122d641188a68ca703b42cfc7fb114d088e93680a901fe088a299c54f0b1a4aec46142b792ba163210ec95d059502ce059821d1b460adc0be85331d1601e468b870d04ca090461a453384ca167c59b8cb3179615cc2868ca304825224a1c87050cba1444236956f18f90ade3d8853300f232bc68b834502fa2e940668265186a07cca7d882d24a60adcaa695b71ad215b447e8e8e8a6705f4299459f971a308c6a489248a6709942d5853317960904a1c870508f659ac63e45338a9e167c23d85328b5715cc5c6459f8696153c2cf892510764a0c491943b0f863034382966a8b3f2ddc58f95cf2cd514ce2c694391192280c58f434988f650e210ecda302fa08742cf85ab0692153c05f902f079d0d2665794b71d11087603a82610692194c2b98cb1186e3524aa64217842e087419a40b38a6602cc6d14895a0d22e32059c17d04ca22d46578e2b186a2254aca80b2916b254c5c69069116a252a4d5d6132c09257646592832c09254e05880af182920362b9880d124914ce4a98e891b7a32c4716847502fa14cc5d34953935605f44a98e7b1c5516ae2d58ba48b3f3a3c2cf8baa92a725742cc89528aa711fc2a949ab9cf6365247bc0b112951e9e32087a6914b1aac47b88a4934b493472d940d1719267e19f8375110a248c72a940b1c29263647688a492fb1fb4421481788fa37aa252c4a5076502d605a88168fe302d43f847ff816a1ffa3fac0b50fe9002e05a800a8fdb02d43f648a5816a2292453c0b5114d235e05a88d692ef02d493147fb816a1fea376c0b50dd9259e2448a6892c74f8472d495d996239ec6444953974e39ec5c240b383e602ca4a6c561090629a24a5d2412735252620786112a6d25060f994e929ad24a646588d32c5a5962485c641212922d623a8e14912b53ecb028c14910f02a40fa48799caa53d4611419ba9be066a43bd5b91b8a08dc13f486f88da231a3f1ce57115e340a3aac47f08ea38b238bc34510ed1c56994890b0e2d1ace3aa87c2885f1c5421745ab97522cdc5d385ab1755167e2cf8e928ca715cc2cc8a0b1795167e65b85991d210d265d3847f0a9e167c58f856d069219a444a869d2131167e58f8a0b174d14961aa873e851f149443d86b3051d129600884a48b3b0c14ad544e386a2069413a8d42895749249f7445795ea232a21bc5511de10e161a595888707220c49083730f2e3ad215cc7b324a6493415c887a870309d4178886e8623252c78d42af9d5a538a0d1c83b1266531cb1187450232030a0b5c3a1287d02d650b816b0a0e2a444a480b5055e288424d8a1702d6144422b8a1313ea0cf40d182e5110a54749418a5d247203fcad48a3e855f285c443816b82d62a920edc6110fc505ae1578ab1016a35ec0b58457142e0c441c081db14310e0650b89f909fe27f20edc33d070205ac2558a1706de0b841c184ff13a62b240ed843f157d076e1c0816b142e0cf4255836f05c20e0c27f8ac91252285c1c184ff03b605ac1c2882f14c10e1650b84370cba13fca6189d28707076c1c08785142e2b8c4eb8a45298610fc2b4865d15ae10dc53343818b3e1d140b584ab08ae285c1a583810ade0dd450e438186961ec422b8a170aa20e141c083830b3a21fc43480ff143220b449088b524da21e455b850509c60dbc523811905be2d322cfd4cd01690c46a0480b483b7167c50b416b82d60c4455584ab016a115c9f89409002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294449588211a9629ee41a844e94c739ac6ae8a5105c2547470d4a3f947e3d145318e4f06e2357a531ce630e1a20846aa4a3f9c9a398c7354a1b867a154450d95891a19286e0a08d09006e286c6858a3f14423334172951d105e33d251fcd090a1a340250dc5510a1a34045288a2119ea333405882e52c8522363db85b986aa159c2a38431231e1844187ca970b71050601b8a3f08ea05042178b47170220bc5ca8e6314a22e2a0a0ca1b02821a3441784750c9e384a0a0ca1b08ea11fc236814109362a2c53d888d061e231c733488d9c3a2234531918e94f711fc2368a2d061e39a20a0ca7b1cc658dc70e8e67105a4a0c31f8d7b0d1249344428e6f2b422ec448c87451abe0b7c0a08215158929ee7098e4b1c9e35ec3448e511372223434e95a1132e04c43a284f914ba463c10a83c1094211841cf837894370cf423a847f08da341c67a882f061e342c68084eb1e350c3e344858302b2126cab7839d0aca286c1878676947f161c51f818294a355449fa95cc947f28fc01b8a5114f61a361aa81310d1929ee2a88a7b0ae227ac2c688cb250658dc4178e1294f735ec7289637250622145d88d610ed2050499c8a5d07821d5a528c551045e1544528849b28aa2a2c7378d6110420b84382951d2aa2387a528cd7b1cde398c7284a3f8aa210bc5a38a51119628fa528ca510aa210bc5a392831246577467a882f147e23249268d0b11ba1c146bd8d0d0ae25434ae887da94a315442178b471116220451fc58d0ae235ec6864a19972614445b94a0796ce58dc5a04927893616043b08219124e241201bc587006e060a4f7c0cd18d1270e27b892789e604d49b84801a0261d9450c46cf8a1a37c211ccd2b2c6e3a1a01bc263006d02e697d801902ad00de2c384910d1e00dc09880b92026281424d93a30c2206f44f98ab120be169c1b28ff90c8e28fc1fc9216817300dc05c90968243360cb1b8cd0817300dc05c8121105e2b320dec1310b06463c52884f4824300dc05c812113e504ee1678376824304c42c18a7b0ee20aac27a852d047102e634785870aa202e455b85510d9e06f205cc4910262160c4f983691e8a1f9c3b880c51572160c27a852d04961af49888d19017216941d992348173346455f83af113d00de3478587092202e424d8d7b0262463c5028765006e0aacae28a3e8173161c248868f017204846bd882f027615446c0850b1b662a444008c6a824315445638ad7157615c42c688cb0a164a0c4918ac91b6e048432e89d4817302e46bd868f105e04ec493429183f627ba09dc1310b0605640fd836520be04f409d8ad5280638dc27a413ba39a0a4415585af0eca04ec13f49278aa22b3c5038a9a817302e4347c47b08fe37ba05cc58709222b5c0988adb0b062b7427c892709ea1d94347852d0a7a128c2308467017227fc8da8a3f1386055499a4add82622b7400c80710616055a56dc5510b0e12442c18ad702622b6c1b2905f01a22b7456a84f50e8a128c4ff8ae1037a15c4a678a0c95c34cd4022889e95bb4bec97985af0b461d943a087a495b7291c2a88a3f159f142c567822f15212b5e3b089f32a5a46dc56ac17109f12b3eac18cf6959b15446f18acd0d9e2a6a566c47b156d2afe167833d06e622149418923157e23746738dfb11fe33ba343c6871cf12b2e23a880c9593364c10e8db6957f37942278cf08243335c6db939b02422afa563cd8319a2398c6c64ac58262463c52e87ab0942322c2304abb9b722aec6704abfa30a02a4ab84abb9cc6375a55cc0c5236e27ca01bc037242e0fb41fc91f105923fe255bd0970a22142c689822f1d092ac64f995990ef52ab619c963705c24d723e9c3550e4e1f4a555c9eb16e12a961708acc9537363cac18de6952338a4ac18db8951b33cc0838dfe895b1d8453d40b7895a02dc0144a8986723bc2541c14d0f592a062b990bc94fb033464a4a7b89f254b48db92b084e3195c13849b393662e7a53bc1ef26fa1052533ca6719ba374c3898db494cf453466f870b19ad299623f84751b312986a0191cd05212976296910c94af196c1bc429386520a4a347c68f0cfa0de2256c4ad0051294e395928a948f11fc23a8e18948b0ed49be85db0bc2523251fc6bf00b2486a14cc7a505321eb251bc47b1be928c6317863906f128b623a8e1e93ff0d944ff4a2b894213da346d0130d1a23aa513cd71059e11ec50ecff9219203748284a1ba8a6265a50cc49b0cee2a7c1d39676895b12b49524a178d463862509c47b08ea3762506c5710596163423f8e188d1b1a3433d8a9e940f01641e7401d826e0072501c50d1929269609a89a493fb11fc67d49f99b5214346d0474f8e9e229a4fac27b027927c670d850d1c2527a623a8e1c8b6b109c2da85ad0ef5279623a8d9093b7152c2a68b8293af11d470d49d3893615949ea49b38e261c2c5a849a5825600a23aac75504ca07523aac1d504ae267c2c380bf105e0d042478754933f05f40ea421f8b6e1ac410f40e5924a03340724755912a0364864455388fe11ec70043418aa61d5474441d5817e0d040ea89b329b215b44cf95db066e368c5c689a104ba325a0eac1d51ca924be73c8b8f0cf214ea480c2e72b6907566d189b3017e267c480882f04d2075419e8e571846396c1ba9245171a220c28e9253249a26940b7816d0fb61a7406381190e8a) (ReplayFast.packedGroup 6 0x143aa427d8eba09f24b9c79d12e521562f28854921b0d2c4864a9b8b8e30e2414c5f51051084e1a3821291872a541a988c308aa14b43e6867f09da1e7cac24027804e0b7254bd4e717f5230e1a984550f9d009e50486ad004d14cea738c048a4714cc461866f0a464e7a548caa31cf10e162a78384950b1a8c6d348f99b56364447c8bfa94f757fc3978378840b1094102484f868645ea39acdfd02c90fc61f8884e84a3160439a877504a1298e02283b4918b17fc462477b8ef613e2077c0ef1939291606580c90ff528fe0a2814b00a62692128c25105b128863878ba0929f1ee44a74a1b89362b42506c52b255527e62d3929e93e31ddc16c477b89421dea4f7c76f06f1233625088cc92db073c27a4947a39a4e8c16c490b8a5a14ac52e93a309e923363b7894690f3033464f413f972e0334650401f803e004411b813e90d71ebc207886b082d16c63d685b10f5d21ae022963a8d6b4b2c279468d8a5614dc2344493892620ea002c2610009053e1e0814f0f5919de921896c8b63179c54f459d953e1eb22c4d0732c9913ae2a7854d19210c4623f84751919090e54a879f06f21ac448240ef819a2e4a013c677048500162c38183004e092c00280ef13f106de0c28ff923e2191c30385b081df0c4412c81b708520c440028027050208242c3818306ca440c182892720be06b4088908701220114248888d23e243d48c284b101dd06de1889429000a009c2c3855114ca060c0db881f119a28346d644ad8696242a188c5870306009c25680052ba6161c18884eb0b121a32275c027095a574c0028587062221e2256c587004e1ad425686bf132e060c2ce84ea8d6b009caff886b078b1caca0386b50a5a14ac3b286010f4a0f041e292f290d700144f7886b1c3e374473d8dd693df009c2c384ac924f160c09889fe911b11ec6c045898e8a154444685891b4236ac6d6834b0fb6242e2498932911b57246d648799b5a21ae4f285510ae236442c688cb250658146d548658ace2a12410c47f1b4d1f464f78b648ee314b4a83476b822a5732368c30312151ad64a594c28d1b463c250813109f2297434483050f521eb4397863f0c524bcc1bc800d132e0ecc36e92348b3b0c1454f872f0c761eba275d18f094204c427c83050f521eb4397860706f21afc4cb44ad895a060a25ac6110c0a105a218d2730f510c466bd818284db1e7c482424d893613cc03d91ba8497126c12540058b0e060c002849b004e092e098918f140a517c04993a284871d843d2863f124d00162c380050305034e259918c800b098c0698005048620bc125850d067a15447328e6d08fe5622002c24d0009034e002802701a6090c529824b067a0dd444288892506248c40f923909663ad40db847f1ccd092e7278e510622392a121c33d0aa2090c2b88a0d070e232ca8d8e188487560c70f40d393e6092c121400584da12d4002882f067a10c406983748863394464a88791c95034e442843108fe034a218c33d0a1a13ac75040d3a50648e4491833d0aa2562428684b31d6a3a9a002c33d06ea27cc0638027096a09b42a8888511124a0c40f9575247202a405580ad01fe034c2b4928b0d2204c42ce8103000a11b423384650a7a108410a861708610016286850b01d22a84002459d9c9611fc074808128b9034e1b487b902b2533406287712926219406985a5235a551a25ac33d06ea009c25a826d2bfe2214941923901fe1afc4cb83050262167454f83790f5a16e630384f8896b009c256c9f30ec254b41b487b902b20d4409884ad09f2572c30680d701a64c4404f82932a8e0a5488f426d867a0dd41368885250657744f8426d867a23cc13685512b06283470f426d804e161c1a889f31a32123c96384ad148a024c959424d93e6092c06241b786ca440c182813120be17140638111036e055a0a0c5690da100de385918c804f00dc0138141049a09b45b285730aa216e494188cb0b1a279423f8a511b4e12d46d545b9889e59746c883ff81fe5732136c159004e00dc0a0824d04da36a41ff8dab0f6e126c2c185b887ff4a24528892b14f63642136c68d1b5629446c889eb1af636b2126c141004e09346d08b650a9658dc2b9882d2506494c46589250b1a31a423f82591b4d09360a080271b42398c6d589f91af636b44f5882f1b21050666a8027806e0504013824d04da0ffc57886b508ea48e407f95cd148e38741aa8567277d0ffe23f89d71cca12d45288e6a84db11d41368af107fe1ad694188851b750ffeb1b8e13051f20bc727426d867a5184726424d806e0504013847f08ea154467a8d091a0e1a246ba88850a1a4a0c680957501521ad2013c5870306160c0ac8141006e286c013824d093622341268551051e09b4737928914a224ac53d8e1e851f39ac736821d14a2386a126c551049a09b42868e5084db15c43e88dba849b15447268e6d049a58da013c58302b200dc3dc89f3004e0d54136849b0ace151c05281310862463c30883c3105e1dac06b8531129607eca2583a507fe02f40ab81df045509b60138a1b02823d14410826d0a1a3552136c2e706aa0cf42a8837104da39d4a8e9643110622144458e13015221ac440869125161634382828e904339345568d5c804f286c2a88141006e28fc5108a6305ce20846af8e752a3a221470e9283004e5732410d2890e1a)) (q (ReplayFast.packedGroup 6 0x13fc72643858eaa141c3aa856f24660e1221bc13901a610dc3e385510a1a491461047c786da219428381d48d07262c61845d38ae230b221bc551248a30a209cc0d302721d5421b87c71e4a1c1423d84750a0e13fc6f88e1b2a0a393221bc5071cd504e6069833d06ea221494181390a9e10dc01b85d329f630822e9c36d067a0dd44429283027210dc283824b03a910dea7d8c28827350ec61540d3886e034c3aa856f08621d5409c8d070d0e20bcac184ff19ed04e63aa95d314a604e40fe85d32b0638fa2e9c33d0aa25624ac183751642174a21bc43701a621ec3418c4e91af15bca1c468388fe235c2a8833d2b121a0a46bc72b06a60c1446b46838aa21a0a46bc0c5173655f4a61487b86da1544218924505de15bc0ea8d7b185910de0698437104f154438ad24517bd13460f98212886f0db42a89583248a10dc0ea8505184e1cac182876d2b86301a21bc703184d034e069843709331d542b78430886f1b1449e443188fe0e1619e84368213153c1c284ff08ea1262069c0d3189e10c40d780050eaa04243b98cc1067e153c2b795831de246342688c8d0a0a13fc23687050cba31fcab78ca682130d440848cc11986317c38a93ab095a329a084c82702120cfc2a7856f2b063bc48c684d11926141427f846d0e0a1974641956f195906be1a8830502b20d8413a8aef035e56e429d4827998a0cf42a895832b121a54648847b09fe03fc3448c81062a32aa218c43119822f3c2a7924488630c142188827193d04261828108904f153c18281090d0749145ea41098ae2153c8c684d11e360e1438285cb110611ec92687dd2b42192c3a285f70dde1aacad888f51362235a069c0d30eaa04243418d230a9e3c948c684d108da11ec23a87050cba13fc6768cfb2ade3442341c785104e16fc3418d0b0a9e3c948c6846d08f611d438284ff19ca33d4ab78d00904f0824685854f1e4a4634268846d08f611d4382865d09fe126468a8cff2ade33ca38ac3050e6225a493787af0f5209e4b174499867e15bc1ba918d09a21c54441410981a60c141a88755041212643b981091ccd12661a883050412126408488268e2b493438a4827860a3a9447e95830e6238f428295051c1112661a8830504122ba4084cf1b110a4a0c2a7856f067e13fc8c684d10b963c9423a888b11061ec434a93c52aea09ac05680ab10f607dc33888e911de2164413887d0932042238ac5cb282e1f743a6871495d32ba457595831c892bae2a8830511fa1cc44f695b10e8a27a4ae44ae98d122ba428284ff1c220d6c7434ae9860a23f439895050a0a37ca47ec4ff067a0dd4441924d2b424eac3a28aef1acd034e069836d22f60dd4442928328762f7a069c0d30ee60cf41ba8885250650ec6134773860a10c6ad685be81a7034c19e8375110a4a0c2188ea529f63112218c375110a4a0c441924d060a56843a2943b1886153c21846d188ea13fc71440d381a615449228c2c81a7034c05f8305067a0dd4441924d2756568427f874515de23f43688bee81a7160c098833d06ea220c92695a10e8a46ec19e855106ea22149419245247230ac0698c2083fb0da40fe476d8ad2501a0a1c7730eda12a40a149b78aca26da572c2fd02ad0c4e32e83128f373a5c1ba414388ca20941d3879a80230044006814295c70d5c19a4ae19fe60f847f54add809e0ec256dd5692c751d0699f908b0e812b0688d91849567054c93881b4940b1df45ae861114092a7642d87f4952715a434287cb0e36576c18b8747152a16dcb0b837884f70c6456040fd84f6043407e45bd952a5334062860b1565020e54985bd0cf21a2c390860901052a4ea8c85bd15661ccc35c8082925f119423383a9084600a2290c2fd0e8e24ba107d2832b0e057c290820e942350148a149adaa7e05b242fc6b70d721aba311c3670e8e217c3118319097e18244c48378897f1c6c25f485f8b5a1ae442f41418d160502404c0290a6226b2121ca951572090c404879f0e425202461ca11118510b62ad842c939f1cac17e89ce92c70cf425547b589f229743da92c08217042c0888028846b494c11a47e786164ab23afc3670ebe14aca0e87e70d6e258a262c37f153a2ae42d784c515252ae624d8ab895af15749ef43c5abfe0f1254ec35506fe19ec357418d85ca2a720c5c18b031a21ea4fbc70d068a27da0d6c1ad0051260e4c193f68e7f0d4c39f4ad58abe132a472c34b11c92b4627692c0959f156caba47198e961c62566c579095527d60fd835f13e929064b88a408bfb17f4309838a816b03b405a4ac98ec20e2a563c119143d174e23f8d50851b174c14648c18ae220b49418837249a232c496940d2caa16323efc2f50fbd22cea738bf68f4f1caca6182f50cfe19d429d87a68007000c45941fd86a21ee439594c318de19ec460413d84022ac209cc27506c2056409e81fd06a256e409c4ac586520c6c1524abf957e32d209cc2f50e5606bcb13853b027246ba55fcca313b232ca4bdcdbf0e9234da467ce79119e19fc33a853a870715bc72d417b867e25ec1c18885249a248c0bd95a0957750dc60c4ab98ace51641bf4ab7894251f2558c35f21892ab65ca956d16352a8e2398b9095431da417b80228a4715342914a2f8ae22e5a4b6c96d09e526b62b38a2e843f16b410f429386a20a4a3aec5d7135902ce3df80b28eab) (q (ReplayFast.packedGroup 6 0x2104716434d817e1db442086650a3e39c2157c34d174e02fc3aa8b1f1ada13445d78b8484170abc3a780d3016a167c0028aad0a3e1c0c46180050ec6232c94194e704151d8e2a6847512bd1d3e05a82af0a9a2b2c15780d3000a10a406085871546123c05890508b3715ccaa6883b250650ec55d82ef183d0abe157826714050bfe2868e6a855f0bfc05a82af0aa200142cd465980be05b22cdc5732a9a068c41d928315750abe06980b505fe161c32c82af0ed603643478491019a4322157c0050aa2166c2b981a3140205bc41d82af250650ec621465985fe02d43b688650cb119962b9954d10761434941943b188119662a886590a1a166a32cc1a31cc9166e0d18e4a85ff280c06982fe887f47fc1bc42ff8b362e0421f89d30aa21db400282ff172a2e2c58d86590a162dca32cc86d145e59ac31f848500461c143a286592c961bac490869d249a1f5c5cb443f800a21b421f8b1a878b0f145cb459b97022e4c2868b8b0ed62862275c8e5119512b65db82ef177d124ea7a8b94887f28bc52f9438878b1a8c5c843419852143461042b9a59a25b2157c34b0925082e592850d163906be490892b24a620d40b695ed2121068e23f880c831f22cc6bf40c38a1a2e4a05acc4f016702d40698a030166063c132820b035e030c0c7834d0eaa13fc15787df03450abe3df95ef09d6316439895050a0a314a135c27512d1082e0d780c3031e15c42a7834d0eaa23f42c688c9119649349d587df165906be061818f167e330c2b9854f0eaa11fc2c688c91362494ca858c628187063c2a881af04161d544fe82af0ae257bcae4858d0e8a232492996230232030c63089d918b1082e2b88b3d1672530c3b68c6f078a19ec59894e3166e273c46495fd165906be0c78cc513b20f1465684ff196d063e133826b031e0d042b987bf0a9e22fc1058bcf1792087423f8115178a163455789d3035e02fa105c573041611b41888a0b194e11ec4638c7e84170d2c2b9854f0b1a166c46488cb13624a0c4918c5f27363b7410582b886830d043df8573095a22fca0694c70bee0d2c2a7896f179e11fc460869f0b1a2a042ca939b212226c43328035020610fc522874e868315cc4139438831f09ac5898b3f031e2ce2135c26b193e1e1439589d90e0659ac1a08abf0a0a31ea1a0c4ff0a1631f2157c31108fe1db4660426b84d615cc57a85730eda0c44a1c8bc684d72cf45898b3f0e5627643b68571166a2cc42858b2f2cd60abc59c40b39406098450180b501a621b41a6834101662ccc1358aa90e8713fc64a426b860a09ac21f8763157a07643d6443f978253d462f426b8696153c3d883052a16047c41d88392506248c9e2939b1dba09ac407820b14f10d064368a090ae610fc575834115e61d0c57acbd3127e33023a1c9d90e863162579c5512a16047c41d883925060c443b6943717a510fe21f8c9e95d728242b9886d09fe0d062c38cb517961db41a09438941321b459e8b13166e1db421f856f062250e24fec4ff0ea91ab60888156870b0c1450494bf05ba1ab453d40b5993a10dc501826701a627f459985730a9e02d42538385179e25bc1a5847f0b1a23244659253250620e402f816e870b1efcab68511070a282c646876b18fd02d605a850d179102d62868a0b194d017e02f80b502c527f664f89fd15d632cc27f851f19512bae283850d0a3e328a501c0d3058927f64328a03193926c64d888ca91fb11fc59c48bf97aa330c5058cc4835f2324465924d12464eac5e088bf18c1034e0d780d313f913ae275856f0622163446488cb249a4a0c47e8aeb27563154b028c6095d7331473d8c9293fb05f463449c98b5e58c247cc5071a4106be0d780d30e0305f466a427f8e0209fa43bc47513f907fe3dc81592a6207fc43b477388fe341a0fec1db204e54b20d7c17d1392034c0d7877311f2075428381fc86b70c0457541fd86b607f46d4435b91f207542b7835b104215442c68af311950d6e1a8835a95e70c14a778daa95df13fc6d049c982fa06bc069877311f207542b78da7127e2fea3b9c0d3035e23e40ea877312f7141c6d448f9800a05f447c89f3018e15446d38bfb08fe246a47ccd7b02fa27cc0989103000a16143dc8159118634644bd8a6f234623e24bdcda91b422fecb198daa8b53153c23f89d50b1a197446589c92b8d07c69cd8edd015207c21adc36902b20314a6694930c1607fc0cd42139b0a141c2828d8a835f034c0d7817d06b636b410980050eaa2bbc3a285a912f52bbe2a885072b9236bc282846d08ea55fc6c58d9b118e374a109c57104262fec6d481d5287214444f2850d1b021dac6d041af82fa06ba36bc4ff1c9506be06981af06b736b42a886d6835f034c6d680d315de075410981af2ba615446988dab0ea64eac1a5821d2b9224cc2568d910a0a11b44918da10d663602109c57117f607cca1c821309fe14144f2865d1b420d6c6c04aef8e0600142b8830511f236ac5fd89d3048236842858705095a3604afb87da95d71cdcb1082212ae5043e0b8810e8daf0bbc6d345438a861b5a574c485118d26c61a687de927b4fdc73248fd99864eac62f48f5814e198a477c7492b91209e23f8c9a827350ec5e840d38272034c6848827086f141c3aa43858a0e02fa09cc4370eaa04e406988ef10f61cdc945838491df55fc43dc5070f8f) (ReplayFast.packedGroup 6 0x4a0c92688cb0a1a16340be89eb08da22344108da91b220a6c6d5444d80861c021c1c17d09fe0752182c17d1b590b3632782a58a96010c38a42a38086343214dc63f1c921a14aec424b85f2508a0d1d3ab248e2ec20b5c04b2b75010e0b5828104960c14021820b01a613fc14d8b8a82d715440b58281008602cc151820a82d70a04021824b0416068c554816a83470a0412583050086082c05984ff03460a6e398965b2b4d068e0d18c30852b388c9f78e2884970a941c1829b0502010c10580d3059a0a545dd956d170e09e412543838502010c10580b305460b3614080430416141c61442a58a3e0a6a151cd49052d0a6e140804310f6082a14ac2810086141c10542798a0e14145dd8ae916f5092e2b78507127e2ed211fce410a0e38ba11ed2530f6205bc0c5805e839b1634283847f1881010e021858725ed0716523846e835328c43d5419b8a1a39920b5c4ff1841050645a944c827b0a8c000807e824702c40578b18821f047cace40f9a4a6588a03fc2750266042c037c15d0279010e021806f060a01fc08780cf01a2042c15381e100de0c1402180f9021f01fc1828365256205141538ac5059a07440f18253129a1eaa03fc71f0ef501be021807f00de0d943dc817d02b2161cae080cf021e0d4c047823f0ff1043e03f810f011e05aa087c04300fe01bc067810b299a0554a88808f2a921284962961c80ff010c087830106a601fc0e680f925620514091952d0d721adc22a82a5054e09e43814123a56205141a995492bbe048c0a0823d0b4211520a0c12d024e0d940ac86630c4208040cd412386a616141b287eb0dfe0a92087c3010086533403f81cd2a9203e49588145021e031430487250dfa08f456293452bf6198c06080a6821f03e49588145025a533403f81cd2a924b1411e82a70cc60974062902703c6161c08783b30d1e124490b91f1240a52bc7fc410f882a105c9be845308e503e606780d10216421a03fc275025e0bcc09992b1210e033c0854043aa220c0403f81512c3a05f407c804300fe052c049808f02d6048c044930503aa161c24587050e5e1cc4531889f09fe043a091c1d50b0e122c3be8a13117d01fe18080430b0e01fc11e816b02461ebc3d488d50c824ee44f6848b2ab2291c902921d23e23fe402e84fa824705f411e816b03aa0c04021814080ff0c0402180c101f205f42c38295038a1c7c39881d50352092c322812305361904245814500fd0a6e1808587210e0974523848f143906a618081a8852b0c04021817d039a07540a0c25d0281073609886ad02d501fe52388be808701fc18281cd2c3e010c182858711aa1ebc3d486410a2e4ee43478491243a3fe4902803103c646120e6c07f060a03e40be87050e3e1cc40e281d50a0a13fc08780930c8a092c0d4c1a90399092e3a781ee839b0d940ac800105364bc414f88b2838b0c14299411193163082087ca4d0482302a03fc30101f205f42c38111047a05ac0ea8383052a568c08a94f72ae6043c0d5855100fe113412e868f0b1901fe33180bb005227fc04481c500fe14dc1e3825d0b5a20e20b5d103124d044607c817d022207541c1824b2b4604542a8816b021e1284226825d0b1a11b40e6868e8943568c33180290112517a226c473015219920b5c0f90aa204541c1817d03aa003404783a929ba02a412e86650b1a11b40b5868e849703e4088817d0529044618083650b0604c482f91030496249c7e492770222023c0d4819d055613f4296853d09421ce42ef85e52bd611a498b81ee856714d44ff41cd873a56a4b2885352c7250fc0a5809113fd0676048815681f31edc1a980f904ea04bc179813310c244a410081cd02160a9207cc19d01f21cac15988d514250ace0ce80c101f21cac11e817d008607541a984ff0566568ca65811512d2043c4ff95fb065223d2159c56f0aa2163446488cb249a4a0c15993ab089a577471446339b3e4eac697419d81f21cac11e8353108a1a0c0ce86328d07568ca658aa7021e27fc22f84730cc518ce0be804303aa13fc2b78da108621a0a021c3050b0604c488189ff0222010c15340f984ba03e2299c3650b0604c482f910313fe04440479086889b14cc6cf42b39a9a5774699429583aa36bc28384ff0aa2491461941c78dce1f3207cc17d089a075418080f902831df42c38a47091e487c15992cf09b2481207cc3530ad21f3c3918141109a19e41bc81c70602147c3db836502b2161c07c82b30d1e024c319925f03de0a7c14a88b3866a0804331815685671df490f91bd23ae0acc45940f98e46050433c8379038e15a418087b709221114049863301f207bc14f8156917f455426e921e889b160c098910313fe0444180844c9167141c6ae45ab8ade16aa0a0c5a30b4a050244dc275156200041514895948225c448f889a870715c41c1410f821e171241cc69303e91dee397860901891dae8aa84db24091d8e29693da8e9f205c3d6470383561822319c6330c7a0de207cc15901f119964659283119249342a8943727362fd49d58c48854b0d940ac930908aa0a922d0c1c724bd13463bd84f483fb01ec0fe447384024a92157c47f1cd1082e3aa82af0416280c06980bf2cce03041a6c95301b2225480b42af8eaa02d40698a0304160abc1a68473127230da239c57308e616821a6c0d3016a280c10582af069a)))) (q (q (ReplayFast.packedGroup 6 0x14c450d84c902e250fa07bc9f306ca4ac2029c111002a159c06080f7019e034429884c9093e1714047908703be014a07bc111046200542c394d1091e291c096804313e65704958899f025e05142b784cd038a1ccc39088cb11a61824941880b01ee54b2096c36915161ca49f8899f06320314a668e79097e18240ed85e1138e1dac0a484cc824f50ec5ed40f7aa9206dc09d818e802b05f408882310086161c00a8a8b058e27ca00ac043002a0d5c11883690f7204440ac812d03ea08a4a6680f7256208dc68c913708c229240a140f780860444118801506ae04b40fa94cd045215941b485850f7205642c3812f024e03dcaa195df2a9211842a183352b821aec103814d0fd6003c0d881ee845316fc18589c683eb09a4096c043002a08c4088858704ba53340ed835706d216143dc815903ea4ac406780d10a62116c09682c322564b6406292d72a92093c2c1849f0582118c89b412d8bc60312086c10d028a27fa00ac11104620b2413482310546076c1b48585022204b495880cf01a214c422d87330e4218244c4837d0fd600541ce95a9082a05c624f808a802b08c408882c9002a11344cf412d84620a8c0ed8111002a15941b485850f7205642c3812f025a049caef9549057214f435d87eb02e20e7420a95c1019e022a0b8c2a304621ee42c281590222159400a812f2a92577c0968127057214f435d861306d21fac16480430b0e12440b8814d028a052c31083a903de3bbc1149514889b113410942a3822208c4164826902220a8c1184583ab8e4b5a299c3690f72056439e87810189148e4e385be88c3577c576953288b7159426584cd093e0ea44ff41f58aca0564096812701ee0ae498483350a7a0804298866307521334424959303ea11840208bcc86cb04b40a5943e854754b42c282a3060b0514089810d13fd0b2634285bc857315942a38423136d0a8e35c86b710be0df418c84cd22260e9c304423182fa044415181d50b0604c48dd82b904620b2423a89e51316304a164c5510e8a572215cc17d02220a8c299856502b2010c2c381d50b0604c424d84f523760ae416388db2b322acc1938a0523465544b3b93a30896110c51342c7858e0ae424d8583026213d40de807701ae0b24aa88423013e4b640fa42c9858e126c2c1813109ea15940de807701ae0e74242956a858f126c2c1813109ea0d9482f81bd00ee033c18242b98936160c09884f5237618440ac87b7234610841be95512cee06f422d88db062e2112118c17d04620a8c0ea8111145a010c35682c70a46160c09891bb093613d40ac87b70ace139415c959901fa06f403b80a510110ae62c181312376126c27a8567140a132c2638113021a450416489ff22fe0ae40a981ee8d5b174c33242c7846228b41638523815e387c2918e6e858f0a8c0ea81310222160c548899d022604344ff8268846305f408882a30a66159402181d50b0604c424d84f523761ab4acc80fd037a01dc1ce95a92aa226dc16382312256108c74f46ad82220a8c0ea8583026246ec24d84f50a6615940ac8a05005a5544b3b84e5037a28dc9d1844b08862872299c99f0aca05642c18131093613d48dd88010f7a108427244a989522572237c50713ad0a8e29982a308de11d4609468388ea307a237c2a30a6611d44c5817d1b210a8e0be88d70a660a8c2b780430cca1a0c356846f13d63a5460d46ad8aa223bc5f246838aa2044402186830686562423746838aa22f7410e95c912222f9a332c5510086307c5f4864f93ce1632299c2a30222010c299864f08da11ec5ef817d0cca30acb34868512ba2fdc6088e95181d19964638c088c9f05f42a8856f0b1a234c40588c9249a14cc021864f0cca0d0c34186ad1d2a2fea356d58918011a0e1a18375180919965f489a917c9193e2a8856f0b1a232c4919283119214cc088856508520a8c36280432cd2213c39a80ab0c9e1ec476e87c311ca172c24a887f0c9a19c442c88e88c9f010c6248be7045e300a299c17d0546044446b846d08f6262c28385331b16257446386851ba514ce23681112cd236ac27ec8c711190e0e5fc866718050a8e1c18a470ade05f42a894390b1a232c94182a308de57742d08c1888df010c5fc89eb17b10a8e151844f1c3d0e0e0be8043070611bc27e88f91b4e262c74a8c4089fb15bc49f85a117f511be2b782af2872141c62343838ade0e0c0be846f022204bc07e858705fa118c29984fd01a6193c6d38551131629e4117464f8aa224fc17785a1178513f64ff853509fa369c2a8898b14f2582227ec5510aca010c23f893f0b1a232c94188e50b42300c5ec872909fa59722d0c47f0fc114ce1579439185913f607f934488c71594007800d02260ea44db81570a7a0104048849108c51286308934888df356c49f8bec889b15442b792450862141c620438382fa15bc1c1844d055e068c410444d8aa250e42c688d310162ec45fd43838aa2010c15187530ee657221a0c0930c8a07bc9668414860b14c4ad442a5a2a6136c901429b8a0a381a128c4751c25044612883050222094614d838302fa09442868d7b1b51094619e825128c2034a128c38302620a6c4f99429054a0d04b1b9283110a2ec419e854b113a240416f82511ab90b360218bde85370b3414d830582fa3682166c1110537152c16683050ae21134b1b8e63105a) (q (ReplayFast.packedGroup 6 0x232c929928316360444283950b17e60a5c04181388223008c00981db0aa2599c4ec856f039a23249268c2927ee30b2039c02300e60442061c01500462c6a039c01303b627642a885650046141405f886d0ba601cc23d858c80e7232c4868c2a8047076c03985730046099c5239438804701cc1a385510086004c061802303b60804b33895d0d02087c07f8163105a494c24288c7124a096c64f421fa9ee56a424e873a840301cc0ed8201287620b4929892504b6326a100c23700e5008e06181db040259ac38282410026030c0ed82012cd61c74396807313b215cc011821f095227a4a1c402383b60c24061820100461d1400989d900e650ec4169253249a2494a63825f1989093e0f888e4840301cc00981db13b2030c2b98201287208ee23688c7148d08062b9823a8187010c0618201287620dc496824f1be633949448df0849f030c039857303b624fca1c8def2cce284a100c0c300e6076c00989d9061237ccab6943b0482522441687050cba494c926892504de1ebc3d486350e8a531c6fa85b71bb2546463c40c380e615cc1a4407383b6099c00a8b91002a124c00a8b910026076c0398015018501ce448856d127d004e0398013184101ce0098073059a398c615416798362b2c5e840738a1a004c039820103b6599c2b9854b049e0a6c91d8c1b02ce0ae623a862a8537004c039820103b6599c2b9829b04a20a8e4f58c128537076c100825f09fe599c060801510da0d32128c6830cc9093e0ed966700862f7412f829a840301cc00982cd0ae658dc94188cb0401043e23f862a80e7043c009c0730026076c00a80431716093c1288e4f1c9a58d468042719c9e39344578d0084a3599c2b982512871093e0098015049e2e2a039c01303b600540398b8b0ae6093ca1c847b1c9e0904382966b1bd101ce00981db002a01ccb33825f171615cca1d9439105a11d49298925190d01ce00a81db002601cc127c573127e392a039cb9d127e15bc4bc886d1731004e039824f002623fc49588352875004e009807305fd093e021850d1a11051e1e584f880e7051c03981db2cd6004c02183090c7e19dc2f385e509fe02fc550825f03b60c241a0419b878a2cca039c01300e6066c2b98e63047724fc733419b8ae6010c49f8d0680e7004c00a804300e6066c731926483372d4ca7a8b4e80e7010c00a81db0026093c03980151cc62edc061ca2f127d01ce0ed886d09fe02fa009c01304ce076a009c013033608dc00a80c30027051c2a581db061209c411b823b00e611d4151886d0026166c18842a38a9650dc41684ff24a624946584013869e004c3a3884d0cf218bc2ce4271802a2e440ed8015127e28bc43685aa849f2d3c49f85710ade2d544368b4a8477096c0ed4147828e142c3674147802a142c0ed80430476093c0a382711bc2494c492825f18f109c60218ce4849f076c02180150476142cb33825f0182093c43682710ae6284ca1c429b959602d2138cb4315562dfa127c01509fe0d3211dc50b09fe08ec436824f04df08dc6f7424f96fe2de42b8893e8477154c0398b76846f15cc49f414f8eca053a118c4ff0a0e39f2114c4ff1c25081e32886ab104623ea100ca7904de30820fecd0911fe39320a1c03d030e25f48b8413188da050c09841f5816a58dc63541db802a0b12094c4ff166903f609480fc836f2d3c5aa83070169063e2b9817188ea193a0a4c965089d050e4638daa827714145bf413188f23602096c15d0571049e283829a82231444614410f802a2c6a07bd253249a08ecb1140d785c2043a068d6371715028e054865280a7045c0ad9138802b05f400a401f8182034200ac05304620da42c287b902220564021801513e604c44d1849b09ea007c68c8a8f00ee29bc57680d7129e028c2b38ae2802b014c00a82310222010c4cf80f706ae049c523812d046e04ec237412d802a049c523846d0462161cae092b103fa284cb1f8416824f0054118899f01ee15440218357109e15bc02980d30222049c09682370276163446592831246113ca1b89e318361c343e1413b8a665332096c231133e049c00a80c10222010c2c395c1256204bc0a681fd0a4629242828fdb2c7e105c167412780a609a207bc053002a08c42c287b9022205642b380f7148e2a542de80c5299a25d43e4867f0d621aec13895fb028a4ac207bc0c104d221442de80c50db2034682885072475033e89594a30999014e12e805304625694062405384625344118858713e6267c2b792b1028a04bc00a80530aa2010c1ab80c106d21ee40888159091e291c2c688cb11a6202c28280cf01ee0e941d18663018a080430480a7066a1becafd40cfa506010c093818f176233245f54053802a030411881110b0e159ca68848f00a6033c1d280d102860312086ca971b2103462c2810d06d227ccae092b103fa198c20b82010fd6029cafd842506f9033e0888231002a161ca68848f148e04b409d80cf093606f2067c231022200542b3805329a2161c2478a47025a04ec0a1952d01a2033c2988149008a17141d88a232a9105264cf856f0276005484382df038a234c40583770425050e2c287b902b209c42a3849f093a17141d58608827700545238587091e0304118804313e65704958899f025e05347ed8505059d014e00a85870462534424781110ace014c07b80cf01a2) (ReplayFast.packedGroup 6 0x4c603f80a300e604a400986a90a0e2ef2094c2dd014604c409482ef0a962e2a098c07f035901ce098807305b904c603f83072c7a028c0998b89167e05242a6813106b6004a099c867026602d20a4c07f16aa05245c441319cf612b2039c0a300fe276c183963d1586232492688cb250604c403982ef035b13fc5d1413180fe06dc09893ef026727ac598413180fe03962278b88814715cc051804306a201cc0728131124a167c41d883f2506248c49a84ff0a0a04ccaf793f7035a07c44c381f712d22a9c13a890683ef08c475041f18ae6167c492883f126a13fc41d92831246141409995ef27ee06b402183511aca39f452987df1cfd06b6021835100fe354414a826b1c7504ce021807f1c7e3a047058115130e0e74ad481f11d4904c6051884100e5028e0518c9b05ba04cc05181310852154423f87b3016a15cc2c695c915020f3c46488cb0196032434f92532c46137c43f841f25060d0cb2e84390ffd04ce051807f0262330c0998cad035a331403f80b5198611fc2a785730b1a0d1446592830b2a19742b2858727360c2447241ad826220bc0094133816a11fc2b9854b08ae1632051c551124a20fc49a81ad281a03349dd94b7107604c4406847b03ee11b435286a70f6615cc01180130eaa1d3426a88690836028c34895411bdd028e23689230146348c676834b0d65028e2368923250610a405183450f863b7421c8132814738240518f4883ef52dc00986d70ea906b6420807f1cd104c609881ad190a27ac05a41ad816a15cc03f8c930292330a098c30700fe24942cf80cd107620fc491893502621efc2a78599017e203471f8cfb14e64eeca06834500461d343a886a50f861f14099c711131a0e52098c925107e24d4066859f0ae601fc09894b7277638f4716874909fe004c71d89cb052904c62cf807f108238fa03fc07f026204cc02182c504b2034a099c07f026204cc16380d2826704c40ff842f168d01fe12781f704aa010a037c35105e601bc03f827520fe04cc0d6424f802604c419a8755049e348c1b281fe866b0cd400943658ee63c9219ac7550ade10c40ff424f83ee04c4009875f066a34220ffc13104c233520fbc13101a60b12098c01304c60b140988551050207dc00981ff0eaa15bc1b28e6706d20a041274369861e08ee11d868e86cb1264009413184c2004c16281f7050207fc1b483430aa2369c1d180130eaa15bc2c383a50aca04c496883650b190e9600987550ade1c5c6c843a380262bbc3aa436984c20a040fb80131b5607fe1b4940906aa1d7ca66875903fd0b361668b3c870f153c23f830e86cb232c32e928311ca194c184c53d110d07de00982c506ba07dc1b282c9066a399418485510eaa15bc219436586ba004c130833502e20ce418381d50aa207dc2b38adf11e60bfa0b8c30703aa15bc2a881711b350d7619a8261060e1f1c0ea435793fa004a1a7d5dd19190d3663285512cba194c1ce80ff0152160a1a4c34318cd0cd628382dc858b09841624307800a004a0fbc30704c2004c00281d50a0e15bc18481f70a9e275c187c9290b1907de1848261002600140ea84ff0a0e3934009830704c200140ea8507125206e62b7854f0a0a16344378df080d726142b783450a9e1ec478d8387110622144458913231a3c9494187110e121a540b2818b020a040414280ab01c6037c40781f70ce223a442c89770fda21fc1dc81b909ae01aa184c261002600144bd81d4860f004c21b8e6a85ff15bc28392330b190b763aa801283ff16140ff42318ade153c0618599101a11b428381270462231c71d426184c2004a167cc9f059b03345ca42c784b2004a160c0b117f10ade68c913711310a8ea24815685370bf4148c53b0f590a36920865284ff431c26c90b684df542c6ae425f86720dba09cd427064204e418b876105ba1ed452e87270f9d096e6d984ff1b790946af78d2e849f392c7318d0684832a146d642379b9a1c5c6e9421f9a4238ec75088c71cc639f210cca8518d1085e3b089c305b9082e3dc8581093608640958135025b04b44db414f8c5e053a03fc2f300fd08062b2892e83b716bc2fe403b8a6e00ea0e6c55f1399063e000821682cf056c4fa415982b20a4209cc75b156d03ee05a8c508047082401140e58502082a059c0fb04fd01ce14080b2807714bc18740378aaa00da00fc03b0519004e01180150aa2004c00f8073163615cc061c475056d01ce0218b27031e2f9a00fc02300e6304a009c0130ace076c011813910e6308c0ed834f0026159c09c92c110ba1c841ae80c313b201cc0118167039a13b435887e5003e11b425a825f0102304c5e380b101c9007e373801e839b161c2478a47003d059e0ed80130186276401180730aa2073412f850702cd073603985870916076c00989d90d1e007a09cc0c3004601cc2b9825100860a8c5ef4111873a597432980ff0152087ca7b85df0b05020e463839d08da163446592831246093a039c111010601cc009802318120e742b985510272163423688c7185504e62b288cb2506248c1278c2a8223020c03985510026159400a8023164e2c5c528839d118e02fc23684850ade163459185a909d5020e0ed966700e6004c00a80230086020c5ef8b1b0ae6154453c8c090b1a232c9418c2307fe5972041c1db2cce004c4ec8551002a008c2b781cd1192))) (q (ReplayFast.packedGroup 6 0xd0c2a882dd0a0a15bc00a83a30aca020c6c4847f0b1a2324465924d01ee248c47293ab16c21f0c29a85a9097634b4097870508b502ce00a82c70166168473340b38aa20b74282856f002a161c6e08d8d1b9e11fc2c688c91196493407b928327562db4b2e8d3901fe0bf407e812f2b52118c15940918026005412b807300b201ac00a801304b2024416e856f016627ac2a882dd0ade01fc2c38a650b1a2324465924d2c5a18cc17e8a6a816724a40e240918026035c2a889eb1b3a27a41174073812201cc16e850500fe02cc6fa80838aca154416e856f010502ce16e84ff00fe3942048c0730aa20b7428284ff0ade0054009806b00b201fc7438e11073a0964752847f0b1a232c46992831016194cb2e80a901fe53dc2c1872d0e3a19f451880d7053604c2039c3430aa20b742b7801300b20054039809104ae04ea048c55105ba15bc03f8a2d061d01ce03f8e4505722782035c2610aa20d7402c834300260b7400285070a0a01ac0398091016606e446588d3250658b4405811106e6084a059c0130d120b742828507002a374c706842f073a121418a8279141a0c12048c2dd0a0e15bc00980050aa205c44f5823f125211bc2c6407380fe383c7538ae900e501ae16e85070ade004c002855106ba01640358429012202cc6e68ea1024e087c236830e81670b742b7855100b2168423f82130b1a4af4088409180fe375475183871d4d01ae2b7855105fe01ac03989290b423a82039c07f01863a9a02cc261016a0164039801500260b7428384ff0346024412c80b30d5227ac2d08d50816716846b24091834600542a8813304b235da039c09100b202d41a185510ae2005400982dd000a096407285670e521aa403981590166132c07f8163148e18aa039c9eb04a201ca072c2dd09fe34cc12d875308fe572205ac551002a01640098355016a0bf412c80e50292159c35488eb0e521f4c33d853b20c206a452a822e82930054009825905ba13fc2d08e4a81cb004c17e835501ca159c47587290fa619ec29d90610f5618c44a540e580260b7427f882f03e102d616e85070026016400a8091105e09642a8857124665822048c2dd0a0e004c417817080b30b74048850709fe016427f85070ade02441a18551002a004c0a4825901ca056405981670ace1ca426580ff02c602d431541678ade01fc6dc84331d0105262a8807f1baa10cc12c8ea280b315bc2a880150292004c12c80590d5210bc09d405980fe01646dc409185ba07d42b784ff0a0a06dc2a880150026096407280b50b1a232c941882f05fa04bc2a8965d01fe055c32980a9002a004c0b381fb068601fca5c8e291bce1ca4048808b2bf6171405340e5802a096403f8ba317721aa456192bd01c907d62b98013085e20bc09d414980fe10bc6ea414186fa4182098c07f1bae2ec46be40d784ae0052069c259002902d603f82ae80e701fc5b18b5707920b2a035c2371b3501662b7807f067210cc06b8d78802b0b74039817d0282005405a80730ade0164069806b1d2a0524098855103ea24a42c6850508da231c63c41f580b2327a098c059026232720a4c07301a601644f58c8480d70164634401580e60504035856f00b2034c009882f002a209c2a8830f193d005600a814180b201fc65040b580b21d0a00ac0b500d601cc02c8015105e034c2b88c730aa231c423f858d13aa232c32e92830a0a0d32035c55100d502d60a080b505b9050602c85510ae201cc069847f0b1a232c94181f5026715c421940b580b213fc653406b8ae2016403980d3062216344659283069210cc1a74059829201ac2b8807301a6008c0098755016a0ce425593ff11162204165813300261d5403980d327fe222c440850500d60b2c2b88883249a1f6c3ee888525063a5403f814103ee1544b0486950ca6135423680ff01525134b28841b00b21a2441241f79c3a285c3438e1a82831d5427f828f028102d60098755141e15444f584ff05de141c6c88da11b4e36a42b296691b5602d423684fc83e327ac6c941ad825e4d320a0c2cb045101ae039817d00261d54011807301a6050403581ac818701fc3df8307017e15bc2a780c31c8505060a0807301a601fc00987550ade07c419c81f706ea2214941850503fe38442a896090d2a194c23688ac83ff1d5435481b683ef0ce4140807f06ea2214941882f047107c6039817d035906de03f85071cd906b603f8dac828301cc069807f0aa2004c3aa856f0282141c0d68a89086611d47228e430d0e38fa0d6c56f0aa201fc3688a88829305f4039414180261d542b7807301a605f409dc07f2a7a367c2a882b90ca504ce28387b11e36505c08488850e9a1d4426a89b9289a1a94055c92325060d2c9cd926d1dba10e405541318d0e004a055c0ab0b9622d2094c5f71149028eb33818280e701cc009858704ca060a039c0a300e62e4205ac34b0a9e15c42c683cf2b92232c35386a50e9a4a0c49188e502ca49b424a80ab0e220502039c2dd026215bc094807308fe028c2c381330aa20bbc2c680b5167a232c4ea928312461974b2e82230ca504ce00986a910ce141c59d41318ade04a4039847f014601fc0988b550086261c5df85510b1a232c491926d0e0a541409d413180fe028c2b7812900e611fc2c385510b1a232c94189232cba194c07f80a902622efc93682251db9) (q (ReplayFast.packedGroup 6 0x4fac58b410f92fe04e204bc623091900d656b8c0880170db41048b7303aa15742bb833f0f62351401083752d16244c8c68883110a197c929818b250605b49cd811d0236025c01a800b0ff61fd401181f910b6203c43486f3050a09ca07dc3b111760eba05ad1b50bca0e6425c84210761028e2ae833d06ea463444287052506580451c407780ee409a002c0051c9a1c4c73540058146060400240a39a4e299c19f80d680d7341c1ca8ea10e2639f202cc08302760524051825d0222098cb3382dd00e6016416480c5299a576c759823728821a7437b83370e0a0dbc3bf888513e64a0c06380fb1282088c11889dd0425016616e807f00e60ddc05a888500b208940fe820f03f501661bb888300e602d402c813100d6043a088c30b0c82097411484851d661c14b33882f2bb60c5c3b68111001a023c0cb81ef02fa4b820cbc00d1a32417c9828197228222540fa41118616190412e82291d661c6c41795db06361d1c3b68685285a1b848ff8379022207bc0bec6130f590446aed86850eda0c2c320825d02fa08a43a38485076611b4b338317010202240a5823b015203ac40f888900fe01645d8811084774ad434682e28453576c18b8a930e8e20bc34285691d321eb492e905f056e2a7a051c13b0106028c0a4c13b207604ec0a4808282fb0c2c3209660829305f403f8229078a05f4039830b0c8259840a482650476095c12789dd25061c144428ae729ae08720a4c229078a0c2c3209661089e4a0c442825100b20b844ee94d70e0a2b9c0a44251976209421e2c073022108a60be822900fe04cc02c87c1176108a60be82dd00e608bca8e8228877702c4057821c87730ce4107c0af041d0eae2ab964286930d241f483dd22610e962d38698874727249a043958e1a1c3c73f41b7891218fc20787ad24865922048c471016206dc048438784c2296a1b8c5fb26b10b0605782c084c3266c027966c847f40043639002847308e487483ed21e108e61f083d521d507d60fa8239136a098207dc0fb2c6e08fa14ac5571bb5096e2588294849f0e1c2ab8256846f08a412d824f06e208da035c74b00d65064118851d24890e1e19e95dd02c608bc083825686ff1a2c4e2423b847608bc170826486fb011497143698fe60ebc022815686cb0d948e383f323910d961f683e723a90d76af887f086b70d6c1fa83f307b63fb21adcae107f20f8c8fe4241848238621abd45314e90ba683c82e8869f25548e8434d89b2136c8ac4349a29644fc1e991348483387c3518c84843308641208c74828305041bc432f865e2a1a10bc2170a5a29a2182c1c306be588c18293e082e3157448c9629110a1c144918170868b240c0a2899c866b0f1c9dc860d071505c60b887ae865b158c47043158aee1962188c3030f590c3e6d693f71b450c2627485b50a8d0c1e24181ac860b031c08c824b05a60c641dd8950827b09d409e93ec85ff1e44915426b819a284414b40e58f3209aa043c0e5010d0bbe196800105410b8e21193ca851b02c42ad847705190b76039810f00fe0b9c08842cb8aba27da163c40b008a0eca162c799055d0a561f6888f255e0a5215cc49b0ac61edc2bd8a3d06fe2ae42a3865507121e7c357838b0c1a4de2002c005135d0ace00288a0855f00144494295800a144a147c0050a2909e6002851884d7001428d4265800a353a130c0051a81096e0028d3484af00147104251800a358a127c0051b6108fe0028ca4847700146cb4239800a361a11bc0051b8d08c60028be2845f001467c4229800a3362112c0051a3d088e0028bf0843f001461e421d800a305a109c005185d081e0028c3a83ff001424041fd800a32fa0fdc005187d07de0028dde83eb001467541f1868e38e20e2c5790da624cc41d94c702da1d1456341b9822a1cdc265406d80da55720dbc3af270201147dd41ad8ac6164a0d4c7bb0f7a0de20b8c517144a23720b3c16702e105ee2b1875682e30d9c9c84167929a507a0acc53b035905260028c248277001472e4133800a385a098c005193102762ba87b30aba37dcab69253249a588c9f094c7281a1d4426f887f013a081a093c3c72772181c3d64111800a3412087c0051cbd04263428eb3141a218cadd40e581ca2d243858b5281cb1c3451040d786ea221449181fd1cd5034e06990dd23b21e4491340d38e0a1e2486e879723b5030e2299380816b001449b40b3800a37b2048d04107da413a043c9b31775020e0028e6080ff00146d24075800a01d203cc30b2bc101ce002807880d70b8c62e4059800a3562021c3d1010d008e2bb89a0802b1a8c73340139cd211f46fa4005800a010c12a8014800b004c069826100d6153c002802305ba01cc02c8cdb02f6042202cc07300d6087416e856f0a9e0164002847f0b42163466988cb2506248c848926d01fe1c14a7b850519a101ce16e856f000a01fc692843119c101ae130800500d6020c16e856f00261544002882f10ee163403988ca80d70b742b780130aa2001403f8d25021e01aa041cd230b42337a039d283002600144178cd50b42577467d406b80fe34ac67095dd105e33fa02cc0590ae2001400a83571a2201ac49f825717c101ae66b85a11a21016603f8d0d000b0054009825700b201ac0398091002a004c12c8013000a02cc2a882dd09fe15bc04185a11252163411d8e4a8107) (ReplayFast.packedGroup 6 0xd2078c33d01b615e40b487d5016635d4441888524a64934941816f02da531ca0680c702321d1434e8bff07ca287c6f4882f29aa302206dc579095631e2010c0f1023e2b5c0108149180e0e3406d411fab063792078c0b301e2047c0a4c1312b062dc2098c17f0165047e6f88579026234f408f89632b0631da08fc255023d04c638c8df0823f15e41af8381038604c408f888324a649343b3816d298e0ca49ee413185be0b9c4b58bda825f04bc914878d246104be3c98789245504863d485890f59047e1b98dbb06762f6a08ec57924a64934b1187db27ee04643a28a1f03a9044633593bc821f565c03741099c0237e43698e0881f357745b895dd02fe07da078c17f067a13bc07889cb2b02560c67196371bb503c619e836d0ac603c473c87292372126c0ea811106ea10b444180f716e103c619e836d09de04441ba92850241036e12a8c7681ab0cfc1b988830af25674442928321ae1574578823c81730eb41d9816b29b1026e296967a812315ec13b4039861600e2045c563012100e601c86290c6a1efc362808b00b2158c06d86e90b2614dc3728091a0564b0438d831b14ad00e63df86c5011601640c081090ac605fc9e984ef01b6598492187af0f5a1c9c01c848701820eb404d8091023205149a3814b112a044405c81d5153e04d433a82052582035451f833703a20484078882d16e603e454640b989a6205c008812e81231efc362808b00b21eb43d7872701360424b308039090e0eb42c793d308da490c0c0817f09de1e1405c81d52772205c087815701021b9c3df86c500b2158c9e992c1066e047411c81310a02024408f8d548263048c075881d103e4a0c4448a070a022d6c5d88b48823b04440908833103e03aa087c151289207ba05cc1090f7e1b1404580590ac613bc06d8a9f0eca19d4960831b0cb614f427a93770171026e54a85b68123024489a83d5227d024615783e1226100e63df86c5011601643d787270f5a490cb308181021205fc9e984ef01b6277c04d86eb14e2075440b93b9075a19740ac810f045a03640a4811d0072078444a403986ca03040ea81ef0102054401c8239050e04c408f80911689052611680d9018204445b980cd02910566008814b025f50b40f7410f8f7e1b1404580590f5e4f4c087944927e5043e06d86eb0cba04243df86c5011601643d787272cc2026c1d687ad13be4ee49218a71102e06040ea817f27a613bc0f7815104ba036401c810f1a7a2cbc632890f1899043e11c8365023a0a1c098811f165504263df86c5011601642b180db091218fc4b389df01361bac33a830b2cc21ebc3d6886b0c2e06da078c0c10222407481290212032402481185cd01e1026e06d868502121baa045c08b0cea19fc14d809b0ac6022c371862909da59ec13e409b81360bdc045867f0cea14ecb29409b8306022c17e86750cfe0d84097815905ae0724276408b85fa036c0458c6f021e2b7c297950f06f218a4148408b821e036c04587472bb60c6418b831b23fe06441bc408b8116026c39386410535064629d82fd03920b5204dc0db0c821bac81582fd2b86122a045c0db0c821bac04581c70f960c6c54c408b81b6026c2b1852d040a16b432086eb1cf21e9c133808a8137036c10285ad0c821bac73c87a72582504c18d865b0a7a0644045c48b032e060c0a8812f0136022a0cbc48b032e07d40c1812f15c907d600c895725a5065e20a963b03060bf4097837c8323036c96083372826169432086eb1cf21e9c24483ad04ba0beca1587692d0a07540bf817d112a04445b98577024220b4929816f019a31e2090c12102ca2b3c14a417d862e0c640eb814b05a5052680884db2015043e38d827d0a5a1f2a084c6290c6a036c75995db0e360c6c21f40db8dbe1efc362810900b2036c33f86750535036e06d87bf0d8a042402c88cf0f4e1b84087895705fa1ebc3d68727277214ec059865706b6020413181e1011e2b048da951506ca03041438091045d043e08486e101b61efc3628059119e0bec3d787ad0ed24ee4059835b011e46d40a8823881b71b84ac687bf0d8a042402c86e10c1a036c41786850e8e3acc2b4871b06f2195c17d84670f5a58e43b4902681b718343df86c50212016446786e1021e036c3b48adb1291043e3df86c50212016417d87ae82131b6c36f86e10ac6164c53889df20564b0438d8319062e042418580932aaa1eb496784e105a653c2084c56325820cdc18b83192056043c38d94150dbe1b8473c85930afe15b453889df27a613bc084937f0d3a075418587ad0e8a53c40be811902960d6c0888b732a12052441f882d126a057c3eb8a8c82fb1a7416981d706b6055c08880ff02be20b45b98149a49a494ca8f87d7027d04761a4811c8263312c5eb8ccb0322331a08ed14b22660f5c89e4111815e519a087c7270b65028e172823524cd025e04b8dd91be600846f74097812e21d469e8ecb02fe043c67280a3006b37cc01a8dee8147028c6f9410f85c2097c44292832c6e37a410580bf121e2dca04bc4ef14e221d469e817f021e025c6268b2f06f631945d8890f110a075494182b92c6e31ea04bcec9012d043e0bf837b0afa043ca608b610fd21494a13869d17ee09ac0ea410f89de339443a8d3d05c2097c44292832c6e220c929817f06f60ee4088890f019a043c0ea411196ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc38288d480ff1224133807f010612244fd832c8107098c244848504ce01fc10380832a2e04ca103c21d040e08c410f85591d6d0cb601c8082854b0a9426e84d922790ca68248225209d0c567f4820b1fe10c4e7fe82511fd10c4618890c3042e42e2188c1f9044a42da181c303215a094485c43038416089485742fb9ffa08947f842f7a01e094480a42f185e2412c105904285e30894128903e85df4104128904e85c712cc3cb92fe85c3028417042099fde08247fb413d86a204f2170c447084d0b5e93481c885ab15ec8d142cd808a0ec42d193768593026c3ca42c786c60aec48b42b9823a220a13cc93109b60d3a0b7c27902dd0ade24489de821f0d7c08742a982a6271a14dc60b07310a6602280fa852b0d64aa442918a5a29749d18794850f39bc7648c9e850b01141d7827d8abe1e2a05ac57b016a4f1a13cc4db09b2458213bd213041647ea139d1c522c60aec918426b87a21872132c3d104f1097e1e883be84af0f441de41ff87a207fa005c3ef001509461f6800a810b0214005424f88e2002a126c50f001508f623e800a84770fac005423987d2002a11bc3f5001508d6284800a845f1404005422987c6002a112c3e10015088e1ef800a842f0f6c005421387b2002a107c3d70015082e1ea800a84130f4c00541fd87f2002a0fdc3f7001507e61f9800a83cf186c005409d95ae02720b5c34d02d5057e058815e82fb079c0be41f786620cba00ac0151cdd07d6013833481cb0fe4072413d85e604f20dcc56703710746185883c8077151401d41c980c20dc20e3c31f05dd070e2ed82c6836f0cb403941b389de01ca02fc34b00bd068e1858340832f1574472416183521aea09cd2e92cc604c2090c5db15b902d62af857b143e126cb36861109924bec00680b4804f01d4a138325062e50a456481610b021d8401381970b2604e4301930f0dba1af496086570616048209cc7610f5a05340b0802700ea1d843d28581032e164ca148ac902721b843a0419780ea2b242c087610a5a2974279807b26e21914541402780ea509c1929429159216043b080270abe205424d908b06ad06561f3800a82c305840394191a376126c35a41618b021d840c882990c8a085c3b0819105320e143228ac91af650a443a886d08da13bc24685610016422c21480ff0d3a57fc140878506060c4431887a90c324c3c1bc87050e620a7c99286490cae11a4054814509f205448e692f300aa58e410481612ace03645af82cd032e41ac84f416181b2068c0ca81b3273605842ab8db6836720cc40f87d101cd068e50080e7103a4a0c9cd8e66832b0654ab38c9e832b065406681971f7e0fbc84941978346065c84093432119065ea4f8197108641b483d86c11171068e85093432165065e2ea949f1086211c36088ed06c619cc9164195a7923c6a0c8d427062e0c843b083030622078c1504185a58206543e5412d83aa504c05f412b893609348dd812b025905c63ad8a2a82df483c8a284f909ba075431280be82d744fc26e920682cb1d8cadd846709ee10844f7407d8c2a01f40d9415f815e307a0acc49b2666151a0a4cc9d0d4639b2098c1850832002a08fc56300e5042600087ef26c6110c8d140f981f23a143898d2881f31c2c3868d1481e3190cac640eb882e0d6c00540db882616ec00540b3912a002a04bc391001501be2b2855d06964a0c49188e502ca3b7429e8312804315ec24d89932176286a005c02100163602010c1810165002e0108df5016605fc0378df100160cf41ba888506da2dcc04b81d501b603ac01b8de881d7002c6f940db81661b4c6f94097867a008c06d406f801601bc36280970165002e037800b0d8a0db4ac18269105e376206dc00b18f101be06d80b300de3b2c6f7403586ea220c3d8818b0aba2bc4442928324a60c546a2400b81f237cc05980db06ce1cfc67280db06ce02cc2be87e90d3a01bc3118df1001602bc01a8ec908da03c419d82e729ae22144449283103e201c0af80eb01ce37bc51d81050202015c064835c81f31efc05980db1d92047a01ac0b301b63b240058209006a02cc53880da80df560c6ec400b981203c405980db06ce1494764813106da03e40ea806f1aea220c929950b1a7a21d46f88109001637ca084ce0915e233b2037c33d000e565ca9780072a1601bc69e40f9816635d444281090da603e2084c0b3285237c4442892301f253146f440f986ce14946f940db9bea008606d80210aba491460440db81b637ca010c0db1be60cfc1ba833f0042221494195dd021203e470c85791342096463b410981660db40848d3d110649349d581d50af60084a6c8dee82130cfc059836d02b204241a88275029237c41ba8883110a49349418923278a4fdc9cd90911dba49b416f81d5015203fc32e870501aa1b4c15480f926c62b4a0a4c1490213042467241598212008468382f109c505261a8833f0fbe56ba084c14915e237c40848d3d05fa0ce43cd81708213398c06d802101660db417081a3176254740ea88850af61b4c08494d91bb5052606d814902622df20a4c0db0042382419c85791342096464040db804237bc05993d301b6302475d8dd881b702cc06d8df10292575424389df06da075474a8ce4829300846f740db804200e46f740218042036c078c0b302fe2dca06dc0f1067a036c362811f84aa) (ReplayFast.packedGroup 6 0x103420384012cfa13e44b9807302ae03fc0ec81e300420214906922f231600c48ef407383d200ee7a289570d7e005c03a857b128605fc09b82f9169a03fc010803b2449008606c819b0042086201dc0d923be43443cc80ee80431afcac1968b048221e486840198292399200bc01900ea01cc01d8a61026e287cb3e826113361ddc8e6802125f606ec00b817d0886001c16a417d933659b4130857b000e05f200ccf4500e600ec4668a61026e01d40bf857b030200640aa82ad02a2251c27c87450eee08aca6c817304f60a443c9822523a6060c8794291a3ba0b8c87c427ba4220894914422b891a0a6411580f9043b484410591f881f300140438a67043a1a8407c421d9a161c3c7274019826e006417c821d01060c5413ac37d2a9508768e689f125f50066039803b026e003413a81530032087408f8083121247344de421daa96087418a4275826e0be40ab422b89da40aa08fc31303fa002c8f94073826e088c03a857b1326024416485930eee4e8c2b0807325f6047c006801901f604c20e5c237042e06547ef418389664bfa0bec7f30762060c2604173802a4a8201dc07514c204dc2bd81730076157c4c991bb278e1dbc3bb91cd25f600340108157022a09ec0be8d1d2c5607ba0bed2c105560dfc2464021893615ec09b91bb0abe0bcc5598153004209f201dc2f902e615ec530813702ae0604992817d016604c48e6859105b21dbc3bb92fb002e006414e829f2a72072c1918325064e139401d88df258a169421382e129b208ac134417d82fa09d427c875d059109d62ec91cd25e6181c16c80190c8e1dbc15c897282fb15ec0be91cd25e60b6400c92c312e505f62ec84f909ea1dbc4b9852d030905ce0b9813702aa251c27c87770ede0a440be837f25820c6418b81d705a505f60b9813702aa251c27c87770ede15ec1488593091a05f41554173826e05544a384f90ede59f40a88a610d3609d40be817285730d4c15542ad85e605444d382a7062e074c4734293a292137490941eda3d60944904831503da00548e992a10f2209da0f9c2b91b75048e051817f024505a605880af1825028e0518ec902d24bb2066c33701dd028e11180a303aa15dc03a848708da07cc64280cd15b202bc1318c1283e711b403a84870446028c0ea82ad0afa07ccaee882d24a6542c1498c5683e711b40f942ad82d231a43e88d91052e156c41d891b25062fecb0293d31b55028e111816900ea121c23680271e8a028c3e88d910ab6246c5fd93d311ee36aa051c0a303e6315c3f18c9c83e703343fe40a39a96321470d833d019a0b94051836f03e62214609892327a638749d886d31c250aae2b18ad085271b841ac4223830201d2107d1dd2396083c8e94097812e47e2109c57524921f6a0dfc3b5026103d625e80f48313110c02784c12a95061e2b0936e82770a9c149933a818b082c8c140859f820ce47eb4015827600542ed863d00ea02140ee91cd0265021600a81e9027618dc31e863b0bba46142ed85d90b4617048f891bd2cea00fc0d088430d820214062908b045a4c0c902937703790316a0f80c5243603640e490c8810b1b042ec921d0bae48642ee9185030e168c2e09075243617ec32581c912ee432437782ab243e4814b4989f880b70cd480240158bb618f400a805b010a473418a40859fae002c8d2405b8c7a00542ed85a303ba4ddc8d2820b236100562d1863d05ae0aac31d8637065a41d424885d70bb240ac0c4848d085207a42ee85db0b82016c04281eb04463f748018fe91fa23fc4325803f253a210c42586c1072e225c00a9302810b07ac802405b81020214111805b23f2084c908405b80b617040df91cb22f247ac94e88430d8222e497c91fb055a27e20dfc05b0312084c90691d3230617ec325929d1086212c3608977112e06fc00ac39b0e0e005216bc63b0c7a18dc196907503d2176c0f582d71f82002c85a42d78bba176c2ec8339010a0cd42ee85db0016472c8bc91f705ae4a7219ccfdd200640147f48fd1039200fc2674335801647e2196c32d03d218f40f585db06690cde16787d121ae29f45c54335a396002c7ee432d83d618dc31e85d90bb618ec196966325963d14248899b066a0ac46ae824d1aa90cd689d800b1f990cb631e81eb0bb60c5618a8229001647aa187d111260211a2163c5ff058d04ce0998fe104524792103c4e5277104ee31b830f0276176c2ec863d0c76168c7328207078e266c1268e4a840f0cb431d85db0c6e0c3c31e8e650bb211b40f481eb040e08dc3cb8fd8865f56f49d8432d8c7a0652187c63d0479087e10f8e1d0cd630aa17dcadd0982168c0c1801725f50b7670e8c1315ae3642137c26f1cad02766d38e551cce309c04e8e6884770c3c6d44207840e48047fb821323dd08c60ae802884474004905821323e9087e33486671825082670c8e670cde309a103c20723d2088c7f34207847608220c1c5a5074e109a08fc2070a5a157c08f8182840f05dc0dec1bd23e208dc7f441bd832a002c7fc411f837a5662039c52d026e14ac03984f70ac20bcc2af836909ea047c2c88207026225cc09b82f3043b47340f189bc840f01cc09b829081070bec114808282673fe4109920481073fc40fe920880ff079c90b405989121b14242826304ce01cc03f87bf00b200e416e83bb01820be481e407f8106)) (q (ReplayFast.packedGroup 6 0x180c0be40e9853a4b0206bc00525d1034e0bb83ad04660ebc2d194a901d503160f580bb839604ca05bc22303a9023e16c89a509d20eea030c0612685021e1af880311ce045a035c2891a11019605d80c101420da2026c04d03f206fa026c04d042e06548f3404d87a247b201fc3df0416094490440058296054404980050852021c035806509f2023c3c2809703ca07743ce8517043a01342e880c521f600fcb3c81a0812f0f7c10590f3055e4822047c38b07be082c879920903da0aba032c089011e024c035806501a600a4002846d02a20dcc0438299002e052c0aa817f044602044c783cb27464bec3d683510b5e168c04b8185105e116405b82ff07c902de1348473018e03a440d881d24a64a0c05b8b8b29aa2c9205bd3e11cd9025e97d85ad0b4602dc04b8692816f0f2c9d187ad25f649dc1c091cd05320c3c05b81e1054e213c06b8a6704e634da035c0930112023c0a5806b27464bec1a0822a80d70224047809307a6034c00282d90a720424a3780870532052c0aa815102fe088c1bb81c3236a1f2c0358097816e095406c406b8f5e0a9c427827b14ce01ac0f380d6812b0b64156408780360012032c391000a024c0a582d90ee20ee427a400581260224047814b02aa054407d83d3000a025c3d787ad0eca034c014808700ca29ec37386e1040901963d693a3007202543d783730cee179c0eb806481a7052c1eb406587be082c12891cf227e43c48d4917d01da01940a14097800a0f4c04981ba809b1e1428b90ed22764694259801585160bb2002c3d30126005c044808f02960b640028015071618b437186dd25f601342688029040a09b2002c14707a60aac0a88093011e03ec1b980170112052c0aa817f000a1edc043831301820bdc1ec8123012e08c497d944101a5025e27c95790dce1f2a043c093091a0f4a002c14702a2024c04780fb06e61a6c130837f0cba021c0028097070d021e0a88093011e03ec1b981470d360f4c00b814b02aa05fc11180d30e8a00b4118827b010e079c03580a301f1079e0f3829084630aac0498089011e0f6c1ee823109c909860a88373002e055411182611aa60f546cd437f86fe0f4c049808f02a203ec0bf82f687bb14f41dc43db89460ee21bfc1510126023c07d8373028e1a6c1e982ab002e02240a5815501a600b41bf802907af128c1dc804c86ff05741b9869b01a60f741f2820b086a0f6405084e5041e1e64904414787a60544049808f01f60dcc044814b02aa05fc881802907ae0f6c1bf814707c20f8c1f2d1cb0f3247ca1f1c15d038e0aac1ee843507b203040508263041607b427282ff84a20bfc8ee43e181f60dcc1bf814705ef0bdc24643dfa3d608948f943dda44609448fa42f784c6030491d825d01b203bc17b43db87a6024c24686e707a50f6681e879920a50f5e04783d302a2024c00b814b02aa088c86c80fb06e60dfc0a383d71c35051e0f282a712e6051a1ebc37f04c309841268d4d1c4e0b94b14879323b90f567128e41154a33f21e9c09305b20ab40a5890a87a3082c8fe41bf844a09448f241ab8356497c0df41ab835600540f743cfa32236b2001c557000612da1e4c151026106c61cb826303610f1670d8e6b1cf639921dfce4d1852579c6d443bb85320574946439185b20e541dd82231b22197411183bb06ba0e421decd9108ee369a1ddc65d06ba560c19e8375110a248c76e8e1c87730b649d194a086e7126c1b9439b85ea0ab21cbc1ef04ba4b321cac29905590e463fb8daa871705f40b985b8870f38943fb8e82870b0b6425c43818c2249dc0694085886a386203ac08500e90136026807483e707cc03a4123824601d20c3c18700e90dfe961807486f740ac03a4377acfa01d215bc2b700e905be0b7807484fb09f403a4285850a01d21b9ca4300e90b5616a8074850f0a1c03a407d80fa01d205ac0b500e9047608e80748037006c03a4371906201d21b4ca3300e90d9e56a807486cb4f5c03a4361928601d204dc09b00e902e605c807481f703ec03a435d93be01d21adc38700e9024604880748117022c03a435792b601d20fac1f500e90d161a28074860f0c1c03a41ad835a01d20b3c16700e907160e2807482f705ec03a4353a83e01d20edc1db00e90d461c58074869f28d403a434d8da601d21a4ca6900e90d0650f8074804b009403a41cd839a01d219dcec900e90ce67658074866f264c03a4335937601d2199c87500e90cc62c58074865b29c403a4327ace601d2192c90900e90c8ea6c807486334f6403a4313a7a601d217cc44100e90bd688e807485c7454403a42e1a2d601d216cc57b00e90b5e2af807485a715f403a42c98afe01d20bfc17f00e90afe24380748573120c03a42ad8b2601d2155c59100e90a7e2c78074853b158c03a42998ac201d2130cd9b049a364a120c749042508ae2d183b283771904246419d80da4442038c071204d02ce20a80b28307429ca804181a25e136c8e9417d802a191a0a4d05b0b39027e4098042810b029404f92c880e71ef41988333063e0bd4307889a80af2e2c15f939a809b128c3ca403b809a0672010c07503020be400b813700ea01cc164803b0796055c07f8993012225cc1fe8f450d7e05fc06c857b128607640f18021010a43448fb922f00ae13ea039c01700ea15ec4a1817f1e8a04dc06c86bf0076) (q (ReplayFast.packedGroup 6 0x3c096817f0622097400d406b80d609e2043c1eb007101260f3804880730074091402d803a048c009864100990076007826302e9006e11a80ee801f006c04a801d019a00740078039000e05a40164039866e025400e87ef00720b643dc82430dc2064c3f48087120a03ec190831705860ddc0a69656805b007400780c1093600b404a8039002e0b64043810b237606440a683d8805b00e406a800f24760242007c2d7066e126c04a801d0fde00e400b82d903ee003c1b3835b028a168c27a91bb005a4bec0d08a15063a2642007c2d909360b5c0fb83370fde4c942f2827d11b2003c4c8831d063e0e240df8159061202d2048c0d5066e11b40bf803901821b8404380910a3e056c19d80a301de2eec47b8b8682b7025400e9325093600e400b82d902b6042c016814d038d056e24d801d012a4c9413e800d001e0b648dd9379029a0bac0e38ee90971024604a801d264a126c01c801705b20704048810b26f23ba40df410ba64a09f40078b5d0b5a1844302842709723b641128ede8123025401c824305862412043c0050936025400e87ef002e0b641b38121028a054c1cb84f48073007400b801b02160b5c4f6849b000a00e40488373098e06d404340398072006c16c8635032221241ad4091803a006c085815b05b2024497d8765150646ea0adc49b001a09f415483b08123042c002801b003a0ddc0a680908217006c06ac01d012a033611981770106007400d8a4f012b007404a8005023d0256374801d000a06f2048c6410f5a092405987ef03de09740e740878166098ca248396803b021c1858087029a01640488223066e00140bf82b7019a007404a833b01b21f443218059044604c413095451b51033602c82d90646088c19b817f1716007415b8b6d16d62d8c1a594b9106e24b49da40959b4236ac6d68da90af2398c9d88cd512420bcc92693a91a61007604a833b010e016419b82df02fe0d74066801d1c9e394406a8e4c803b01641ae817f010e088c19b80950676033416f810b07220b6473785571232590ca8e8883015200743b194e48217435c12c83be819b0b7c5c58b9521ae2e4a04ac17f000a021c06c822300b20cdc16f835d019a02542a490c91f82038cb2140878c86001402c80eb0262021c0ab813702b6042c028839682b7016407581310bd20e5a085c2d900b20e6a043c0590136001402c8131009e051407583c32c1a0e4416c808705320e7c0d483bb0052042c0ad844b02ca06c2043c00500b204c419b804f2c1a0ed42d2826d1e8a021c13982470d8509ce02c83910dd5021e7a28391010e26fa136c00500b204c419b937d072e03aa130c5e500b212d41cc86f7258a2a541ae8778830b04a40c2424fa74e3682118c55d0ab63872094c129046208e6111817f16c908c6094817f0417560c5c041298446075c09480390626082c6c88e1b1826491495c855711060474709420b83ae04a41898223049e0adc0ea80f7105a577408641298446075c36281291b2238741c6855d190a491412c8c12825304a4ac18daa8253156c2bc87b3069658144d587f7122a20b441b8661085619b4499818b125a21fc3ee87db24da1bc4094401d9b22387470d86a1071a157438c8eb70e8a1d246428d4b19ea007405f41d788da075c0bf832d041608e41188477170108e623b8e1e846311b40eb8223077a0a7404a81d5045735d407b88828417088c1de8207ab0638620ebc1d70446081a0ebc1d704460ef20ebce191c3a0cfc0bf8b8103ae0dd444292832736037c6a280bf004e0d341e280371c25081eac183bc83af11dc70e8b811c3e15742bc891313321b243ee4013844605540eb80d70026006c0ea8323059200e414c83490c8209743d680d90e8a0c440f6c2cf027e505c3e8401383ae0a641a481ed02fe08f40098b91000a075402295ef1ab6081c3a385210765081e6d3833d03aa15d44d08c9b04aa02720f6c14b000a1dac0ea41e7893a1bdc1b341d7808a08cc31383b10e5a05543d741cb8be2187c85383628313455411c915a830b093c70f41478c064baa099c39f05c5007e00f90010452482a033c1890241007e00f800b2001007e099801f00ce051c8fa81cb239a46fc14c8fa7046e48542218185245a075c82e812d09ba455a0ebc5ff1f4e134c16c854709ce455c15d836310a620ac4549463127643dc9929220839747d4099801f00ce3e9cb3192f3001a552c16a8443066d05c616c8171084218ec1bc4133803e019c7d391f501f729b416c813301f6003c00692fb05d6168c1d684b906b5019e7cb8f750bb6019a045c9c10115051e00f8fe51ff6176c303814729520ec20a3c2990bb63afc7d3966325e60b6400683b305aa110c156401f9f4e07f47f28ebf03f23fd400f8fff264a3f0c0df8299088606148e6922d1faa051c26982d90a8e139c4028fca837f17944ac83b1001e003453682eb0709007e0fc8ff51d7e3e9c00f922d013302640c281a083770aac27241a18c224ee409992fb001a03ea0c2c2990886081a00fc1f91fea3afc7d386ef003e0a6422191cd1faa051c26982d90a8e139c0a18fca828f04b482e84dd1f95007e3c98ebf1f4e1fbc7e78a4f094e007c7e18a6d05b204ca0a1c787021104ce17d87f28247048c11b82292409048e7f882171ff1045e16b82992701042637782c681f34124105904081db) (ReplayFast.packedGroup 6 0x456c2e3838f00fa1b34365915d22be029486f803d2932448c9c2914900ee01c483e80e11f99029623683c8814302d41b8407d88da06248ad838f00ae10a4062807d1f9a036c01980e120fa01dc8af85ef153501f6236818900ae03148ad85c7071e0d8420789492a6e0b2403e807122ca17b40ce912322be1e3483e81c9214e09aa042c0e100ee41f2036c6cd22b901567e681fd05560fec89d805509a601b4814804704b6437a036c0551e6a3cc406a916509ca3f341fd913b0572021405280ce80ab03548b286111f9a0fec89d861925a6015485890df008e01b4814404781e203b489192cf1f9a07f415c80d522ca011c7988f35017a02840dd40f19f9a45540fd80f1224601f41b0911901f3038483e40f182a644bc007861902623f348aa81d703f6031422f915d0b861b34414916501c2128483e40ed9f9a07f47e683fb22760fc43cc8153225d0356200915b0f1a100c1fd913b0be2171ca8088e3260e035489192cf09a6099206acfcd0f1a0fc2036c06d019f037483e40cd89ca4b52042c00f098650c48af915d0d8e0212062c2d906c102ee3db898114960dec22180b9a0e617942a384b9094902d629b836080eb01d492d40a789b20a4a051c00f1b4d025e007806e8123104405d408f89ba050a044cd75250a575a02bc00f03ad011602b811305b2011203cc17301da0d42037c60702f9016610f820880af0b641b983a9008b023c0954035857210248198156804b003c2464023823e0076b31831480374b2c18a400f8036008c31f800f0126007403c830b04c61eb412492cf02ae51240e8402382fe006c02c8035065a00945ca8057004a00d400d8059065a1f540228287067a008a02bc0450aee009400d803500b20cb419d8339044631cc04b954c804b00d4037804d008a006c1698025067605fc11180890162140c02b8c6a8113006c16980250672011411185031b2501be022806f067e00a4022806f006a0cec19c8089191e17ac1318c1a811300d419d804501622b3c4169253052e3272037c01b006a0b4c012817f171608e401b8b92806b088c0bf803516ca01bc0448035044601140488d91012a006c1118059016204a46d583130182414204bc83b2506088c6d582230626043204ac2231b59024602f953d1b3e4e6c416883724a624b414b950b18ea34ecab6926d25123014382813d19c1017e2ae834b0f6215dc3a482cb274e4fdc9dd8933126a4a0c21c883f00be05b2037c06f105a493401a8223001e08ea037c089006a024401a80950112011400d8059044653ec1a394d5012e01bc6eb4097806a006c1118059035a27446d0409582fe006c111805929f60d1ca6a8b6d16ce27440d6409182fe006c111804500b202445b78b1506262db49fb88c71266506c5b34091844636b4022801b00b2088c03780450036088c189868512ba140c5fe406f8e92531c4998dab00de093a044c035009b088c6d440358036016401a81ad0626024c321801d026201f402681ef2282575428f81aa809b0134022833d02fe0b7c12e836f01de220c929951f1725013601a801b062601640d68045067a090400d833d00b235d4ac188851c3e4a0c61689d129aa394201ac045006a0134035c33d0481013619e804500d600d410983751106494ca8484df023635142bb86c5009a39aa01ac06b008a006c02c86c5067a02247539583006a231c7214089808a01ac0148e6e80d701140bf833d04c601ac1208bbb29fe2c92035cbbf29fe2ca201ac33d06ea220c9299509023635142bb804d092e00d4742404d867a0dd444289232506202c44195830f6215748c694fb27363b740c585290b9602b4522864d11e219c2022c00f016d00a601b8034803b006c02c80f08037006c374800f00360afc00e92e914da047a00ec00f016e020c00e8151046a025a00ec01d010600a4007801b057e01143f783b10bca0e940a5815102aa04bc15a816f054e01aa00ec17f009a003c014801b0dc20d4416983592a921fa418b83210676036418180ef0dce099c04182bf055605440aa92c1041e0b3c0f0801d054200dc17380cf1a01013600d82d3010600a415f800f008a0ec4370829506a100a6007802906161eb49dc80828053055400d82bf0f5e00a402293d08053003c974878502a2025a00ec26301820b04178401b801e006c00e801302aa00a402682db0f5900a6320801a803b003c00e96630245007600d800f01d64ee418587ac8037003c00e801b02aa0534014966302624c141e3937f14da0034375833127ca0734a2f89c88053006c0aa81228037088c048801b001e0f3498283c72cc64ba482e800d0b46098c0f78157076604548a0401b801e075400d802901d6052c0b581f9054900a6048801b01d6011404a8339001e0e941d9801b01d6078404a8091003603ac044801d0672003c3be80fd04021124022802902fe028c08a8283014e097406c40a3812a006c075801d0672003c19883a3013605441b34095812a003c0ea8263046a48ea00dc091001e075400e85db0dca097405c817f05ae036415682d32b7604840c280490035025600e809503d60ca410b81f92095025604a904904523eea04ac237042e3ee2048c00f02720314026408781f2085c0ca903e80730bbc0fc81952085006e00d827e805b0a64233401d810e007401c804d022e05fcab2931d005a)))) (q (q (ReplayFast.packedGroup 6 0x16e026805b05920b4c2b6813f1451016e1698dac809b0b4c0268dad067a0b4c026856d1aea560c44188851c3e494c941816d0232095461694d500c23942026c2d903aa08ac0264053892e1ecc6ba9583067a155c441888524b210e44cc925310fe4a0c06580c9281a05b4aeb869f023602b454e404d80ba0b640ea95ef1a62016c6d080531b56018c16c81d50a060132031c52b05fa06cc66a9637105a494c1824053abde34c402f94f51cc636a45fd805319a9016e02e805b1b5653d496f405b85b20754af78d3105a615b43c78cd50686016c026823b023a24d4416883f089e05b46c8811900c3002c15c89d080b714ac29a8e790e52516426584c70a42016c56e405d801e369c02e800f0a5614d40308e4b1cce065c55a406185b20754af7800f00c208b416c800f05a639946ad8e67013a398c0298d0680c3260c733405d85b2075402e806b05b207540078e650366341cb1b80f71059017616c81d5001e14d419e805d1a0e06e40d982411cf9017616c81d52bde003c74a8207001e39946ad800f0a42392a02dc72911a90156185812680a701cc087404f801e123402781670e4e2352027c2230093003c1344047a602151a01fc14b0015007616c8299055a001c005811f09ce110c00e85468067588c734401f823e006e00d800a802b024c00540138bea0ac40c191aa8017002c009801501ae00fa00ac00b0796002c0ee80130016001405b8015001e05cc3ce821d03ca055400f40158026029c13b4013801600bc00a81510026026c0028285016e0a6415692e905a6136c01982930092070a019d20503f2482200ac00b28de0aac002812d053e05540a8802508864ba4019832503a6129c003802f046a136c0c08f8721e646c405c8015242100ce0058005004a4ba4221946f055604b414f815502a2001c017803303ba136c00f8f8701724842019c00709b63e1c8c190f301720af413d401f805e08bc11a84db030246c40bc91828017002c006c123037a01a40069217046e3ff2006c1fd03f23fe2005c00b001a020c00e811f000e026200ecec703fa3e7a006c00b023e00bc01984dd016e0b6427c91bb064a2604061801f003a46d400691cd26e2011c7fe8fd7047e170c3c681ca808f07f48c490532382173c10688c4803b00cc26e812f003900ce80381fd245500768e6801d03fa47040849228803b3ff4802808f1fad002e00583b7062a003c01784db016e0e2c27c83770f4209d2005c00f005e002c00e8315009e01448799183008e088c0ea8293006605ca023c02f071613e4019c79d057a484200ec00b001a4bd2005c0470066002c00e82d909a60c548c08fc1001e01bc003802f00aa1e8c3ce91bb042a297419590071fba1e1403085ff050246640298fc480ab002c00e800f062a01bc2698ec70f0a181c003802f00b612bc14788b70d8212348e6829902e23f5c2728363200d011e00785db0c4e114417a804700de0e2c0b982930259011eaa584a70bb60bd43138451000e00bc3c280471f0e0ddc09682930f3a145c90881d903c60a7c8d8918300ce43ec17640478c4e552c221932d000e4604b3195f505a900ce007848d001e0c540378785230242d40178fe90c0e3de40038299239a598c8d284d305b205c4272854723f612541b182bb058e214c377882b260e049414780dd000500be79a8f31008e4554007802f057200cc8ad80552292181c97a806f0796598c0068fcd05b205c48d1800b2a9644ea02ac04722aa00bc15c805504523f3202ac03303d6456a019c04722aa00bc15c8251044a07f489d91491f9a00142cb402f80aa437c0178fcd0066456c023915500da102489d82c502aa44ba02ac02f02a23f32017c08100e200bc88781df02ad00be019915b008e4554040805500e2088c031874502ae0b7c86f802f229201742f9806d1e6617249c180430f262044438916320f2448c12f84d3233501c6019915b008e45540408055229202cc81991630f2601c49c1910e80e300cc8ad804722aa020402a80b32066458c8a488d10066456c0239155010201540598325094e238c98380e503be44ba036c03322b6094411281fd227645241668fcc8067011c8aa800f0066103424640339f9a011c8aa800f091a088c019406380c64522019c04722aa101c89d80330802452402e800f03b2078c0219123221e204c22e85d5261608b4832819e80c7459427c84d903a9011e00781d7008e018c10b914880c7018c0238071227611b4034d2f32cc6003419b954a80c7011c0fc915a808f10a4038913b018a0e741b082c900ea456c236804722be018c7e6808501d5018e038913b0b2e4524a47907d01be018c81482b3269e01b2023d15b00d2011c83e40698d9601c489d80e11f9a07fc2cb88b105d24522023d15b0d9601c489d80d9048a08b489180471f9a165c8a480690565011e8ad846d0102038c23580eb2052011c86f407580e244ec1b082c9073a070c1fe8fcd2292017403a915f0bf20384071825720fa40a4451931701b2215c891822d260501d6038913b06c20b4c0a380c507fa452414c812d09b245940078645206101c60ca80751f9a015c0628071071e11b40488a7f01f101d602b842900e20e3c236840506c20c9c8a482d30592051c03a81e522be41f488785f900c64aa495b825680e3015c2368189071e02842368189018a) (q (ReplayFast.packedGroup 6 0x40138007005601141df8e4d0aae58dcaeb81631a1202a407f81a506024eca015c003001235d4441925306da00340ea950902320212013c08b0019006e007809880330214045814b001e01ec04140158002000c2bc89ad1851004e4418579253500360008e1b2b06000a004cb9300030004004800b001a004c00a841880270024322800a801b002c027800d0c720bd40f4837c801b013c14c801906160df4b1d87ae801300040a6814b001a0024322804f0532006443584f10f590026027829900320034004886b0f5a18449ab40098c8a0032000c0030022000415c80850296002400d82b906da02140a58009061618ec0a28007055611b422984510886004c01580270f521814036899723fe080c024402788861144185806f064a18c431d8075004d00ae0ae93272be9009e034807106f20a0c8ff40138c321a749e48d7480130c2c01f93470f59000601280010012523c204840707f60c2c46a87e7006a0a6c9a887bd0cae074453b805100de445cafa4009804a0004204840700060db40088013004e075418587af0f5a00d42f2874500561ee419985b70326002491e820500ee0134023402b86da00ac19e80c10426057c82990550d8e415a015c25500ba03640f690d1219a1b1c86540278006000400980250616102420383fb055600443d787ad006a179454f813509d2014c1028031134a00ac0258047047e35cc36385c3123a4832009c0250812101c1fd82ab0bc2089c009805306161ebc3d68149006a195409a84e9006257d402c401386160094204840707f61ebc3d69243006a004c16881cf06a6205a009c36d0026012411081d080271ebc12a81d114ee018c39b914080030094019856b000600441b68033004e0094021803b25aa100c12484a10c224b3c50a80472bea00bc155830b11aa074492181571ae200040d3822100b60de402c8657047e35cc36385c30026470a007c00f00f1006600c83568103003c0cd407180322152037c019097101b600c816080d300648394067803213da031c00f0d2d016600c854680ab003c70c404f80320ab201dc00f04d20c2c04988d501664b5412482a30119009e00180110066010c01282ab06da00144ab814f0eb602cc12483c3061623545a68027018251240e881a3048a091cafa804700761edc06688df009b08fc6b986c721a2037482b403b801e030434b823f00b235ca013c3c304920c2c5a6895711aa03cc013825506d6068c01d85b1292a063a023cffd2196037482940438fce0092019c645004900c600c92a7008d004600180630022008c03592450aba155c033808100d9008e0078e191d7601aa008c00f040e0064007806f00620aac15c8085000e0c2c0a581450066009c19981f50022008c004803f2a96114c2288443074e57d46b8816701722804869807120ce0a2c6834033801e021408c8961006500c601882990692013419e8579134209540344031801e081a001c2230006028a00ec66b0705000e1118da9003200c45b28003035a06cc02781d5000a009c1a2801d060e018406082c11f7a09945fd8cd5117a084414688190332032c021401d800a0094005813500aa4bd400e4055801e002c08c8025007e0c54228954b01d2343c18b831b04d20764129869d079d013e00c8003035a0a74269804f004a002c02a808102960c5485d85410175013e00c81ad060e023c0278dac811f03dc416810c800700640d6882f00ba05ec33d80250c5e023c0ea8003071e15ac30887e6811f18bc0a4876507822512001c82f1396368403083190e0a06cc24b80b10006041c66a403196ca36aca7a8031296e4b7c63440318062023c6d44045808a0212047c0271b5900c673d8061011e003c14c82b9010a41740a6814b01060c5422984431b5a01e419980190bb6417400380112a9600246b895f50a8e02e424e87a90c0a1e0c0f181670fa23f0484790c10062434a04dc01906aa126c14e84c4813300fc03dc085049201ec9b88350807f00fc041408f80320e52045c01906c1021600c83610015020600c829927e239e43948747035a0c7433c821b061611145c7860502c101f6062800a80ef0064025844b017901d614e808a80e70ae44634071834a04ea02cc00f00b10086007802080df003c5c8406d801e392a035c00f184d01a60078c9a80cf003c7334063801e3992030c2231b21017614e8eaa80b71be407a4053803214fc30081a88033088c00c404d801e39a200cc2c905a600645cb8053009a006416c81d505921d245c9405380a60cf416982c900320b640ea8213172d014e164801916c9013600c82c916ca013400c82d903aa0b242b6833d00a60bf402d87b306ea084cac18883110a222c3a287510e9a493494187dd0d3e01745ca81b3171e03445a3405d80320b640ea82c90ada14ac29a855d0156065c43e84971715016e16982c900322e5a029c33d00320b241698375110649345cb801905b2075416493ab16b10136164800f1722006602d82d3009a0b6400781d505920064500951f24a6220c9288d750431006600c805b009a0b640ea856d0a5614d4af794b718d2315c02982fd067a35d464a9259042622140cb8745171e21e200cc05b00ba52dc02d804d05b2003c0ea82c905a60184077801924a101869fb899918d1017616c800f0592016c0268a0127c220fc49a893d03a9) (ReplayFast.packedGroup 5 0x88c00580070e922dbc6ba8885250657740458b888017002c111800316c9002e001800b0102000c0098d75110a560c9418b89001a2eac00a8b5500322e2ca6a800e8033000c1a68865177d005600180011aea00345d5888525062bc4b1b8bbf17161edc02240139aea220c92687db0a3a4914007c00304aa2c6a005cd75110649343ec800a801b000404582348017000c5cb40098002088c0018009065e2db2004c00100120b941d54009800600045af95bd2989001e0008009066e001a004c001000605fc1268b8a800f08d405b40058722061c0168763134a10843cf80668007088c001808b001e00140118003001e05a40608057000a024c6ba9583011222144448c1314b2384c16e8fbd2506207c28f81f101ce33d408081050192032c376809e800b003c0b480c100c22fec051810d001235b4419928318d2201c00c834f02221a741704003800e009400184530039000e0038025001e0014057800d00d6000c0058d75002630b2002c001004a007c0008005002a0f640a6807c802b004404b904d04523ef2003c015001e009c01484652c7201940208006805303040b48011010e025c01c4027809e0a6416b80d2803f08d40ea4015801e0054027802508a20076005814b003d005614c829d00c5003e000800f002a0184058855b0446283c05180571cf636ac3db805d06aa0d9432e867b0e0a32f4634834f1b5a006494188ab2972113cb03843d08760c3466a8527083a00f437a851f08aa043c6d085ed1a62040c1c995f9148a229a00cc001044636b4499883b298e588c3a2874b0232092c6984015ab060004111800f1aea2214941801d00322bc400a96371c3a0be47098d4b013606340ea401d801e01546ba8889100e015c013829d00ba06dc027865d0cf6115401286d50c32024c0d2830104aa07bc0ed801c804f000419e82311c3a463401b80290e0a384c19a8e14803b0cf4ac18e1f00aa2b346424019ab0633d200ac0011b760b9c442951d2506387cb1b81f31c25003e00a80110031000e00080110006003c11e807e802b20bc00a8e6f012a00041a58d75006e00a44428e51069a396a00ac001105e088c00a8dab067a35d41208883017e494c5d6807c802b0004008882f0af2157402f80b7038a01f4002814d028a06bc93693b104e21c149f340118f0a0002006c0af17f50026031801d20a900060bf8000800f0244979813080070ae400d4001800600241b6800d000200446ba8883110a494c9268923000e197476e8e6b0f6e006434886790d1639b41df94b7002a4f84a63940d008a327408c80c70e8a1a7413789950281001e0018d75110a4a0c19e836d001a))) (q (ReplayFast.packedGroup 2 0x4400d80078446000c5b28d75000e002c15c8885250657740018b808017000c5cb80010446000c005874b0e92075400b8b58800f000c1118b650446000c00681d5066e2e2c0448007000602c45c040078446000c00681d5066e2e2c1c8800700161d1404480a90ec6061c232806707422692006c0010006) (q (ReplayFast.packedGroup 1 0x1cc5ca40018006001c00582b9065a2e2c0008391000a02a400481370eea092c0104005857204cc17183a100090006111800100062e2c28181d48017) (ReplayFast.packedGroup 0 0x5fc001822316ca000c1058003000e002c15c832d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36349 : (runProg 6 (evenMask 217) (s36349,get4 s36349 0) p36349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h31 h39 h44 h64 h72 h76 h80 h84 h88 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R (R Z6877 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z4498,Z7773,(R u93 Z1082 93)⟩,⟨Z1850,Z5461,Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z5775,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z141,Z3613,Z7084,Z141⟩,⟨Z1307,Z4618,Z1307,Z1307⟩,⟨(R Z2051 u39 39),Z5549,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2772,Z5849,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z465 14),Z3829,Z7310,(R u14 Z465 14)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z4718,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u44 Z2244 44),(R (R Z5625 u39 39) u103 103),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u113 Z2939 113),Z6170,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4334,Z7537,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5277 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3050,Z6584,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,Z6911,(R u65 Z29 65)⟩,⟨(R u88 Z1134 88),Z4534,Z7834,(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),(R (R Z5481 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2651 u20 20),Z5797,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,Z7118,(R u65 Z227 65)⟩,⟨Z1354,(R (R Z4637 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2121 109),(R (R Z5565 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2792,Z5869,Z2792,Z2792⟩⟩,⟨⟨(R Z533 u12 12),Z3873,Z7330,(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),Z5217,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),Z5647,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2978,Z6256,Z2978,Z2978⟩⟩,⟨⟨(R Z907 u20 20),Z4364,Z7593,(R Z907 u20 20)⟩,⟨Z1751,Z5296,Z1751,Z1751⟩,⟨(R u49 Z2505 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3087,(R (R Z6672 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,Z6993,(R u65 Z62 65)⟩,⟨(R u88 Z1178 88),(R (R Z4560 u39 39) u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1950,Z5503,Z1950,Z1950⟩,⟨(R u84 Z2672 84),Z5814,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3735,(R (R Z7144 u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨Z1390,Z4660,Z1390,Z1390⟩,⟨Z2180,Z5582,Z2180,Z2180⟩,⟨(R Z2838 u103 103),Z6016,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z557,Z4203,Z7365,Z557⟩,⟨(R u29 Z1505 29),Z5236,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5667,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2997,Z6408,Z2997,Z2997⟩⟩,⟨⟨(R Z960 u20 20),Z4420,(R (R Z7622 u64 64) u128 128),(R Z960 u20 20)⟩,⟨Z1799,Z5419,Z1799,Z1799⟩,⟨Z2522,Z5741,Z2522,Z2522⟩,⟨(R Z3180 u64 64),(R (R Z6747 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z7044,(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4595,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1971,Z5530,Z1971,Z1971⟩,⟨Z2742,(R (R Z5830 u39 39) u103 103),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z360 8),Z3794,Z7206,(R u8 Z360 8)⟩,⟨Z1414,Z4686,Z1414,Z1414⟩,⟨Z2209,Z5607,Z2209,Z2209⟩,⟨(R u88 Z2876 88),Z6080,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4242,Z7395,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5258,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3031,Z6510,Z3031,Z3031⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4458,Z7730,(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u44 Z1826 44),Z5436,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2554 113),Z5757,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3255,Z6840,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,Z6884,(R u1 Z11 1)⟩,⟨Z1095,Z4510,(R (R Z7786 u64 64) u128 128),Z1095⟩,⟨Z1857,(R (R Z5465 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u113 Z2605 113),Z5784,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3617,Z7089,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1322,(R (R Z4623 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2073,Z5553,Z2073,Z2073⟩,⟨Z2776,Z5853,Z2776,Z2776⟩⟩,⟨⟨(R Z483 u12 12),Z3843,Z7315,(R Z483 u12 12)⟩,⟨(R u76 Z1458 76),Z4726,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 Z2250 44),(R (R Z5629 u39 39) u103 103),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2953,Z6192,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4340 u39 39) u103 103),(R (R Z7556 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5284,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u44 Z2440 44),Z5713,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u44 Z3055 44),(R (R Z6599 u64 64) u128 128),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R (R Z6931 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1140,Z4542,(R (R Z7841 u64 64) u128 128),Z1140⟩,⟨Z1924,(R (R Z5485 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2659,Z5801,Z2659,Z2659⟩⟩,⟨⟨Z247,Z3668,Z7126,Z247⟩,⟨Z1358,(R (R Z4642 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u44 Z2140 44),Z5569,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2809,Z5954,Z2809,Z2809⟩⟩,⟨⟨(R u76 Z541 76),Z3877,Z7345,(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),Z5221,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5651,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2984,Z6272,Z2984,Z2984⟩⟩,⟨⟨(R u84 Z923 84),Z4370,Z7599,(R u84 Z923 84)⟩,⟨Z1756,Z5301,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z5729 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z6687 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7001,(R u65 Z67 65)⟩,⟨(R u88 Z1182 88),Z4564,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1956,Z5508,Z1956,Z1956⟩,⟨Z2681,(R (R Z5818 u39 39) u103 103),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z302 8),Z3758,(R (R Z7151 u64 64) u128 128),(R u8 Z302 8)⟩,⟨Z1396,Z4667,Z1396,Z1396⟩,⟨(R Z2184 u108 108),Z5588,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2843,(R (R Z6027 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z594 76),Z4215,(R (R Z7369 u64 64) u128 128),(R u76 Z594 76)⟩,⟨(R u29 Z1509 29),Z5240,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5671,Z2329,Z2329⟩,⟨Z3005,Z6418,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z971 84),Z4434,Z7691,(R u84 Z971 84)⟩,⟨(R Z1813 u103 103),Z5424,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2526 49),Z5745,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3202,Z6770,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,Z7054,(R u1 Z104 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4600,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1975,(R (R Z5534 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2749,(R (R Z5834 u39 39) u103 103),Z2749,Z2749⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3810,Z7248,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4696,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2231,Z5611,Z2231,Z2231⟩,⟨(R u88 Z2885 88),(R (R Z6098 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z724,Z4248,Z7492,Z724⟩,⟨(R u93 Z1595 93),Z5262,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2363 109),Z5693,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3035,Z6524,Z3035,Z3035⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4467,Z7738,(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1830,Z5442,Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3261 u128 128),(R (R Z6847 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z6892,(R u65 Z21 65)⟩,⟨(R Z1118 u24 24),(R (R Z4522 u39 39) u103 103),(R (R Z7795 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨(R Z1866 u108 108),Z5472,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2615 113),Z5788,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3632,Z7096,(R u76 Z182 76)⟩,⟨Z1330,(R (R Z4627 u39 39) u103 103),Z1330,Z1330⟩,⟨(R (R Z2081 u72 72) u103 103),Z5557,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2780,Z5859,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z499 76),Z3850,Z7321,(R u76 Z499 76)⟩,⟨(R u29 Z1472 29),Z4732,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 Z2259 44),Z5634,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2964,Z6220,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4346,Z7579,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R (R Z5288 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u80 Z2476 80),(R (R Z5717 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u44 Z3062 44),(R (R Z6626 u64 64) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,Z6950,(R u1 Z38 1)⟩,⟨Z1161,Z4551,(R (R Z7852 u64 64) u128 128),Z1161⟩,⟨Z1937,Z5490,Z1937,Z1937⟩,⟨(R u84 Z2663 84),Z5806,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3689,Z7133,(R u14 (R u8 Z262 8) 14)⟩,⟨Z1368,(R (R Z4647 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u44 Z2151 44),Z5573,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2818,Z5968,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z545 76),Z3881,Z7353,(R u76 Z545 76)⟩,⟨(R u93 Z1497 93),Z5226,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,(R (R Z6290 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z934,Z4381,(R (R Z7604 u64 64) u128 128),Z934⟩,⟨Z1761,Z5305,Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z5733,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6704,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R (R Z7015 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1193,Z4578,Z1193,Z1193⟩,⟨Z1962,Z5516,Z1962,Z1962⟩,⟨(R u49 Z2693 49),(R (R Z5822 u39 39) u103 103),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z343,Z3763,(R (R Z7169 u64 64) u128 128),Z343⟩,⟨Z1406,Z4672,Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z5598,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6036,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4222 u39 39) u103 103),Z7374,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1531 93),Z5244,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5676,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3016,Z6436,Z3016,Z3016⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4442,Z7703,(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1818,Z5428,Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z5749,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3208 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,Z7059,(R u65 Z118 65)⟩,⟨(R u29 Z1267 29),Z4604,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2043 8),Z5538,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2757,Z5839,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z3816,Z7259,(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),Z4701,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2235,Z5615,Z2235,Z2235⟩,⟨(R u49 Z2901 49),Z6118,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 Z755 80),Z4314,Z7513,(R u80 Z755 80)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5268,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u45 Z2385 45),Z5699,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3042,Z6536,Z3042,Z3042⟩⟩,⟨⟨Z1042,Z4479,(R (R Z7747 u64 64) u128 128),Z1042⟩,⟨Z1834,Z5449,Z1834,Z1834⟩,⟨(R u49 Z2577 49),(R (R Z5765 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3319,(R (R Z6855 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z6904,(R u65 Z25 65)⟩,⟨(R u88 Z1124 88),Z4527,(R (R Z7811 u64 64) u128 128),(R u88 Z1124 88)⟩,⟨(R Z1870 u108 108),Z5477,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,(R (R Z5792 u39 39) u103 103),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z7101,(R u1 Z200 1)⟩,⟨Z1349,(R (R Z4632 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u45 Z2096 45),(R (R Z5561 u39 39) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2785,Z5865,Z2785,Z2785⟩⟩,⟨⟨Z512,Z3860,Z7326,Z512⟩,⟨(R u93 Z1485 93),Z5213,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5643,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2972,Z6238,Z2972,Z2972⟩⟩,⟨⟨Z900,Z4356,Z7588,Z900⟩,⟨Z1736,Z5292,Z1736,Z1736⟩,⟨(R u49 Z2494 49),Z5721,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u44 Z3072 44),Z6660,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R (R Z6970 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4556,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1946,Z5499,Z1946,Z1946⟩,⟨Z2668,Z5810,Z2668,Z2668⟩⟩,⟨⟨Z292,Z3726,Z7139,Z292⟩,⟨Z1376,Z4652,Z1376,Z1376⟩,⟨Z2170,Z5577,Z2170,Z2170⟩,⟨Z2831,Z5996,Z2831,Z2831⟩⟩,⟨⟨Z550,Z3947,Z7359,Z550⟩,⟨(R u29 Z1501 29),Z5231,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5661,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,(R (R Z6398 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z955,Z4394,Z7609,Z955⟩,⟨Z1785,Z5309,Z1785,Z1785⟩,⟨(R u113 Z2517 113),Z5737,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6722,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R (R Z7035 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u88 Z1231 88),(R (R Z4589 u39 39) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1966,Z5525,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3769,Z7175,(R (R Z350 u72 72) u103 103)⟩,⟨Z1410,Z4680,Z1410,Z1410⟩,⟨(R u44 Z2197 44),Z5603,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2869,Z6066,Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4227,Z7386,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2337 45),(R (R Z5682 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3026,(R (R Z6448 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4449,Z7720,(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6829,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,Z7064,(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z4608,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,(R (R Z5543 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2768,Z5845,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R (R Z7282 u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z4710,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R Z2239 u108 108),Z5620,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2927 113),Z6148,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z768,Z4322,(R (R Z7530 u64 64) u128 128),Z768⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5273,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2398 45),Z5704,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3046,(R (R Z6566 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z1065,Z4487,(R (R Z7767 u64 64) u128 128),Z1065⟩,⟨(R u44 Z1838 44),Z5455,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2587 49),Z5770,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3324,(R (R Z6862 u64 64) u128 128),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R (R Z6880 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),Z4502,Z7774,(R u93 Z1083 93)⟩,⟨Z1851,Z5462,Z1851,Z1851⟩,⟨(R u113 Z2602 113),Z5776,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3614,Z7085,(R u8 Z148 8)⟩,⟨Z1315,Z4619,Z1315,Z1315⟩,⟨Z2067,Z5550,Z2067,Z2067⟩,⟨Z2773,Z5850,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z466 14),Z3830,Z7311,(R u14 Z466 14)⟩,⟨(R u84 Z1454 84),Z4719,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u44 Z2245 44),(R (R Z5626 u39 39) u103 103),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2942,Z6182,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4336,(R (R Z7538 u64 64) u128 128),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5278,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z5710,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3051,Z6588,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3401,Z6912,(R u65 Z30 65)⟩,⟨(R u88 Z1135 88),Z4535,(R (R Z7836 u64 64) u128 128),(R u88 Z1135 88)⟩,⟨(R u109 Z1906 109),(R (R Z5482 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2652 u20 20),Z5798,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7119,(R u65 Z232 65)⟩,⟨Z1355,(R (R Z4638 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5566,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,Z5870,Z2796,Z2796⟩⟩,⟨⟨(R Z534 u12 12),Z3874,(R (R Z7331 u64 64) u128 128),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),Z5218,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5648,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z6260,Z2979,Z2979⟩⟩,⟨⟨Z908,Z4366,Z7595,Z908⟩,⟨Z1752,Z5297,Z1752,Z1752⟩,⟨(R u113 Z2506 113),(R (R Z5726 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3093,Z6676,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z6995,(R u65 Z64 65)⟩,⟨(R u88 Z1179 88),Z4561,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1951,Z5504,Z1951,Z1951⟩,⟨(R u84 Z2673 84),Z5815,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z298 u78 78),Z3739,Z7146,(R Z298 u78 78)⟩,⟨Z1393,Z4662,Z1393,Z1393⟩,⟨Z2181,Z5583,Z2181,Z2181⟩,⟨(R Z2839 u103 103),Z6020,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z564,Z4206,Z7366,Z564⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5237,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2325 109),Z5668,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,Z6412,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z967 84),Z4422,(R (R Z7629 u64 64) u128 128),(R u84 Z967 84)⟩,⟨Z1800,Z5420,Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z5742,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3181 u64 64),Z6759,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z7045,(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4596,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1972,Z5531,Z1972,Z1972⟩,⟨Z2743,(R (R Z5831 u39 39) u103 103),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z366 8),Z3797,Z7216,(R u8 Z366 8)⟩,⟨Z1417,Z4687,Z1417,Z1417⟩,⟨Z2215,Z5608,Z2215,Z2215⟩,⟨Z2878,Z6084,Z2878,Z2878⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4243,(R (R Z7396 u64 64) u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),Z5259,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),Z5688,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3032,Z6512,Z3032,Z3032⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4462,(R (R Z7731 u64 64) u128 128),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u44 Z1827 44),Z5438,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2555 113),Z5758,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3258 u128 128),Z6842,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,Z6885,(R u1 Z18 1)⟩,⟨Z1105,Z4518,(R (R Z7790 u64 64) u128 128),Z1105⟩,⟨Z1860,Z5466,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z5785,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3618,Z7092,(R u76 Z176 76)⟩,⟨Z1323,(R (R Z4624 u39 39) u103 103),Z1323,Z1323⟩,⟨(R (R Z2078 u72 72) u103 103),Z5554,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2777,Z5854,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z488 76),Z3845,Z7316,(R u76 Z488 76)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z4727,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u44 Z2253 44),(R (R Z5630 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2958,Z6204,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4342,(R (R Z7563 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5285 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u44 Z2446 44),Z5714,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3056,(R (R Z6600 u64 64) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z35,Z3427,Z6946,Z35⟩,⟨Z1146,Z4546,(R (R Z7842 u64 64) u128 128),Z1146⟩,⟨Z1927,(R (R Z5486 u39 39) u103 103),Z1927,Z1927⟩,⟨Z2660,Z5802,Z2660,Z2660⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3670,(R (R Z7127 u64 64) u128 128),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1359,(R (R Z4643 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2146,Z5570,Z2146,Z2146⟩,⟨(R Z2810 u39 39),Z5958,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z542 76),Z3878,Z7347,(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),Z5222,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z5652,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,Z6280,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z924 84),Z4371,Z7600,(R u84 Z924 84)⟩,⟨Z1758,Z5302,Z1758,Z1758⟩,⟨(R u113 Z2510 113),(R (R Z5730 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3102 u108 108),(R (R Z6688 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z7003,(R u65 Z68 65)⟩,⟨(R u88 Z1184 88),Z4565,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1957,Z5509,Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R (R Z5819 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3759,(R (R Z7162 u64 64) u128 128),(R u8 Z305 8)⟩,⟨Z1401,Z4668,Z1401,Z1401⟩,⟨(R Z2185 u108 108),Z5589,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2846,(R (R Z6028 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4218,Z7371,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5241,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2330 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3006,Z6420,Z3006,Z3006⟩⟩,⟨⟨Z979,Z4435,(R (R Z7696 u64 64) u128 128),Z979⟩,⟨(R Z1814 u103 103),Z5425,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2527 49),Z5746,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3205 u128 128),Z6774,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z113,Z3564,Z7055,Z113⟩,⟨Z1254,Z4601,Z1254,Z1254⟩,⟨Z1976,Z5535,Z1976,Z1976⟩,⟨Z2750,(R (R Z5835 u39 39) u103 103),Z2750,Z2750⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3811,Z7251,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R (R Z1438 u12 12) u20 20),Z4697,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2232,Z5612,Z2232,Z2232⟩,⟨(R Z2887 u128 128),(R (R Z6100 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4250,Z7493,(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨Z1604,Z5265,Z1604,Z1604⟩,⟨(R Z2381 u78 78),Z5695,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3037,Z6528,Z3037,Z3037⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4470,(R (R Z7740 u64 64) u128 128),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1831,Z5444,Z1831,Z1831⟩,⟨Z2574,(R (R Z5762 u39 39) u103 103),Z2574,Z2574⟩,⟨Z3263,Z6848,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z6893,(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),(R (R Z4523 u39 39) u103 103),(R (R Z7796 u64 64) u128 128),(R Z1119 u24 24)⟩,⟨Z1867,(R (R Z5473 u39 39) u103 103),Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3633,Z7097,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1341,(R (R Z4628 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2082 u72 72),Z5558,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2782,Z5862,Z2782,Z2782⟩⟩,⟨⟨(R u76 Z500 76),Z3854,Z7322,(R u76 Z500 76)⟩,⟨(R u29 Z1477 29),Z5208,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5635,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2965,Z6228,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4350,Z7580,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,(R (R Z5289 u39 39) u103 103),Z1729,Z1729⟩,⟨(R (R Z2482 u108 108) u128 128),Z5718,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u44 Z3066 44),(R (R Z6627 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,Z6957,(R u1 Z39 1)⟩,⟨Z1167,Z4553,Z1167,Z1167⟩,⟨Z1940,Z5491,Z1940,Z1940⟩,⟨(R u84 Z2664 84),Z5807,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z263 8),Z3715,Z7135,(R u8 Z263 8)⟩,⟨Z1369,(R (R Z4648 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u44 Z2152 44),Z5574,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2820,Z5980,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z546 76),Z3882,Z7354,(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z5656,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R (R Z6291 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z936,Z4386,Z7606,Z936⟩,⟨Z1762,Z5306,Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z5734,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6706 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3503,(R (R Z7026 u64 64) u128 128),Z87⟩,⟨Z1200,Z4583,Z1200,Z1200⟩,⟨Z1963,Z5522,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3764,(R (R Z7171 u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1407,Z4676,Z1407,Z1407⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨(R (R Z2865 u24 24) u64 64),Z6046,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4223 u39 39) u103 103),Z7375,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1533 93),Z5245,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z5677,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3018,Z6440,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1018 84),Z4443,(R (R Z7704 u64 64) u128 128),(R u84 Z1018 84)⟩,⟨Z1819,Z5429,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z5750,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3209,Z6809,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7060,(R u65 Z125 65)⟩,⟨Z1278,Z4605,Z1278,Z1278⟩,⟨Z2044,Z5540,Z2044,Z2044⟩,⟨Z2759,Z5841,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R (R Z7264 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u76 Z1442 76),Z4702,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2236 u108 108),Z5616,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u49 Z2913 49),Z6120,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u80 Z757 80),Z4316,(R (R Z7521 u64 64) u128 128),(R u80 Z757 80)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z5269 u39 39) u103 103),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2386 45),Z5700,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3043,Z6548,Z3043,Z3043⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4482 u39 39) u103 103),(R (R Z7758 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨(R u44 Z1835 44),Z5451,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2578 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3320,Z6857,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,Z6906,(R u65 Z26 65)⟩,⟨(R u88 Z1125 88),Z4530,(R (R Z7814 u64 64) u128 128),(R u88 Z1125 88)⟩,⟨Z1871,Z5478,Z1871,Z1871⟩,⟨Z2645,(R (R Z5793 u39 39) u103 103),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3642,Z7102,(R u1 Z201 1)⟩,⟨Z1351,(R (R Z4634 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u109 Z2110 109),(R (R Z5562 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,Z5866,Z2786,Z2786⟩⟩,⟨⟨Z525,Z3861,Z7327,Z525⟩,⟨(R u93 Z1486 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5644,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2973,Z6242,Z2973,Z2973⟩⟩,⟨⟨Z901,Z4358,Z7589,Z901⟩,⟨Z1737,Z5293,Z1737,Z1737⟩,⟨(R u49 Z2496 49),Z5722,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3074 u64 64),Z6664,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z6984,(R u1 Z43 1)⟩,⟨(R (R Z1173 u24 24) u31 31),(R (R Z4557 u39 39) u103 103),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z1947,Z5500,Z1947,Z1947⟩,⟨(R u84 Z2669 84),Z5811,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3729,Z7140,(R (R Z294 u72 72) u78 78)⟩,⟨Z1380,Z4654,Z1380,Z1380⟩,⟨Z2171,Z5578,Z2171,Z2171⟩,⟨(R Z2834 u103 103),Z5998,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z551,Z3963,(R (R Z7361 u64 64) u128 128),Z551⟩,⟨(R u29 Z1502 29),Z5232,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z5662,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,(R (R Z6399 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R Z957 u20 20),Z4404,Z7610,(R Z957 u20 20)⟩,⟨(R Z1786 u39 39),Z5310,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2518 113),Z5738,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6723,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z7039,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z4590 u39 39) u103 103),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1967,Z5526,Z1967,Z1967⟩,⟨Z2731,(R (R Z5827 u39 39) u103 103),Z2731,Z2731⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3773,Z7180,(R (R Z351 u72 72) u103 103)⟩,⟨Z1411,Z4682,Z1411,Z1411⟩,⟨(R u44 Z2198 44),Z5604,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u88 Z2870 88),Z6068,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4230,(R (R Z7387 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5251,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5683 u39 39) u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3028,Z6494,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1023 84),Z4450,Z7721,(R u84 Z1023 84)⟩,⟨(R u44 Z1823 44),Z5433,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2551 113),Z5754,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6831,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7066,(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z4612,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2048 8),Z5544,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2769,Z5846,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z452 65),Z3824,(R (R Z7291 u64 64) u128 128),(R u65 Z452 65)⟩,⟨(R u84 Z1448 84),Z4714,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2240 u108 108),Z5621,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2928 113),Z6164,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,Z4326,Z7531,Z776⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5274,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2409 109),Z5705,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3047,(R (R Z6567 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u93 Z1070 93),Z4490,(R (R Z7768 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1845,(R (R Z5456 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z5771,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3325,Z6869,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R (R Z6882 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u93 Z1088 93),Z4506,(R (R Z7775 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1854,Z5463,Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z5777,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z154 8),Z3615,Z7086,(R u8 Z154 8)⟩,⟨Z1317,Z4620,Z1317,Z1317⟩,⟨Z2068,(R (R Z5551 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2774,Z5851,Z2774,Z2774⟩⟩,⟨⟨(R u14 Z476 14),Z3831,Z7312,(R u14 Z476 14)⟩,⟨(R u76 Z1455 76),Z4722,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 Z2247 44),(R (R Z5627 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2946,Z6184,Z2946,Z2946⟩⟩,⟨⟨Z830,(R (R Z4338 u39 39) u103 103),(R (R Z7545 u64 64) u128 128),Z830⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5279,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),Z5711,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3052,Z6596,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z6913,(R u65 Z31 65)⟩,⟨(R u88 Z1136 88),Z4536,(R (R Z7839 u64 64) u128 128),(R u88 Z1136 88)⟩,⟨(R u109 Z1917 109),(R (R Z5483 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2653 u20 20),Z5799,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7120,(R u65 Z233 65)⟩,⟨Z1356,(R (R Z4639 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2133,Z5567,Z2133,Z2133⟩,⟨Z2802,Z5871,Z2802,Z2802⟩⟩,⟨⟨(R Z536 u12 12),Z3875,Z7343,(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),Z5219,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z5649,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2982,Z6262,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z920 84),Z4367,(R (R Z7596 u64 64) u128 128),(R u84 Z920 84)⟩,⟨Z1753,Z5298,Z1753,Z1753⟩,⟨(R u113 Z2507 113),(R (R Z5727 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6680,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,Z6998,(R u65 Z65 65)⟩,⟨(R u88 Z1180 88),Z4562,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1953,Z5505,Z1953,Z1953⟩,⟨(R u84 Z2674 84),Z5816,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3741,Z7148,(R (R Z299 u72 72) u78 78)⟩,⟨Z1394,Z4664,Z1394,Z1394⟩,⟨Z2182,Z5586,Z2182,Z2182⟩,⟨Z2840,Z6024,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4210,Z7367,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1507 29),Z5238,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5669,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,Z6414,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z968 84),Z4426,(R (R Z7631 u64 64) u128 128),(R u84 Z968 84)⟩,⟨Z1811,Z5422,Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z5743,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3182 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3538,Z7047,(R u1 Z102 1)⟩,⟨(R u88 Z1242 88),Z4597,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1973,Z5532,Z1973,Z1973⟩,⟨Z2745,(R (R Z5832 u39 39) u103 103),Z2745,Z2745⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3799,Z7219,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1420,Z4692,Z1420,Z1420⟩,⟨Z2229,(R (R Z5609 u39 39) u103 103),Z2229,Z2229⟩,⟨(R u88 Z2879 88),Z6092,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4246,(R (R Z7397 u64 64) u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z5689,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3033,Z6516,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1031 84),Z4463,Z7733,(R u84 Z1031 84)⟩,⟨Z1828,Z5440,Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z5759,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3259 u128 128),Z6843,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,Z6887,(R u65 Z19 65)⟩,⟨Z1114,Z4519,(R (R Z7793 u64 64) u128 128),Z1114⟩,⟨Z1863,Z5467,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z5786,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3619,Z7093,(R u84 Z177 84)⟩,⟨Z1327,(R (R Z4625 u39 39) u103 103),Z1327,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),Z5555,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2778,Z5855,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z489 76),Z3847,Z7318,(R u76 Z489 76)⟩,⟨(R u29 Z1469 29),Z4730,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2254 44),(R (R Z5631 u39 39) u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2959,Z6212,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4343,(R (R Z7565 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5286 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5715,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u44 Z3060 44),Z6608,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,Z6948,(R u1 Z36 1)⟩,⟨Z1148,Z4547,(R (R Z7848 u64 64) u128 128),Z1148⟩,⟨Z1934,(R (R Z5487 u39 39) u103 103),Z1934,Z1934⟩,⟨(R u84 Z2661 84),Z5803,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3672,Z7128,(R u14 (R u8 Z258 8) 14)⟩,⟨Z1360,(R (R Z4644 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u44 Z2147 44),Z5571,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2815,Z5960,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z543 76),Z3879,Z7351,(R u76 Z543 76)⟩,⟨(R u93 Z1495 93),Z5223,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z5653,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,Z6284,Z2986,Z2986⟩⟩,⟨⟨Z926,Z4374,Z7601,Z926⟩,⟨Z1759,Z5303,Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6696,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R (R Z7008 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1186,Z4568,Z1186,Z1186⟩,⟨Z1960,Z5511,Z1960,Z1960⟩,⟨(R u49 Z2687 49),(R (R Z5820 u39 39) u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3761,(R (R Z7166 u64 64) u128 128),(R u8 Z308 8)⟩,⟨Z1402,Z4670,Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R (R Z5590 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2852,Z6030,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4219,Z7372,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1527 93),Z5242,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z5673,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3011,Z6428,Z3011,Z3011⟩⟩,⟨⟨Z980,(R (R Z4438 u39 39) u103 103),Z7697,Z980⟩,⟨Z1815,Z5426,Z1815,Z1815⟩,⟨(R u49 Z2528 49),Z5747,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3206 u128 128),(R (R Z6778 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,Z7057,(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z4602,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z5536,Z2030,Z2030⟩,⟨Z2751,(R (R Z5836 u39 39) u103 103),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R (R Z7256 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R (R Z1439 u12 12) u20 20),Z4699,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2233,Z5613,Z2233,Z2233⟩,⟨Z2893,Z6104,Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4252,Z7495,(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨Z2382,Z5697,Z2382,Z2382⟩,⟨Z3038,(R (R Z6531 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1035 84),Z4474,Z7742,(R u84 Z1035 84)⟩,⟨(R u44 Z1832 44),(R (R Z5446 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2575,(R (R Z5763 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3317,Z6850,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,Z6895,(R u65 Z23 65)⟩,⟨(R Z1121 u24 24),(R (R Z4524 u39 39) u103 103),Z7803,(R Z1121 u24 24)⟩,⟨(R Z1868 u108 108),Z5475,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3637,Z7098,Z194⟩,⟨Z1342,(R (R Z4630 u39 39) u103 103),Z1342,Z1342⟩,⟨Z2083,(R (R Z5559 u39 39) u103 103),Z2083,Z2083⟩,⟨Z2783,Z5863,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z501 76),Z3855,Z7323,(R u76 Z501 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z5211,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5637,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2969,(R (R Z6231 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4352,Z7585,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,(R (R Z5290 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z5719,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3067,(R (R Z6628 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R (R Z6958 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4554,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1943,Z5494,Z1943,Z1943⟩,⟨Z2665,Z5808,Z2665,Z2665⟩⟩,⟨⟨(R u14 Z267 14),Z3718,(R (R Z7136 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1370,Z4650,Z1370,Z1370⟩,⟨Z2156,Z5575,Z2156,Z2156⟩,⟨Z2822,Z5988,Z2822,Z2822⟩⟩,⟨⟨(R u76 Z547 76),Z3885,Z7356,(R u76 Z547 76)⟩,⟨(R u93 Z1499 93),Z5228,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z5658,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,(R (R Z6292 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z953,(R (R Z4390 u39 39) u103 103),Z7607,Z953⟩,⟨Z1763,Z5307,Z1763,Z1763⟩,⟨(R u113 Z2515 113),Z5735,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6708 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R (R Z7030 u64 64) u128 128),Z88⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4584,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1964,Z5523,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3765,(R (R Z7172 u64 64) u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨Z1408,Z4678,Z1408,Z1408⟩,⟨(R u44 Z2192 44),(R (R Z5600 u39 39) u103 103),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6052,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4224 u39 39) u103 103),(R (R Z7376 u64 64) u128 128),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1535 93),Z5246,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),(R (R Z5680 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3020,Z6444,Z3020,Z3020⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4446,Z7706,(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u44 Z1820 44),Z5430,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2532 49),Z5751,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3211,Z6813,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3581,Z7062,(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z4606,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2045 8),Z5541,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2762,Z5843,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R (R Z7271 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1443,Z4703,Z1443,Z1443⟩,⟨(R Z2237 u108 108),(R (R Z5617 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2916,Z6136,Z2916,Z2916⟩⟩,⟨⟨(R u80 Z758 80),Z4318,Z7522,(R u80 Z758 80)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5270,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u45 Z2394 45),Z5701,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3044,Z6552,Z3044,Z3044⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4483 u39 39) u103 103),(R (R Z7762 u64 64) u128 128),(R u29 Z1056 29)⟩,⟨(R u44 Z1836 44),Z5452,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2579 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3321,Z6858,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,Z6907,(R u65 Z27 65)⟩,⟨(R u88 Z1132 88),Z4531,(R (R Z7816 u64 64) u128 128),(R u88 Z1132 88)⟩,⟨(R u45 Z1879 45),Z5479,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2649,(R (R Z5794 u39 39) u103 103),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z207 1),Z3644,Z7103,(R u1 Z207 1)⟩,⟨Z1352,(R (R Z4635 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u109 Z2115 109),(R (R Z5563 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,Z5867,Z2787,Z2787⟩⟩,⟨⟨Z530,Z3866,Z7328,Z530⟩,⟨(R u93 Z1487 93),Z5215,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z5645,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2975,Z6244,Z2975,Z2975⟩⟩,⟨⟨(R Z904 u20 20),Z4362,Z7591,(R Z904 u20 20)⟩,⟨Z1749,Z5294,Z1749,Z1749⟩,⟨(R u49 Z2497 49),Z5723,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3080,Z6668,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R (R Z6991 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u88 Z1175 88),(R (R Z4558 u39 39) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1948,Z5501,Z1948,Z1948⟩,⟨(R u84 Z2670 84),Z5812,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3732,Z7141,(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1382 u31 31),Z4656,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2172,Z5579,Z2172,Z2172⟩,⟨(R Z2836 u103 103),Z6008,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z555,Z4194,Z7362,Z555⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5233,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2322 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,(R (R Z6400 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R Z958 u20 20),Z4414,(R (R Z7611 u64 64) u128 128),(R Z958 u20 20)⟩,⟨(R Z1788 u39 39),Z5311,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2519 113),Z5739,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z7040,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z4591 u39 39) u103 103),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1968,Z5527,Z1968,Z1968⟩,⟨Z2734,(R (R Z5828 u39 39) u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z354 8),Z3774,Z7182,(R u8 Z354 8)⟩,⟨Z1412,Z4683,Z1412,Z1412⟩,⟨(R u44 Z2199 44),Z5605,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2872,Z6070,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4231,(R (R Z7391 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),Z5253,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5684 u39 39) u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3029,Z6496,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1025 84),Z4451,(R (R Z7722 u64 64) u128 128),(R u84 Z1025 84)⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u113 Z2552 113),Z5755,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R (R Z7067 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),Z4615,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2049 8),Z5545,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2770,Z5847,Z2770,Z2770⟩⟩,⟨⟨Z455,Z3826,Z7307,Z455⟩,⟨(R u76 Z1449 76),Z4715,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2241,Z5622,Z2241,Z2241⟩,⟨(R u113 Z2933 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4331,Z7533,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5275,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2411 109),Z5707,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3048,(R (R Z6568 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u93 Z1076 93),Z4491,Z7770,(R u93 Z1076 93)⟩,⟨Z1847,Z5457,Z1847,Z1847⟩,⟨(R u49 Z2589 49),Z5772,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3326,(R (R Z6873 u64 64) u128 128),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3335,(R (R Z6883 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z1091,Z4507,Z7785,Z1091⟩,⟨Z1856,Z5464,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z5783,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3616,Z7087,(R (R Z165 u12 12) u20 20)⟩,⟨Z1321,(R (R Z4622 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2070,Z5552,Z2070,Z2070⟩,⟨Z2775,Z5852,Z2775,Z2775⟩⟩,⟨⟨(R u14 Z478 14),Z3835,Z7314,(R u14 Z478 14)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z4724,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u44 Z2248 44),(R (R Z5628 u39 39) u103 103),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2952,Z6190,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4339 u39 39) u103 103),Z7555,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5282,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z5712,Z2435,Z2435⟩,⟨Z3054,(R (R Z6598 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z6918,(R u65 Z32 65)⟩,⟨(R u88 Z1137 88),Z4538,Z7840,(R u88 Z1137 88)⟩,⟨(R Z1920 u103 103),(R (R Z5484 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2654 u20 20),Z5800,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z244,Z3665,Z7122,Z244⟩,⟨Z1357,(R (R Z4640 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2136,Z5568,Z2136,Z2136⟩,⟨Z2805,Z5872,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z539 76),Z3876,Z7344,(R u76 Z539 76)⟩,⟨(R u93 Z1492 93),Z5220,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z5650,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,Z6264,Z2983,Z2983⟩⟩,⟨⟨(R u84 Z922 84),Z4368,Z7597,(R u84 Z922 84)⟩,⟨Z1755,Z5299,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R Z5728 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3100 u128 128),(R (R Z6686 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R (R Z7000 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u88 Z1181 88),Z4563,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1954,Z5507,Z1954,Z1954⟩,⟨Z2675,(R (R Z5817 u39 39) u103 103),Z2675,Z2675⟩⟩,⟨⟨Z300,Z3756,Z7150,Z300⟩,⟨Z1395,Z4666,Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z5587,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2841,(R (R Z6026 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z593 76),Z4214,Z7368,(R u76 Z593 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5239 u39 39) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2328 109),Z5670,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3000,Z6416,Z3000,Z3000⟩⟩,⟨⟨(R u84 Z969 84),Z4430,Z7689,(R u84 Z969 84)⟩,⟨(R Z1812 u103 103),(R (R Z5423 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),Z5744,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3183,Z6766,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R (R Z7052 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4599,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1974,Z5533,Z1974,Z1974⟩,⟨Z2748,(R (R Z5833 u39 39) u103 103),Z2748,Z2748⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3800,(R (R Z7247 u64 64) u128 128),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1426,Z4694,Z1426,Z1426⟩,⟨Z2230,Z5610,Z2230,Z2230⟩,⟨(R u88 Z2882 88),Z6096,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4247,Z7490,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1594 93),Z5261,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),Z5691,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3034,Z6520,Z3034,Z3034⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4466,Z7735,(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u44 Z1829 44),Z5441,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2557 113),Z5760,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3260 u128 128),Z6845,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3347,Z6891,(R u65 Z20 65)⟩,⟨(R Z1116 u24 24),(R (R Z4521 u39 39) u103 103),Z7794,(R Z1116 u24 24)⟩,⟨(R Z1865 u108 108),Z5470,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2614 113),Z5787,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3620,(R (R Z7094 u64 64) u128 128),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1329,(R (R Z4626 u39 39) u103 103),Z1329,Z1329⟩,⟨(R (R Z2080 u72 72) u103 103),Z5556,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2779,Z5856,Z2779,Z2779⟩⟩,⟨⟨Z495,Z3849,(R (R Z7319 u64 64) u128 128),Z495⟩,⟨(R u29 Z1470 29),Z4731,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2256 44),Z5633,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2962,Z6216,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4344,Z7578,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R (R Z5287 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u80 Z2470 80),Z5716,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3061,Z6612,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z6949,(R u1 Z37 1)⟩,⟨Z1160,Z4550,(R (R Z7850 u64 64) u128 128),Z1160⟩,⟨Z1936,Z5489,Z1936,Z1936⟩,⟨Z2662,Z5805,Z2662,Z2662⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3675,Z7131,(R u14 (R u8 Z261 8) 14)⟩,⟨Z1362,(R (R Z4646 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u44 Z2150 44),Z5572,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2817,Z5964,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z544 76),Z3880,(R (R Z7352 u64 64) u128 128),(R u76 Z544 76)⟩,⟨(R u93 Z1496 93),Z5225,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z5654,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,Z6288,Z2987,Z2987⟩⟩,⟨⟨Z927,Z4378,Z7603,Z927⟩,⟨Z1760,Z5304,Z1760,Z1760⟩,⟨(R u113 Z2512 113),Z5732,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6700 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z7010,(R u65 Z70 65)⟩,⟨Z1190,Z4570,Z1190,Z1190⟩,⟨Z1961,(R (R Z5513 u39 39) u103 103),Z1961,Z1961⟩,⟨(R u49 Z2688 49),(R (R Z5821 u39 39) u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z340,Z3762,Z7168,Z340⟩,⟨Z1404,Z4671,Z1404,Z1404⟩,⟨Z2187,Z5593,Z2187,Z2187⟩,⟨(R Z2863 u24 24),Z6034,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u76 Z599 76),Z4220,Z7373,(R u76 Z599 76)⟩,⟨(R u93 Z1530 93),Z5243,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z5675,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3012,Z6432,Z3012,Z3012⟩⟩,⟨⟨Z988,(R (R Z4439 u39 39) u103 103),Z7699,Z988⟩,⟨(R Z1817 u103 103),Z5427,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),Z5748,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3207 u128 128),Z6801,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7058,(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),Z4603,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2041,Z5537,Z2041,Z2041⟩,⟨Z2754,(R (R Z5837 u39 39) u103 103),Z2754,Z2754⟩⟩,⟨⟨(R Z429 u13 13),Z3814,Z7257,(R Z429 u13 13)⟩,⟨Z1440,Z4700,Z1440,Z1440⟩,⟨Z2234,Z5614,Z2234,Z2234⟩,⟨(R u49 Z2895 49),Z6115,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4313,(R (R Z7500 u64 64) u128 128),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5267,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u45 Z2383 45),Z5698,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3041,(R (R Z6532 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1039 84),Z4478,Z7745,(R u84 Z1039 84)⟩,⟨(R u44 Z1833 44),Z5447,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2576 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,Z6853,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R (R Z6900 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u88 Z1122 88),Z4526,(R (R Z7807 u64 64) u128 128),(R u88 Z1122 88)⟩,⟨(R Z1869 u108 108),Z5476,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2626,(R (R Z5791 u39 39) u103 103),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3639,Z7099,(R u1 Z195 1)⟩,⟨Z1343,(R (R Z4631 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R (R Z5560 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z5864,Z2784,Z2784⟩⟩,⟨⟨(R Z510 u78 78),Z3857,Z7324,(R Z510 u78 78)⟩,⟨(R u93 Z1484 93),Z5212,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5638,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2970,(R (R Z6232 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z883,Z4354,(R (R Z7587 u64 64) u128 128),Z883⟩,⟨Z1735,(R (R Z5291 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2492 49),Z5720,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u44 Z3068 44),Z6656,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z6963,(R u1 Z41 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4555,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1945,Z5495,Z1945,Z1945⟩,⟨(R u84 Z2667 84),Z5809,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z283,Z3725,Z7137,Z283⟩,⟨Z1374,Z4651,Z1374,Z1374⟩,⟨Z2161,Z5576,Z2161,Z2161⟩,⟨Z2828,Z5992,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z548 76),Z3886,Z7358,(R u76 Z548 76)⟩,⟨Z1500,Z5229,Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z5660,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,Z6350,Z2991,Z2991⟩⟩,⟨⟨Z954,(R (R Z4391 u39 39) u103 103),Z7608,Z954⟩,⟨Z1765,Z5308,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z5736,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6712 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R (R Z7033 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u88 Z1229 88),Z4587,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1965,(R (R Z5524 u39 39) u103 103),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R (R Z5825 u39 39) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3767,Z7174,(R (R Z349 u72 72) u103 103)⟩,⟨Z1409,Z4679,Z1409,Z1409⟩,⟨(R u44 Z2193 44),Z5601,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2867,Z6058,Z2867,Z2867⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4226,Z7383,(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1552 u78 78),Z5247,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5681 u39 39) u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3023,(R (R Z6446 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4447,(R (R Z7711 u64 64) u128 128),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z5752,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3232 u64 64),(R (R Z6817 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3582,Z7063,(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z4607,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2046 8),Z5542,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2763,Z5844,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z3821,Z7278,(R u65 Z446 65)⟩,⟨Z1446,Z4704,Z1446,Z1446⟩,⟨(R Z2238 u108 108),Z5618,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2921 113),Z6138,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z759 80),Z4319,Z7525,(R u80 Z759 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5271,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u45 Z2395 45),Z5702,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3045,Z6564,Z3045,Z3045⟩⟩,⟨⟨(R u29 Z1057 29),Z4486,(R (R Z7765 u64 64) u128 128),(R u29 Z1057 29)⟩,⟨Z1837,Z5454,Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z5768,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3323,Z6860,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,Z6909,(R u65 Z28 65)⟩,⟨(R u88 Z1133 88),Z4533,(R (R Z7817 u64 64) u128 128),(R u88 Z1133 88)⟩,⟨(R Z1894 u39 39),Z5480,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2650 u20 20),(R (R Z5795 u39 39) u103 103),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z7105,(R u65 Z221 65)⟩,⟨Z1353,(R (R Z4636 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R (R Z5564 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2789,Z5868,Z2789,Z2789⟩⟩,⟨⟨Z531,Z3868,Z7329,Z531⟩,⟨(R u93 Z1488 93),Z5216,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z5646,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,Z6252,Z2976,Z2976⟩⟩,⟨⟨(R Z906 u20 20),Z4363,Z7592,(R Z906 u20 20)⟩,⟨Z1750,Z5295,Z1750,Z1750⟩,⟨(R u49 Z2502 49),Z5724,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3082,(R (R Z6670 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,Z6992,(R u1 Z45 1)⟩,⟨(R u88 Z1177 88),(R (R Z4559 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1949,Z5502,Z1949,Z1949⟩,⟨Z2671,Z5813,Z2671,Z2671⟩⟩,⟨⟨(R Z296 u72 72),Z3733,Z7143,(R Z296 u72 72)⟩,⟨(R Z1383 u31 31),Z4659,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2179,Z5580,Z2179,Z2179⟩,⟨(R Z2837 u103 103),Z6012,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z556,Z4202,Z7364,Z556⟩,⟨(R u29 Z1504 29),Z5234,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z5666,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2996,Z6406,Z2996,Z2996⟩⟩,⟨⟨(R Z959 u20 20),Z4418,Z7618,(R Z959 u20 20)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z5740,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3158,Z6735,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,Z7043,(R u1 Z99 1)⟩,⟨(R u88 Z1236 88),(R (R Z4592 u39 39) u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1969,Z5528,Z1969,Z1969⟩,⟨Z2736,(R (R Z5829 u39 39) u103 103),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z357 8),Z3793,(R (R Z7187 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1413,Z4684,Z1413,Z1413⟩,⟨Z2205,Z5606,Z2205,Z2205⟩,⟨(R u88 Z2873 88),Z6078,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4238,(R (R Z7394 u64 64) u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5256,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3030,Z6500,Z3030,Z3030⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4452,(R (R Z7729 u64 64) u128 128),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1825,(R (R Z5435 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2553 113),Z5756,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3254,Z6839,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z7082,Z139⟩,⟨Z1304,Z4616,Z1304,Z1304⟩,⟨(R u8 Z2050 8),Z5547,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2771,Z5848,Z2771,Z2771⟩⟩,⟨⟨Z459,Z3827,Z7309,Z459⟩,⟨(R u76 Z1451 76),Z4716,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2243 44),Z5624,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u113 Z2934 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4332,Z7534,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5276,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z5708,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3049,Z6580,Z3049,Z3049⟩⟩,⟨⟨(R u93 Z1077 93),Z4494,Z7772,(R u93 Z1077 93)⟩,⟨Z1848,Z5459,Z1848,Z1848⟩,⟨(R u49 Z2590 49),Z5773,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3327,Z6875,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36349 ok36349)
