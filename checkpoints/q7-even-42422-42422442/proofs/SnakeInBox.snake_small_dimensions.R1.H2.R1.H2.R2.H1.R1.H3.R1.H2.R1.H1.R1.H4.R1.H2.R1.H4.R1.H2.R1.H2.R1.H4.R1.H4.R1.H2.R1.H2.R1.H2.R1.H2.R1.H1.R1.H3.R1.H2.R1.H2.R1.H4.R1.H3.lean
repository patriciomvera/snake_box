import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s20059 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83569326850072) (lf 90117) (lf 90117)) (node (lf 90671650296583557193433100) (lf 1130531059349127182) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124504285601153036) (lf 7969876242132420296752) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 17249059008)) (node (node (lf 10268778629) (lf 1144000075715477532) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 1130531061630828592) (lf 1482805) (lf 1482805)) (lf 2056413) (lf 3547567)) (node (node (lf 810733704834072708) (lf 819754094670823476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543129) (lf 9002758780282980319240) (lf 4362543129) (lf 4362543129)) (lf 7449944167) (lf 878307490654584856)) (node (node (lf 6510092313) (lf 7516979276) (lf 6510092313) (lf 6510092313)) (node (lf 17114341567) (lf 1153055655092715542) (lf 17114341567) (lf 17114341567)) (lf 16577896691) (lf 13087146060))) (node (node (node (lf 1335443) (lf 7895981168451274506268) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 1107970730417373204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 1153052358302613552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178761)) (node (node (lf 10537246853) (lf 810742496564248620) (lf 10537246853) (lf 10537246853)) (node (lf 6936804533563976614036) (lf 972885282054144068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 761941) (lf 3490135)) (node (node (lf 963870386017198226) (lf 98962489638964) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 417835) (lf 8560181037701221892104) (lf 417835) (lf 417835)) (lf 1908841) (lf 878297596391964716)) (node (node (lf 810742502000967812) (lf 1130494775062216712) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151800) (lf 1153018272636338212) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8523800663) (lf 702645110390882328))) (node (node (node (lf 13221568645) (lf 810733699934355484) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 1130500274499485732) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 9003074065242245660740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490079)) (node (node (lf 1450127) (lf 963864884029259820) (lf 1450127) (lf 1450127)) (node (lf 93696104730989123407757334) (lf 1062958374113345606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 106994141370981130044981282) (lf 3375473)) (node (node (lf 48932092846089) (lf 963870382258569270) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056347) (lf 1153051256375050252) (lf 2056347) (lf 2056347)) (lf 7584194605) (lf 107214061338670)) (node (node (lf 2617548809) (lf 1098963530357309448) (lf 2617548809) (lf 2617548809)) (node (lf 46734412128261) (lf 1153055656032239652) (lf 46734412128261) (lf 46734412128261)) (lf 7986913385) (lf 783709903683698712))) (node (node (node (lf 4765048839) (lf 864776895999770652) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 1130512369261789222) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 1153056760107286632) (lf 5973385289) (lf 5973385289)) (lf 3506485)) (node (node (lf 46732801155093) (lf 819750796135940142) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 1108015261108060268) (lf 35737953558581) (lf 35737953558581)) (lf 7047258181) (lf 3441021)) (node (node (lf 1946329101) (lf 963875880890449984) (lf 1946329101) (lf 1946329101)) (node (lf 12685058221) (lf 6494001593950499291158) (lf 12685058221) (lf 12685058221)) (lf 16040943791) (lf 107215269232704)) (node (node (lf 7046832137) (lf 1062934733606715404) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964805) (lf 7969885243834116915238) (lf 48933166964805) (lf 48933166964805)) (lf 208914994659388) (lf 864774696439644184)))) (node (node (node (node (lf 1106053) (lf 963853890657894424) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 1130538755930636302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1958087) (lf 1153030368069730352) (lf 1958087) (lf 1958087)) (lf 3162371)) (node (node (lf 11476770955) (lf 85769423945756) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 140754334122032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1728715) (lf 3293509)) (node (node (lf 5838675991) (lf 864790090139303988) (lf 5838675991) (lf 5838675991)) (node (lf 106115288719513) (lf 7305703361494888349704) (lf 106115288719513) (lf 106115288719513)) (lf 7986798663) (lf 1144003925751349272)) (node (node (lf 352291) (lf 1144031961552781398) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 8560036937906308562980) (lf 1581121) (lf 1581121)) (lf 2007157) (lf 10939662420))) (node (node (node (lf 872488965) (lf 6641611578635998052380) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 828747553654112278) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 8707836081472738623544) (lf 65426915254343) (lf 65426915254343)) (lf 3195149)) (node (node (lf 774704907278172292) (lf 819749696624312364) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 1062957274601717828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810588) (lf 3375457)) (node (node (lf 1677910037) (lf 1144013269855240244) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 9003056017858387312648) (lf 1548459) (lf 1548459)) (lf 860233) (lf 864785697394393132)) (node (node (lf 8412526040113556504708) (lf 1130504670667014152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 1153022670682914852) (lf 1597507) (lf 1597507)) (lf 69826975260759) (lf 9371648634557661675544))) (node (node (node (lf 11074183301) (lf 810733702350274588) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651726) (lf 972867689868099620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798001593970114710) (lf 9003056051943247773766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943)) (node (node (lf 1450121) (lf 94565516869676) (lf 1450121) (lf 1450121)) (node (lf 105015777091735) (lf 1098997066737025112) (lf 105015777091735) (lf 105015777091735)) (lf 1876163) (lf 3252619)) (node (node (lf 119309428007063) (lf 105558754000960) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 9076861011850404134926) (lf 4362575917) (lf 4362575917)) (lf 130307833233580) (lf 878307492533633076)) (node (node (lf 7046832167) (lf 140747891343368) (lf 7046832167) (lf 7046832167)) (node (lf 15302435010) (lf 8707655927592038826022) (lf 15302435010) (lf 15302435010)) (lf 7852597337) (lf 810731500911099928))) (node (node (node (lf 13355786375) (lf 9371810766343270563868) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 1130531060959739942) (lf 12953460911) (lf 12953460911)) (node (lf 53332287234073) (lf 1153055660998295662) (lf 53332287234073) (lf 53332287234073)) (lf 3424567)) (node (node (lf 83418980840616371656237060) (lf 864786792409727022) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543159) (lf 6493992579054663139336) (lf 4362543159) (lf 4362543159)) (lf 107598678076773038304034852) (lf 3359103)) (node (node (lf 990895282651873428) (lf 5637767240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 6789194535126662774806) (lf 4362592311) (lf 4362592311)) (lf 17114718383) (lf 107215269396544)) (node (node (lf 3154485291) (lf 698139315632504846) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 8707908129171172032550) (lf 48933166964745) (lf 48933166964745)) (lf 1720444884563640382) (lf 864774698855563288)))) (node (node (node (node (lf 1597573) (lf 1143997876692451352) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 882790749048438804) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770662473870) (lf 1153040263674527792) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3293443)) (node (node (lf 9887652997285959254020) (lf 783720897994670124) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716973740181) (lf 1130512370469748792) (lf 101716973740181) (lf 101716973740181)) (lf 1663131) (lf 3227975)) (node (node (lf 100615582834835) (lf 98961684234292) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 8560117987306438590472) (lf 864792845495992472) (lf 864792845495992472)) (lf 15638257863) (lf 864780749122306076)) (node (node (lf 1400995) (lf 698136016694919176) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 1153012775078117412) (lf 141300197744825) (lf 141300197744825)) (lf 7852433461) (lf 13087146080))) (node (node (node (lf 1409392645) (lf 783712102170083356) (lf 1409392645) (lf 1409392645)) (node (lf 91276186993368266130636814) (lf 972862741730230294) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151126) (lf 1153051259327840312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 11745222791) (lf 864785692092792876) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 1130537660042870852) (lf 65424767508519) (lf 65424767508519)) (lf 8523604055) (lf 3490145)) (node (node (lf 5972893719) (lf 100060658991158) (lf 5972893719) (lf 5972893719)) (node (lf 1564843) (lf 9002749775282748817420) (lf 1564843) (lf 1564843)) (lf 15638249700) (lf 107213927055404)) (node (node (lf 100617059360903) (lf 972862740790706184) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 8707908128071660404772) (lf 680003) (lf 680003)) (lf 140204310323415) (lf 774702703892070424))) (node (node (node (lf 1105927) (lf 819740899189112860) (lf 1105927) (lf 1105927)) (node (lf 3288719405) (lf 1071946881670430756) (lf 3288719405) (lf 3288719405)) (node (lf 48934106603545) (lf 9003056061838852423768) (lf 48934106603545) (lf 48934106603545)) (lf 3375405)) (node (node (lf 10134659219) (lf 7084360467899201519662) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1130534363923857512) (lf 135801968320663) (lf 135801968320663)) (lf 1892547) (lf 3449251)) (node (node (lf 119309428007049) (lf 963875879145537600) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 1153022669609173012) (lf 4094074909) (lf 4094074909)) (lf 15906668716) (lf 98966986031156)) (node (node (lf 3825606693) (lf 747682759690207244) (lf 3825606693) (lf 3825606693)) (node (lf 125357547602052) (lf 7231952430489609371686) (lf 125357547602052) (lf 125357547602052)) (lf 1693418338862694456) (lf 9371756720948718764056))) (node (node (node (lf 11208417415) (lf 85769423749148) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 828759098861748272) (lf 3691421747) (lf 3691421747)) (lf 14564376728) (lf 3359035)) (node (node (lf 86321931657349) (lf 95665028399150) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655833) (lf 8707601867903835865096) (lf 3825655833) (lf 3825655833)) (lf 15638241445) (lf 3473791)) (node (node (lf 4228046863) (lf 7516880968) (lf 4228046863) (lf 4228046863)) (node (lf 4228309039) (lf 1153018271696814102) (lf 4228309039) (lf 4228309039)) (lf 62129856913457) (lf 10939531336)) (node (node (lf 11745452171) (lf 1130500273023090702) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9076861025044543668262) (lf 57729259970569) (lf 57729259970569)) (lf 141304358953151) (lf 83569326751768)))) (node (node (node (node (lf 1597575) (lf 7084324429206577840156) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 1044920335634071572) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 1153049059767681072) (lf 16309182611) (lf 16309182611)) (lf 3482023)) (node (node (lf 9887797121271134789636) (lf 783720900679024684) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101716973625493) (lf 1130531062167699512) (lf 101716973625493) (lf 101716973625493)) (lf 6510321741) (lf 3457357)) (node (node (lf 118209782161559) (lf 98961684267060) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 7969876220142187741192) (lf 516157) (lf 516157)) (lf 16040911015) (lf 107212853477404)) (node (node (lf 88255274414894044026257412) (lf 698140414741495816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 7969786163542802956324) (lf 141300197728433) (lf 141300197728433)) (lf 134706416615604) (lf 6715317487938654404632))) (node (node (node (lf 4630814725) (lf 9371729701549977747484) (lf 4630814725) (lf 4630814725)) (node (lf 97318524477583) (lf 1107970730551590934) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 1153030369411907652) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 9597722761) (lf 94563637723180) (lf 9597722761) (lf 9597722761)) (node (lf 93694038668630720082395158) (lf 972886381565771846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 17114587351) (lf 3342691)) (node (node (lf 5972893717) (lf 100062001201206) (lf 5972893717) (lf 5972893717)) (node (lf 1466523) (lf 1153022669072302092) (lf 1466523) (lf 1466523)) (lf 16040960235) (lf 1144008874291871788)) (node (node (lf 1035927981061849222) (lf 1062934733338279944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728707) (lf 9003074047650059616292) (lf 1728707) (lf 1728707)) (lf 1144050111280234678) (lf 774702706307989528))) (node (node (node (lf 4764803079) (lf 819740901605031964) (lf 4764803079) (lf 4764803079)) (node (lf 7583703087) (lf 828753601303609382) (lf 7583703087) (lf 7583703087)) (node (lf 5973401625) (lf 1153055659521900632) (lf 5973401625) (lf 5973401625)) (lf 3457327)) (node (node (lf 29138736029715) (lf 810743596881182766) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076626847213796245654) (lf 1130538761970434152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1925283) (lf 3219847)) (node (node (lf 1286299) (lf 105559559405632) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 6125057705276382412822) (lf 499741) (lf 499741)) (lf 69826572574823) (lf 864791194952532022)) (node (node (lf 7046897701) (lf 1130512367516958732) (lf 7046897701) (lf 7046897701)) (node (lf 12027736550504384708614) (lf 9076626837863919976486) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2056435) (lf 819738701508034584))) (node (node (node (lf 1122313) (lf 85769423781916) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1130512369932877872) (lf 12282388627) (lf 12282388627)) (lf 1558297154291384394) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 963865984212058158) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 466997) (lf 6789149491433807593480) (lf 466997) (lf 466997)) (lf 16443547845) (lf 783715955561054232)) (node (node (lf 794653) (lf 6443139148) (lf 794653) (lf 794653)) (node (lf 8523341871) (lf 9076770944255903072278) (lf 8523341871) (lf 8523341871)) (lf 1657386792662171696) (lf 5637767203)) (node (node (lf 26941055082509) (lf 891797947900542990) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328511995280900106) (lf 8560118009296671146032) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 9445881521099733975230) (lf 83569326784536))))) (node (node (node (node (node (lf 90119) (lf 83570400591896) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651620) (lf 1062934733740933134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663175) (lf 8560172052492199690288) (lf 1663175) (lf 1663175)) (lf 17249059008)) (node (node (lf 83572078723204) (lf 963856088607408156) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339638579237) (lf 1062946279485440048) (lf 31339638579237) (lf 31339638579237)) (lf 1827027) (lf 3195205)) (node (node (lf 810733705035423876) (lf 819754095744565300) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 466969) (lf 1153012773199069192) (lf 466969) (lf 466969)) (lf 7047274567) (lf 107212584845336)) (node (node (lf 1297089473536032792) (lf 117654187327572) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12819292335) (lf 6494001601647080685604) (lf 12819292335) (lf 12819292335)) (lf 16577880275) (lf 117653516222499))) (node (node (node (lf 1597587) (lf 774704904257503260) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 738675561106538518) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 1153055656837546032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3211529)) (node (node (lf 11610988677) (lf 810742497369554988) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 1130522266879852612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6241820701) (lf 3359067)) (node (node (lf 963870386017198214) (lf 98963563380788) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414164371881738282) (lf 1153030365385375752) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7584161865) (lf 810742501865848876)) (node (node (lf 1026919682631049378) (lf 792718755695558664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151792) (lf 8560118002699601379364) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 8523800631) (lf 7895909108658213191704))) (node (node (node (lf 10000375941) (lf 810733700471226396) (lf 10000375941) (lf 10000375941)) (node (lf 7010555477762724118670) (lf 828752501791981604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571222) (lf 9076861041537218084932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293473)) (node (node (lf 11879424137) (lf 94564443062316) (lf 11879424137) (lf 11879424137)) (node (lf 101717107957927) (lf 140754334302278) (lf 101717107957927) (lf 101717107957927)) (lf 1892581) (lf 3408241)) (node (node (lf 101715094462613) (lf 100063075106870) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 8560262105793049591822) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 62129722466349) (lf 1144009973803499566)) (node (node (lf 7046750245) (lf 1130537656016338952) (lf 7046750245) (lf 7046750245)) (node (lf 97926681079912863791333380) (lf 6789194543922755797030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986913337) (lf 783709904489005080))) (node (node (node (lf 9597689991) (lf 7896071240443822080028) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 972868789379727398) (lf 7583834161) (lf 7583834161)) (node (lf 48933972287513) (lf 9076870070726705397868) (lf 48933972287513) (lf 48933972287513)) (lf 3522869)) (node (node (lf 29139004465157) (lf 819750797209681966) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825655861) (lf 1130538762238869612) (lf 3825655861) (lf 3825655861)) (lf 7315693637) (lf 3473789)) (node (node (lf 10478164998020038557708) (lf 9371909865326282195008) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685058205) (lf 7969741119849947774998) (lf 12685058205) (lf 12685058205)) (lf 17114718439) (lf 107215269298240)) (node (node (lf 7046897673) (lf 1071941932861472780) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 8560181054193896308774) (lf 57729259987013) (lf 57729259987013)) (lf 208914457788476) (lf 864774696976515096)))) (node (node (node (node (lf 1138821) (lf 9371909843336049639448) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 747682760227078164) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630351) (lf 8560262124484747264048) (lf 1630351) (lf 1630351)) (lf 3195139)) (node (node (lf 7453250302387237781643) (lf 1144000075715575836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 882806692436803640) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 2056403) (lf 3342661)) (node (node (lf 5838659591) (lf 864790090944610356) (lf 5838659591) (lf 5838659591)) (node (lf 106115288703129) (lf 8560081958509419560968) (lf 106115288703129) (lf 106115288703129)) (lf 6912794663) (lf 774708756574732316)) (node (node (lf 417827) (lf 139646433362016) (lf 417827) (lf 417827)) (node (lf 4362543153) (lf 8707610890496253411364) (lf 4362543153) (lf 4362543153)) (lf 958549) (lf 7516979235))) (node (node (node (lf 1409359877) (lf 6715398554930970476572) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 882790749182656534) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106488855) (lf 8707908139066776682552) (lf 48934106488855) (lf 48934106488855)) (lf 3244301)) (node (node (lf 1171471) (lf 819749697698054188) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 1071964473856475204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338135) (lf 3408225)) (node (node (lf 13745439023113) (lf 864791189114060854) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 1153049057083326472) (lf 1548443) (lf 1548443)) (lf 15638249700) (lf 878307491996762156)) (node (node (lf 1368103) (lf 882790748243132424) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 7969876235535350530084) (lf 565315) (lf 565315)) (lf 69826975031351) (lf 6715389545532692463640))) (node (node (node (lf 13221666949) (lf 9371756723147742019612) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 1044925283906158628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777753) (lf 1153049061244076102) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 96766553849992) (lf 963864885774172204) (lf 96766553849992) (lf 96766553849992)) (node (lf 101717107859607) (lf 1062977065811017832) (lf 101717107859607) (lf 101717107859607)) (lf 1876131) (lf 3375481)) (node (node (lf 101715094446217) (lf 105559559307328) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575901) (lf 1153051256509267982) (lf 4362575901) (lf 4362575901)) (lf 130307833233580) (lf 98966985834548)) (node (node (lf 3825524745) (lf 140754333794312) (lf 3825524745) (lf 3825524745)) (node (lf 13222035588) (lf 9002803832771928522790) (lf 13222035588) (lf 13222035588)) (lf 7852597305) (lf 810731501447970840))) (node (node (node (lf 10134610055) (lf 85767544700956) (lf 10134610055) (lf 10134610055)) (node (lf 12953460909) (lf 1062940781927301158) (lf 12953460909) (lf 12953460909)) (node (lf 6510288921) (lf 1153056760912593012) (lf 6510288921) (lf 6510288921)) (lf 3473719)) (node (node (lf 86321931657363) (lf 95662612480046) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543159) (lf 6789140484234552836104) (lf 4362543159) (lf 4362543159)) (lf 15906709733) (lf 3383707)) (node (node (lf 990895282651873420) (lf 6443073608) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 8560081966206000955414) (lf 4362592303) (lf 4362592303)) (lf 1144045712696983726) (lf 105564055928896)) (node (node (lf 11745468587) (lf 738675560569667598) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 9003056034351061729318) (lf 57729259986953) (lf 57729259986953)) (lf 1720444884563509310) (lf 9371810764144247308312)))) (node (node (node (node (lf 1138823) (lf 6420241642551826022428) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 891797948303196180) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 8707908134668730171440) (lf 5839167571) (lf 5839167571)) (lf 3326211)) (node (node (lf 9887797112474035109892) (lf 783720898263105580) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 99517816152213) (lf 972878684984377400) (lf 99517816152213) (lf 99517816152213)) (lf 9224371956932425629850) (lf 3342663)) (node (node (lf 118207768879251) (lf 98962489540660) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717040857240) (lf 8707691939896383438856) (lf 101717040857240) (lf 101717040857240)) (lf 15638257831) (lf 878307490923020316)) (node (node (lf 1466531) (lf 1130481580922486792) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 6789194542823244169252) (lf 141300197744817) (lf 141300197744817)) (lf 16443654372) (lf 6346382606463792283672))) (node (node (node (lf 2483134469) (lf 783712102706954268) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 1044920335768289302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748167) (lf 1153055657374416952) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 1171591) (lf 864785692898099244) (lf 1171591) (lf 1171591)) (node (lf 65424767508503) (lf 1107993270875504708) (lf 65424767508503) (lf 65424767508503)) (lf 778327) (lf 3514795)) (node (node (lf 31337759301641) (lf 100062001168438) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 8560081960708442816524) (lf 1564827) (lf 1564827)) (lf 1908966) (lf 963864884028997667)) (node (node (lf 819750800901554310) (lf 1130522262853320712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1614019) (lf 9003056033251550101540) (lf 1614019) (lf 1614019)) (lf 140204310192311) (lf 774702704428941336))) (node (node (node (lf 1006706695) (lf 819740899725983772) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622125) (lf 140754334023716) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288983) (lf 1153049062452035672) (lf 6510288983) (lf 6510288983)) (lf 3457325)) (node (node (lf 12013707411) (lf 810743595270570030) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1099005862830047336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892515) (lf 3506553)) (node (node (lf 828746454143238280) (lf 105559559340096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499765) (lf 8560262109091584475156) (lf 499765) (lf 499765)) (lf 1957999) (lf 98966986162228)) (node (node (lf 3288637449) (lf 792718755963994124) (lf 3288637449) (lf 3288637449)) (node (lf 12027664485213765386246) (lf 8560118003799113007142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1693418338057388088) (lf 819738700165857304))) (node (node (node (lf 13355901063) (lf 1144000075715379228) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 882802294390292528) (lf 12282405043) (lf 12282405043)) (lf 1777816) (lf 3391803)) (node (node (lf 99516339658901) (lf 1144009971320029230) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 9002749773083725561864) (lf 4362543157) (lf 4362543157)) (lf 16443613413) (lf 3506559)) (node (node (lf 1288081174635397134) (lf 139646433132616) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 516151) (lf 8707691947592964833302) (lf 516151) (lf 516151)) (lf 62129722695729) (lf 6443040835)) (node (node (lf 8633859947400709554314) (lf 828747553117241358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 1153051258119880742) (lf 57730333745161) (lf 57730333745161)) (lf 141304358887647) (lf 83570400493592)))) (node (node (node (node (lf 1204363) (lf 774704902646890524) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 1130531059751780372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327403610181) (lf 9003074054247129382960) (lf 64327403610181) (lf 64327403610181)) (lf 3514795)) (node (node (lf 10537246859) (lf 7084360466799689891884) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025317) (lf 1071957876786708536) (lf 134702591025317) (lf 134702591025317)) (lf 794717) (lf 3391829)) (node (node (lf 118209782145171) (lf 963869282075770932) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 8560172030501967134728) (lf 499763) (lf 499763)) (lf 16577781959) (lf 107212853608476)) (node (node (lf 99517413499013) (lf 1130485978969063432) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197695665) (lf 8560081973902582349860) (lf 141300197695665) (lf 141300197695665)) (lf 16443539636) (lf 7084252369413516525592))) (node (node (node (lf 9463472261) (lf 6715425576528734748700) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 747687708499165220) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804250415255) (lf 8560262135479863541828) (lf 135804250415255) (lf 135804250415255)) (lf 3490077)) (node (node (lf 1171597) (lf 94564443029548) (lf 1171597) (lf 1171597)) (node (lf 93696104730989123407855654) (lf 1130522267014070342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2089183) (lf 3457381)) (node (node (lf 48929945329673) (lf 100063074943030) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056371) (lf 8560262104693537964044) (lf 2056371) (lf 2056371)) (lf 16040943787) (lf 810743601377476654)) (node (node (lf 8486322024707295297670) (lf 1130533257969762312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 9076861023945032040484) (lf 1613893) (lf 1613893)) (lf 1112522164304265398) (lf 6641611576436974796824))) (node (node (node (lf 1543626759) (lf 9371765730346996776988) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446959) (lf 882796796832153638) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 9003074085033454960744) (lf 53332287332425) (lf 53332287332425)) (lf 3375413)) (node (node (lf 29139004465171) (lf 810743597954924590) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 140753058881640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990851) (lf 3375485)) (node (node (lf 1269907) (lf 105560633147456) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 6493992586751244533782) (lf 12953559221) (lf 12953559221)) (lf 69826572574767) (lf 100066497462326)) (node (node (lf 7046733833) (lf 972862741059141644) (lf 7046733833) (lf 7046733833)) (node (lf 14430036103) (lf 1153022670817132582) (lf 14430036103) (lf 14430036103)) (lf 2056427) (lf 819738702581776408))) (node (node (node (lf 4899151881) (lf 1144000075715411996) (lf 4899151881) (lf 4899151881)) (node (lf 16308953267) (lf 972874286937866288) (lf 16308953267) (lf 16308953267)) (lf 1827037) (lf 3408193)) (node (node (lf 702645114753925252) (lf 95665028595758) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825639449) (lf 7969741112153366380552) (lf 3825639449) (lf 3825639449)) (lf 16443547813) (lf 878297595049787416)) (node (node (lf 532505) (lf 7516880972) (lf 532505) (lf 532505)) (node (lf 1040447) (lf 9003056025554968707094) (lf 1040447) (lf 1040447)) (lf 1657386792662138928) (lf 10939531340)) (node (node (lf 59926672416805) (lf 1130512367651176462) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663115) (lf 9076626843361478115376) (lf 1663115) (lf 1663115)) (lf 9445881521099197104318) (lf 83570400526360))))) (node (node (node (node (node (lf 155659) (lf 1143997876692221976) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 1130534357884059662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1958091) (lf 7969885249331675054128) (lf 1958091) (lf 1958091)) (lf 17249059008)) (node (node (lf 1006739467) (lf 963856089681149980) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 1098975076504469552) (lf 64324987297813) (lf 64324987297813)) (lf 2056415) (lf 3227973)) (node (node (lf 1237015) (lf 864790089333997620) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 6789194527430081380360) (lf 106115288719541) (lf 106115288719541)) (lf 7047274535) (lf 89620398997528)) (node (node (lf 303139) (lf 7516979284) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 6789149506826970382372) (lf 17114325175) (lf 17114325175)) (lf 16309182643) (lf 6443139139))) (node (node (node (lf 7158066364012550996100) (lf 774704905331245084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 747682760361295894) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632852) (lf 1153056756349190192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326217)) (node (node (lf 11611119757) (lf 810742498443296812) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424759956) (lf 1044942876092203076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761933) (lf 3391835)) (node (node (lf 963870385950048390) (lf 98963563479092) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 8560262102494514708488) (lf 1564861) (lf 1564861)) (lf 925801) (lf 878300894926897196)) (node (node (lf 1026915284114751620) (lf 1130500272620437512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231119024) (lf 8707691955289546227748) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7986798679) (lf 702645111196188696))) (node (node (node (lf 11074117765) (lf 7896017197248293535772) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 882795697320525860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 1153055658179723332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309861)) (node (node (lf 1155209) (lf 94565516804140) (lf 1155209) (lf 1155209)) (node (lf 135802102669491) (lf 1044953871208480856) (lf 135802102669491) (lf 135802102669491)) (lf 1925349) (lf 3457393)) (node (node (lf 101715094462601) (lf 1144014369366736950) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 9003056021156922195982) (lf 1548349) (lf 1548349)) (lf 7315497005) (lf 819754099167117364)) (node (node (lf 3825606695) (lf 1107970729612066824) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115941660810297348) (lf 7969786164642314584102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986815065) (lf 783709905562746904))) (node (node (node (lf 10134560903) (lf 864776896805077020) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 1130522264866586662) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973385241) (lf 9076897092324469669996) (lf 5973385241) (lf 5973385241)) (lf 3359031)) (node (node (lf 46732801187861) (lf 864786791067549742) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 140754334613612) (lf 31339772813337) (lf 31339772813337)) (lf 7852564549) (lf 3506557)) (node (node (lf 846763051944411276) (lf 105560633245760) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 9002758787979561713686) (lf 12684992669) (lf 12684992669)) (lf 140203773452463) (lf 105559559241763)) (node (node (lf 10920940896786848202760) (lf 1098963530625744908) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 40136939708425) (lf 8560262118987189125158) (lf 40136939708425) (lf 40136939708425)) (lf 1711431637323710524) (lf 7896071238244798824472)))) (node (node (node (node (lf 1204357) (lf 83570400690200) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 792718756500865044) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958111) (lf 8707836077074692112432) (lf 1958111) (lf 1958111)) (lf 3219847)) (node (node (lf 1155085) (lf 1144000075715706908) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 1130511270958104632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1728667) (lf 3162439)) (node (node (lf 5838921751) (lf 864790092018352180) (lf 5838921751) (lf 5838921751)) (node (lf 864792845495992472) (lf 9002803816279254106120) (lf 864792845495992472) (lf 864792845495992472)) (lf 16040927463) (lf 878297595318222876)) (node (node (lf 1351843) (lf 698134917183275016) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 9002758795676143108132) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 958517) (lf 10939662432))) (node (node (node (lf 2483101701) (lf 7084333436405832597532) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 1130511268676403222) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254295) (lf 1153049060304551992) (lf 65426915254295) (lf 65426915254295)) (lf 3293453)) (node (node (lf 1215997189164187654) (lf 864785691287486508) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1499191) (lf 1130534361507938372) (lf 1499191) (lf 1499191)) (lf 8523620447) (lf 3440993)) (node (node (lf 48929945346069) (lf 7896071254737473241142) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 9076861008551869251592) (lf 2056381) (lf 2056381)) (lf 15638249700) (lf 94568939323436)) (node (node (lf 3691372583) (lf 1130511267736879112) (lf 3691372583) (lf 3691372583)) (node (lf 581699) (lf 7969885242734605287460) (lf 581699) (lf 581699)) (lf 140204310421719) (lf 7084324427007554584600))) (node (node (node (lf 13221798021) (lf 7084369465202851627036) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 1130531060825522212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 9076861042636729712710) (lf 53332287348821) (lf 53332287348821)) (lf 3375401)) (node (node (lf 1204243) (lf 94565516967980) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1130533264412213352) (lf 135802102669479) (lf 135802102669479)) (lf 1925351) (lf 3408249)) (node (node (lf 119307280490633) (lf 105560633049152) (lf 119307280490633) (lf 119307280490633)) (node (lf 532541) (lf 6494001592850987663380) (lf 532541) (lf 532541)) (lf 15906717868) (lf 98966985932852)) (node (node (lf 7046897703) (lf 698139315498287116) (lf 7046897703) (lf 7046897703)) (node (lf 125357547602052) (lf 9076590809066900946982) (lf 125357547602052) (lf 125357547602052)) (lf 1693418338862825560) (lf 810731502253277208))) (node (node (node (lf 11208351879) (lf 963856087936204828) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961004) (lf 1071947981182058534) (lf 105564995961004) (lf 105564995961004)) (lf 5973286937) (lf 3506487)) (node (node (lf 99516071190675) (lf 95663149350958) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 7969732104954111623176) (lf 3825655833) (lf 3825655833)) (lf 16443580645) (lf 3408255)) (node (node (lf 8117414155484147122316) (lf 7516815432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532543) (lf 9002803823975835500566) (lf 532543) (lf 532543)) (lf 62129856946281) (lf 1144019869408149568)) (node (node (lf 11611234443) (lf 747682759824424974) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 9076843010646034153510) (lf 57730333745221) (lf 57730333745221)) (lf 1720444884026638398) (lf 83567984574488)))) (node (node (node (node (lf 1204359) (lf 6641602571436743295004) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1130512368053829652) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309215443) (lf 9003056039848619868208) (lf 16309215443) (lf 16309215443)) (lf 3416479)) (node (node (lf 9887797121270128132100) (lf 783720898799976492) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 1130522266074546232) (lf 103916265447589) (lf 103916265447589)) (lf 1810525) (lf 3162443)) (node (node (lf 100615582834823) (lf 98963563282484) (lf 100615582834823) (lf 100615582834823)) (node (lf 105565532897432) (lf 1153022668803866632) (lf 105565532897432) (lf 105565532897432)) (lf 16577847527) (lf 963856087935901724)) (node (node (lf 1351717) (lf 698139315229851656) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 7231916400593078714404) (lf 106115557171377) (lf 106115557171377)) (lf 134706416615604) (lf 6420169582758764707864))) (node (node (node (lf 4630618117) (lf 7895990175650529263644) (lf 4630618117) (lf 4630618117)) (node (lf 97318524510375) (lf 1130531059885998102) (lf 97318524510375) (lf 97318524510375)) (node (lf 122610110881991) (lf 7969885260326791331908) (lf 122610110881991) (lf 122610110881991)) (lf 3178773)) (node (node (lf 1433743) (lf 9371810775139363586092) (lf 1433743) (lf 1433743)) (node (lf 65424633258007) (lf 1130538759554515012) (lf 65424633258007) (lf 65424633258007)) (lf 1040479) (lf 3195235)) (node (node (lf 48929945346057) (lf 100063074910262) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056383) (lf 9002803818478277361676) (lf 2056383) (lf 2056383)) (lf 1908964) (lf 94568939651116)) (node (node (lf 1035927981531652258) (lf 1044920334828765192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 9076843009546522525732) (lf 1630403) (lf 1630403)) (lf 1144050111280365782) (lf 7895981166252251250712))) (node (node (node (lf 1543577607) (lf 7896026204447548293148) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688749) (lf 792724804284579878) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348761) (lf 9003074076237361938520) (lf 53332287348761) (lf 53332287348761)) (lf 3359023)) (node (node (lf 7748434236364146507923) (lf 810743595539005486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1130537662458789992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990891) (lf 3539321)) (node (node (lf 972861642219094152) (lf 1144019866924712000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 1153049057888632852) (lf 4094009373) (lf 4094009373)) (lf 69826572574827) (lf 107214464221236)) (node (node (lf 7046832165) (lf 882790748511567884) (lf 7046832165) (lf 7046832165)) (node (lf 12027736542807803314182) (lf 8707691956389057855526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1693417238545760312) (lf 819738700702728216))) (node (node (node (lf 13356032135) (lf 85767544733724) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 1130511270421233712) (lf 12148170899) (lf 12148170899)) (lf 778323) (lf 3440955)) (node (node (lf 99516071190661) (lf 95663954690094) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 1153011673687425032) (lf 4362543157) (lf 4362543157)) (lf 15906676933) (lf 878287699444989976)) (node (node (lf 237593) (lf 7516979272) (lf 237593) (lf 237593)) (node (lf 8523341879) (lf 8560262110191096102934) (lf 8523341879) (lf 8523341879)) (lf 1657386792662171752) (lf 13087014984)) (node (node (lf 1417261) (lf 882790748645785614) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 9076897053841562697766) (lf 7181279307) (lf 7181279307)) (lf 9445881521099734106334) (lf 83568521478168)))) (node (node (node (node (lf 1335435) (lf 774704902915325980) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 1062934734143586324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 9076861030542101807152) (lf 48933972254741) (lf 48933972254741)) (lf 3547567)) (node (node (lf 11610988683) (lf 810742495758942252) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025301) (lf 891820488761327684) (lf 134702591025301) (lf 134702591025301)) (lf 6510321693) (lf 3424597)) (node (node (lf 118209782145159) (lf 98962489573428) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 1153029265873731592) (lf 516147) (lf 516147)) (lf 16577781927) (lf 1144021518205829148)) (node (node (lf 125906229502117) (lf 738675560167014408) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 9002803831672416895012) (lf 869299194305118384) (lf 869299194305118384)) (lf 2023543) (lf 702645109585575960))) (node (node (node (lf 10000343173) (lf 7084360458003596869660) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 1130494776941264932) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 9003056050843736145988) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 11879440521) (lf 94565516771372) (lf 11879440521) (lf 11879440521)) (node (lf 93696104730989123407855638) (lf 1044943975603830854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1585320401457348696) (lf 3211631)) (node (node (lf 48932092846101) (lf 100062001266742) (lf 48932092846101) (lf 48932092846101)) (node (lf 1400987) (lf 1153049057351761932) (lf 1400987) (lf 1400987)) (lf 1941613) (lf 819750800632234030)) (node (node (lf 3288653861) (lf 1071941932593037320) (lf 3288653861) (lf 3288653861)) (node (lf 46734412161093) (lf 1153051257985663012) (lf 46734412161093) (lf 46734412161093)) (lf 1144050110474928310) (lf 7084333434206809341976))) (node (node (node (lf 2617368583) (lf 864776895194464284) (lf 2617368583) (lf 2617368583)) (node (lf 4362477613) (lf 1130511269750145062) (lf 4362477613) (lf 4362477613)) (node (lf 6510288981) (lf 9076861061328427384936) (lf 6510288981) (lf 6510288981)) (lf 3391797)) (node (node (lf 46732801122323) (lf 819750794525327406) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 140754334580840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990819) (lf 3391869)) (node (node (lf 1269899) (lf 1144019866924777536) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 8560027923010472411158) (lf 12953559213) (lf 12953559213)) (lf 13503521126143666995246) (lf 100066497560630)) (node (node (lf 3825606665) (lf 1044920335097200652) (lf 3825606665) (lf 3825606665)) (node (lf 15503777927) (lf 7969876236634862157862) (lf 15503777927) (lf 15503777927)) (lf 208914994790492) (lf 9371765728147973521432))) (node (node (node (lf 9740205143286557491204) (lf 85768350105628) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308920467) (lf 1130522265537675312) (lf 16308920467) (lf 16308920467)) (lf 1810643) (lf 3473729)) (node (node (lf 810733705035423890) (lf 1144009971320225838) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543129) (lf 8560036922513145774088) (lf 4362543129) (lf 4362543129)) (lf 15369543845) (lf 810737553325326360)) (node (node (lf 794649) (lf 117654187327564) (lf 794649) (lf 794649)) (node (lf 12953575607) (lf 9076861016248450646038) (lf 12953575607) (lf 12953575607)) (lf 1657386792527921200) (lf 6443073603)) (node (node (lf 59926672416781) (lf 972862741193359374) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 1153022671488221232) (lf 59928551710789) (lf 59928551710789)) (lf 9408965512754617893054) (lf 1143997876692156440))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963853889584152600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 1098963530759962638) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663119) (lf 8560181059691454447664) (lf 1663119) (lf 1663119)) (lf 2105536)) (node (node (lf 5033271307) (lf 9371909845535072895004) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593337380) (lf 1107982275759226928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1826971) (lf 3260741)) (node (node (lf 3691192343) (lf 864790089602433076) (lf 3691192343) (lf 3691192343)) (node (lf 101717107974297) (lf 7231916385199915925512) (lf 101717107974297) (lf 101717107974297)) (lf 7449927751) (lf 107212585041944)) (node (node (lf 319523) (lf 117655261151318) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 7969741127546529169444) (lf 17114325167) (lf 17114325167)) (lf 9224480056519836713138) (lf 13087014996))) (node (node (node (lf 1089541) (lf 9371720694350722990108) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 792718756635082774) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8560262128882793775160) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 95118293049477) (lf 7084369473998944649260) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 1130531062973005892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761885) (lf 3318163)) (node (node (lf 1253401) (lf 1144013269855109172) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 8707908112678497615880) (lf 1548467) (lf 1548467)) (lf 7584161865) (lf 819749701120606252)) (node (node (lf 1026919682161262724) (lf 828747552714588168) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620096901296) (lf 9076626836764408348708) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7986667575) (lf 702645112269930520))) (node (node (node (lf 13221601413) (lf 810733701276532764) (lf 13221601413) (lf 13221601413)) (node (lf 8781442908838841073806) (lf 891802896575283236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061472918) (lf 8560262136579375169606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211559)) (node (node (lf 1450125) (lf 94564443127852) (lf 1450125) (lf 1450125)) (node (lf 105015777091751) (lf 1130531064315183192) (lf 105015777091751) (lf 105015777091751)) (lf 1990885) (lf 3482023)) (node (node (lf 119307280507017) (lf 105558217130048) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 1153049057485979662) (lf 4362575925) (lf 4362575925)) (lf 15906717924) (lf 864790095440904244)) (node (node (lf 3288653833) (lf 1130538755527983112) (lf 3288653833) (lf 3288653833)) (node (lf 97926681115943859833552900) (lf 8560081975002093977638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986815033) (lf 7084360455804573614104))) (node (node (node (lf 11208302727) (lf 864776897878818844) (lf 11208302727) (lf 11208302727)) (node (lf 11879702701) (lf 1044926383417786406) (lf 11879702701) (lf 11879702701)) (node (lf 6510288969) (lf 1153055660864077932) (lf 6510288969) (lf 6510288969)) (lf 3408183)) (node (node (lf 83418980840614172431630340) (lf 864786791604420654) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 6125057697579801018376) (lf 3825655861) (lf 3825655861)) (lf 6778560549) (lf 3539325)) (node (node (lf 990878240020267148) (lf 1144019866924875840) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 9076545764274534137878) (lf 1564735) (lf 1564735)) (lf 16040911023) (lf 105564055797824)) (node (node (lf 1400875) (lf 1107970729880502284) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 9002983976757023670310) (lf 57730333745223) (lf 57730333745223)) (lf 2089087) (lf 864774697781821464)))) (node (node (node (node (lf 1335429) (lf 1143997876692320280) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 828747553519894548) (lf 103915728511141) (lf 103915728511141)) (node (lf 1958031) (lf 9002983982254581809200) (lf 1958031) (lf 1958031)) (lf 3260675)) (node (node (lf 42334217805837) (lf 7084333445201925619756) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 891813891691561016) (lf 101716973740197) (lf 101716973740197)) (lf 2056395) (lf 3211591)) (node (node (lf 84023517546404981246148614) (lf 98961147363380) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532897460) (lf 1153018270757289992) (lf 105565532897460) (lf 105565532897460)) (lf 16577798375) (lf 810737553593761820)) (node (node (lf 1368227) (lf 1130480481410842632) (lf 1368227) (lf 1368227)) (node (lf 106115691389105) (lf 9076545771971115532324) (lf 106115691389105) (lf 106115691389105)) (lf 7852433461) (lf 7516979267))) (node (node (node (lf 4630585349) (lf 783712101901647900) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 1130512368188047382) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 9076861034940148318264) (lf 65426780905495) (lf 65426780905495)) (lf 3162383)) (node (node (lf 1171595) (lf 864785691555921964) (lf 1171595) (lf 1171595)) (node (lf 31339772698647) (lf 1098986071620747332) (lf 31339772698647) (lf 31339772698647)) (lf 794719) (lf 3473761)) (node (node (lf 1677910025) (lf 864791190456238134) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 1153056753664835592) (lf 1564851) (lf 1564851)) (lf 15638249700) (lf 94568939356204)) (node (node (lf 88859811120685952352403462) (lf 891797947497889800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 8560262117887677497380) (lf 614467) (lf 614467)) (lf 140204310421687) (lf 774702703623634968))) (node (node (node (lf 7231862348606289805445) (lf 819740898920677404) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 1062939682415673380) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 8707908156658962727000) (lf 5973401685) (lf 5973401685)) (lf 3424553)) (node (node (lf 1543675923) (lf 1144008871808598060) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1071984265065775208) (lf 100617327796375) (lf 100617327796375)) (lf 1990887) (lf 3424633)) (node (node (lf 119309428007061) (lf 105558754033728) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 8560081965106489327636) (lf 4094074925) (lf 4094074925)) (lf 130307833233580) (lf 107214463991860)) (node (node (lf 7046750217) (lf 738675560435449868) (lf 7046750217) (lf 7046750217)) (node (lf 125357547602052) (lf 1153018272770555942) (lf 125357547602052) (lf 125357547602052)) (lf 1693418338862825528) (lf 810731503327019032))) (node (node (node (lf 13355835527) (lf 85768350007324) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1098969578946330662) (lf 1466419) (lf 1466419)) (lf 1777878) (lf 3522871)) (node (node (lf 99516339626131) (lf 95663954657326) (lf 99516339626131) (lf 99516339626131)) (node (lf 466999) (lf 8560027915313891016712) (lf 466999) (lf 466999)) (lf 15638241477) (lf 3441023)) (node (node (lf 188431) (lf 6443139144) (lf 188431) (lf 188431)) (node (lf 8523358271) (lf 9076590800270807924758) (lf 8523358271) (lf 8523358271)) (lf 62129856946225) (lf 5637734467)) (node (node (lf 15772000427) (lf 792718756098211854) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 1153049059096592422) (lf 48933166948361) (lf 48933166948361)) (lf 141304358953199) (lf 83568521445400)))) (node (node (node (node (lf 1335431) (lf 6715389547731715719196) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 972862741596012564) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 9076843016143592292400) (lf 14430134419) (lf 14430134419)) (lf 3449251)) (node (node (lf 9887797121271134789642) (lf 783720899605282860) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 103916265447573) (lf 1044936279022436408) (lf 103916265447573) (lf 103916265447573)) (lf 6510321749) (lf 3244363)) (node (node (lf 118207768879239) (lf 1144013269854912564) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532881048) (lf 7305793433487435923464) (lf 105565532881048) (lf 105565532881048)) (lf 16040911047) (lf 89620667432988)) (node (node (lf 3557138469) (lf 1130484879457419272) (lf 3557138469) (lf 3557138469)) (node (lf 141300197728441) (lf 7305703376888051138596) (lf 141300197728441) (lf 141300197728441)) (lf 16443654324) (lf 6641530511643681980440))) (node (node (node (lf 4630683653) (lf 783712103512260636) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155303) (lf 1062934734277804054) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415303) (lf 8560181070686570725444) (lf 135804250415303) (lf 135804250415303)) (lf 3277077)) (node (node (lf 11745222795) (lf 94563100852268) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 140754334285892) (lf 65424633159703) (lf 65424633159703)) (lf 1827031) (lf 3309923)) (node (node (lf 1677893641) (lf 1144014369366540342) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 1153018271025725452) (lf 1466539) (lf 1466539)) (lf 7449976939) (lf 107213927350316)) (node (node (lf 1035923583015338118) (lf 1130531058946473992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 1153049058962374692) (lf 1663171) (lf 1663171)) (lf 1144050111280365750) (lf 774702705234247704))) (node (node (node (lf 2617319431) (lf 819740900531290140) (lf 2617319431) (lf 2617319431)) (node (lf 4362477615) (lf 1130500274633703462) (lf 4362477615) (lf 4362477615)) (node (lf 48934106505241) (lf 9076861052532334362712) (lf 48934106505241) (lf 48934106505241)) (lf 3408175)) (node (node (lf 1220629) (lf 810743596075876398) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1108013062084804712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925315) (lf 3187075)) (node (node (lf 972878684850667656) (lf 963875879145603136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499757) (lf 9076861015148939018260) (lf 499757) (lf 499757)) (lf 62129856929839) (lf 1144013272338382900)) (node (node (lf 3825508361) (lf 891797947766325260) (lf 3825508361) (lf 3825508361)) (node (lf 98531217821732469624815622) (lf 9002839861568947552294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2089211) (lf 7896026202248525037592))) (node (node (node (lf 7305658333200028598407) (lf 85768350040092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 891809493645049904) (lf 16308936883) (lf 16308936883)) (lf 778315) (lf 3473723)) (node (node (lf 99516339626117) (lf 95663954755630) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 6494001586253917896712) (lf 3825639449) (lf 3825639449)) (lf 15906676901) (lf 774708756306296856)) (node (node (lf 532509) (lf 139646433230920) (lf 532509) (lf 532509)) (node (lf 516143) (lf 8707836062781040951318) (lf 516143) (lf 516143)) (lf 13577312605488510992432) (lf 10939662408)) (node (node (lf 26941055131685) (lf 1130511268139532302) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996939) (lf 1153055656166457382) (lf 5167996939) (lf 5167996939)) (lf 9445881521099734106302) (lf 963853888912982040)))) (node (node (node (node (lf 1597579) (lf 774704903452196892) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 1071941933398343700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327135043605) (lf 1153051258790969392) (lf 64327135043605) (lf 64327135043605)) (lf 3383707)) (node (node (lf 95118293049483) (lf 810742496027377708) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915996881045) (lf 1130512371275055172) (lf 103915996881045) (lf 103915996881045)) (lf 6241820749) (lf 3359063)) (node (node (lf 819738705199775878) (lf 98963563315252) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516139) (lf 7969885227341442498568) (lf 516139) (lf 516139)) (lf 15503777959) (lf 783720904101576748)) (node (node (lf 125906229436549) (lf 747682759421771784) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 9076590807967389319204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7986896983) (lf 702645109854011416))) (node (node (node (lf 11074084997) (lf 810733699665920028) (lf 11074084997) (lf 11074084997)) (node (lf 131404458746023) (lf 792723704772952100) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571270) (lf 1153049061109858372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359007)) (node (node (lf 1171593) (lf 94563637755948) (lf 1171593) (lf 1171593)) (node (lf 93696104703966975552176150) (lf 1130531063107223622) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 843811) (lf 3285391)) (node (node (lf 5972893705) (lf 100063075008566) (lf 5972893705) (lf 5972893705)) (node (lf 2056363) (lf 9076861010750892507148) (lf 2056363) (lf 2056363)) (lf 7584194637) (lf 864786796906020910)) (node (node (lf 3825524773) (lf 1130534357481406472) (lf 3825524773) (lf 3825524773)) (node (lf 55531042086981) (lf 9076897052742051069988) (lf 55531042086981) (lf 55531042086981)) (lf 9372058511608756486326) (lf 783709903146827800))) (node (node (node (lf 4764852231) (lf 864776895462899740) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 891803996086911014) (lf 7583703085) (lf 7583703085)) (node (lf 53332287332377) (lf 1153055660595642472) (lf 53332287332377) (lf 53332287332377)) (lf 3424565)) (node (node (lf 29139004497941) (lf 7896026214343152943150) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 1071986464089030764) (lf 1515577) (lf 1515577)) (lf 8929278100447367282850) (lf 3416479)) (node (node (lf 1286173) (lf 963875879816708160) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 9076536757075279380502) (lf 12953559197) (lf 12953559197)) (lf 17114718443) (lf 107215269199936)) (node (node (lf 7046897713) (lf 1130531059214909452) (lf 7046897713) (lf 7046897713)) (node (lf 1035945575395639430) (lf 8560172046994641551398) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 208914994790460) (lf 864774696171208728))) (node (node (node (lf 10268778631) (lf 85769423847452) (lf 10268778631) (lf 10268778631)) (node (lf 8929043885775664726162) (lf 1044931880975925296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810635) (lf 3522881)) (node (node (lf 810731505810817156) (lf 819754093060210740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 532537) (lf 8707610875103090622472) (lf 532537) (lf 532537)) (lf 1892455) (lf 864780748853870616)) (node (node (lf 794689) (lf 117655261069388) (lf 794689) (lf 794689)) (node (lf 12953575599) (lf 1153051257046138902) (lf 12953575599) (lf 12953575599)) (lf 7986913395) (lf 13087014988)) (node (node (lf 59926403915789) (lf 1044920335231418382) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7305793455477668479024) (lf 59928551661581) (lf 59928551661581)) (lf 2105598) (lf 963853888913047576))))))
set_option maxRecDepth 524288 in
private def p20059 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ec359c519036d1ac62e38b9e800f18dc00346a78fce05dc3d246a58a3e0f7a351c35719111a661d68d02833306140cc43c787560f1a0d7c187035d0f661d683d88d030fb4683466f8d0219ba31ec6810c7919e635986b08c2719e430946258cf21892308c6a70c21190e35386428c5b1a9c31644e98d8e13a234bc6c70d31197e368865e8c9f1b4432746778dbe19da307c6df0c1d11e637584788ccb1bac33243f98d920fe2314c6d90c5119d636b86748c131b5c30444e98d7613a2260c6b909811a5635b84c088f31a8c23c46778d4a11e21fcc69707f119d634a83f8864719d419146738cee0c8a307c6730645001e30780068c13182400346118c22001a309c613000d141e02f850685b70ed416d43d787d20f5a668c3b319a133361bf8ccc8207175c0814cc980e2332265dc073197503560ad80d48b0f17642c341f3832207ca2fac5d70be917e62eb85f88bf7175c2fd41b7831e06da0dac18f036905960ac816482cf05640b3416d82b205b20d4c18d0351069e0c681a6834706340d141a5831a06920d9c18f03650f2e1d983ca87bf0ed41ef427f832609fa0d0c18d034131e61ac8c7885a301c41684d218976348221ec51b0879342e0388d0a9a2b01b468a4cdb870a336a657c075195d32f61d98cbc9a6f0cdc19882d4844b009426881b6843f087c19482249a6b13e41e74d33810a02b2683c0371a0d34c61da843705b534be29c85469a5b0a742a8429789ea0a5a642c3831909192e33c864a996f058404942d1831e0b4465b4d2b89121122694c2270159349e0c782cd0a3a06d20dcc18f037206dc16182368d07063c341469b8dbe1a6a683c3ab09c2341a692c41f078b0eac1e2466389e6198a653c18f0596329a341c51d0d0534862b48cca8297052c690443d876a01cc21e83de800b0014056462f8dae18ba691c14d1a4300f404146718dd619c41914d1f819e04b420e803701cd345e68b850687a701f431286790d260eb41e94d1d899a151a68dc18f194d34661ea8d17815a18cc34846398a1e14b21e6c6d70c710a5e1d9804707990a4614b82910685345611c8cc69a27134426980248a0f141c1ea4d11899e164a1ebc05907ad343e25d85fc8d6b1b6435a84c08837106c03e4cf589d614b22a5c5390a951a0e16681b8888f111c2a3441b99ea1a0a017c02f0835343627685989a17144c6644429831e06e21ebc3ad0a1210a41eb4d0989aa15aa223c4d50b25106e1d584e508360f121e7c3b5079d11162228483088d341e20e83c49a0b13e46774d038a1210bc1eb4147828e019404142db8a3601a41ef42d985b20cbc16d46338d9218ca155c00d0012047a153c2ab064e0a9a653c075194d32c61c38cb08b3713bc2954123890211ec1c285f88243048c00a81208b2f063402281a08aa3166c26385968a9b1544262854c9a031b8c329c6c70ca516f626184c50ad5034606880fe8b7316e426785bc8377063c28e81ba99af0dfc66b4cff857a1bbc334c6d10cd133f62d385a10fb905ae0ac816a99f706440f6802487ab0eb41ea43c987660f2267cc273068533de0c7851909bd33d636c86228d1b1a3436b862099e707ac1214cf18dc21a76368869c99df0ecc1e7c041079d160e26f85d90b06124a344c1850d120662676c36b07191b3e37085d10c2f185c3674ceb8a4a33a612c81ad178d339e24d85dc87870eac1e14ce58dae1a32671c85d02f61e72670ca4b037a299a66fc50d0a552eae0ea8baa99bb034407d4cdb8bae12e42d985f899b30d5c2a285e299af07ac132824899ab125c22d84bc99a7129429f8c7482070e042fd40fd81fa003408143a7831a00fc27d829b034d0e961d383250749334602583ca8c1b105c20584408c17001c306860a999f31bc3544ccd84ca3272665c3870bf933260c78cc899770ed465d4cc9859606e2663c18f0a2606da662c4ed0a59330e1da851107bd330613982d48bfb175c2fe43d187660f4265fc3b3031a01340124cbd89fa01341e64cbb88720f7a069c0d30685022e0ae808a846f08dc11a83429973102c2048248996f14740dc4cb5831e06ea659c0d1023d32c62eb84bb0ad217ea657c18f0a3e06ea656c35f074532ae342862b8d9218aa651c15919451afe34386378d7e18da331c5810b25187630e866299531b643414ca78a3e06e234fc6eb0d3d329663886aa8d431acc350466d8d421acc3364ca386be05aa344c6890d4e19122fbc5d70bed1ba62c683530bc11b76292819717351b0636085788d8b197c36886e08cb71ba4375865a8a6b07ac12245338a66130c29a46158dba150430a86c30af91b0637486eb0d81186630c86c4990f0d546434ca198de1b6a64fc6ed18e2324a64ec35d0739324e1a88c9299370c2c6364c998322064c1a14c9783d608822bdc5250af532560aa829102ad187e30f86650579324e253858d0bc1324663f838c8cbb1b7c32e4c8f876e0ee42494c8d889e104c2124c8b882610c2639cc730af932262a08204990f129c2a085e2990b09cc641c1eb06c20d0a640c2f50b1a0e342ef8c7f98e219ea63ec36301e605a263dc271057931e625385e08cff187433f46598d8e196232ac6eb0ca931de068802498eb15e42f18c738d8631c636f86dc8c7f1bac31f46418d661902637c6eb0dd131b61ad839c8c770d8410e461b8c3618ea0b4c15902d1) (ReplayFast.packedGroup 6 0x20c03484109a8b25d4135886f12ee1a3c1c08495073a25bc16f853f0b1611946a1c5dd1a4b1b8430b8d178a4a1752360c6c10bd9338e1ae836519c605dc0ba87de9a2b05e40bb894a9953150464386619a02080a30dc271035a19cc32c823282c70d4c2c880e50512198432f861b0dc2058c2f2808d0a7a0882644c6ed18ef31c43744c6d866e0872632c4a10b161782631c58b18f1317665085e0989b32845dd4c4384d230be1bf83a2983b0dfc1244bf18b5617aa5ddc37516fb168c2f54b5784e219c25a4c34f093e023c0728162967f144c0da4b2d8c2e1b82350c6a10de52b8e27d81a295c31b8430b85d48dbf2d0c0b78b748d1f02940b5468789ea18de10d862983de151a311c37d060a31b2283c0490341131627881a2886b068c0d084c3001206da219c37d06120e821e2c06b18ed08ee11d8342858f107c36f424180da0902015c02b07de0f12097c4fd009a0692009c637165a04bc5f88013039e3172099c4fb0349004e31b8b2d025e2fc400981c11775004e2198012825f0b1c62e8637165a04bc099443389e2337a163c637165a04bc0f08c1c847f08fc64442c386fa326a11dc53b03e504be009823b0a3206d416384c50ad612ec1c285f9025e004c11d8519036e00240da8637165a2b8c57081e303b630bc5dd82c3073635646a4826c858f004c11d8519036e00240da8637165a2b8c570843318ba078c0ed8c2f17760b1c1618d4a8867337c00942c98536069a11bc403086a10cc249420f8532069a105c4e7078506e613982d681f301d40dc401398c603e40094133983a071c0e98bf11a8a2eea07cc12f004e002431b8b2d039e078c0f081db17e230bc60e8bbb009a01240228c4316ae2cfc1f880f9189a01640998b7d059606cc11382391692021468b41338c6e2cb40958d1501822d2207cc4e10c6e2cb41f881db1776078460e81e3185e073c5f88ae315c2354c653851f16922df40dc80530256083c14a807d0346188c27d8ca91a4a3192009cc630c6e2cb45718ae100262cfc07c8133177614cc62e81cf03c607841f58bf1185e30746ad8c4c826718dc3438b2c825f14cc62e40f98c6e2cb46a380f918ba04cc5dd81c103ae2fc46178d0b025e2df2099c637165a2b8c57084f1034e06941b0813316fa0b245f881cb038e30bc60e820b046d0b260388d42846f04cc5be812715c62b841478343071e0b2418a41338c6e2cb4099812b185e0a645ab40f98c6e2cb46a3812700522b8c57081cf03c607840ed8bf1185e30745dd8237002a01d4038806d189a2df45a4812b010a141c5ab868f053218a40d080f903ea057c04842379ab206e426181a7034a0a3c105823706860b1c0d94d478c6e2cb40148ae315c235346268d471692014c03e86210c5e355c62e81cf03c607840ed8bf1185e30745dd8d5b80ea147c0dc8d59841e0a540d04d578c6e2cb404280531a0e2eec0e08bf100ea34a46634d5589e214ba6a3cd531a8e31726a9c06f0c6e2cb40e781e117e2307411c8d518a3e06da6a6c637165a2b8c5708d151692351c62e81cf03c607840ed8bf1185e30745dd806d047206cc0db82c3058e130c6a5c1a7034a0a546a4c20b0685351e6a380c11839351e31b8b2d15c62b840e381d317e22eec0368d429a2b00a4363c0530d8d004e31b8b2d00262eec343c1c117e2074c60e81db18ba075c6178d151692342c34340138c6e2cb46a48c2f00262fc40e781c71a8d352631b8b2d03ba078c6a3cc1d18ba08446a740138c6e2cb45718ae1002630740f08c5d1a8b13c410ac5130a59004e10a8211034a165c26184c5051e06e411b8013036a07cc16383428d8f141c346c68d00f9085614a82148c6f1b1c5be80bf0c6d1b1e36380c9183a051c01f8d45177534e627d81a698af09cc1c182d68d8f2b8c5708c571a8e2eec01f86c700d2352462e8d3917e2346c6a5851f036e32146a64d4b9a9231746a38bbb007e315c6a581a69a73352469c8c5c9a931b1c6a38bbb1a0f13c4681c5110a6121b608980d48d8f341c6268d471776315c36383e1197a310a363cae115c6351c5dd8d5117e200fc27881a7019230743638b4900c602e40418d49167e340c1b08c4d1a8e2eec62b8299028a2d5c0b28b7d088a0584215886c8d8f2b845718d47177635445f8803f019230740b781c516fa30bc03286c69aa300fc0338d429a9f13c40d24d039a8e2eec01f8c57034a13c427d8d0318b935360d28d4b89f6340a6a4c1c5185d341e6838c5c9a8f02fc0648c1d0c6e35145be43c5883a0f126a2c1d5037a074462e8bf11a1630ba10ac2150341341e62b80c9183a077c0ea8d069a87144c2788d41885206dc0d38c85034934fe27e81a69a7b0d741ce8331044134ee01f81a08d0f05bc5be4037806e0eac06780071a3d18de0b78b4881d31a1c31b816101d134e662b81c3039a341e5dd8c2f074e340e2e48c649987181c2ff83910bf9090612086b299570c241ce439f86fa0e7a644c23d06851ac63588b92811314ec04481f2812b17245ce403589c6021401a81fd012a32ac1e14b5d8a1a33d25adc1c9175d2d662768cde8dd70e141a146df89ca0f120b4c35f02d11b665ac8b5d03922d6a35cc6b917462e140e48b928daf01a466146d189de0f42364c51707bd1b1e0a280828d77026c01246b98d7207340ef8b828d732e6c0e28b888d6f)) (q (ReplayFast.packedGroup 6 0x36742c686e10dc6197c32982f91b51127e30e88bb117222dc24f845d1b2a1abc35686190c2e18f46c788910a4a096429f857c8c7b0b7c185889d0b1e345a30ec5410c7a18746c7896b1aca363c4b488eb092e0ddc6c788eb03d209544b4854d06ae178c2c585330db61b8c29286710ca6316c13782030aa2065407982a08c3b18f4184830b05be25a44b5890f1262163c22e834f0a4a065c13882870c3a1752488c65f050d18f6488863d1b6e0c2c41f8dbb10de1264292825f0afa31dc3614dbb82f225ba6dbcd8f1acb359412a83571b3a362e37185250c3215f231ecdb7107e18f46c5886e9b6f1ebc6b2825503d2362c4378355011e081432986e318c5362e24f8d950d5631c466c483f907e05e448949119b6e36ec0468357094a336437186e50ca619e46c58dbd1b2a24443d788ec9b7b23bc3d789129b2b12bc6ca4dbb82ca05ac07984951222244c1ab8c65095e11746a44db7869e36ec0b280d70b1a3624370865f1b6d36ee2a682810aa21634063825f183536e625c81029b6f0d3c0cb82f9051936762a085e3190e126c43743fb87f6022a6c7c37f04d20e726b2c8ef02f220ba5a4c0f302c9206e27b81a48fe7129c2a08d9c8fdb22ec0bc881a8f5f0dfc6c7463d86aa2d242c8863d0dce36223cec79d01621fcc3d7817d0fd934262678d0898ab12942f147ed8fda22ec4b58543096a0dec1af8d65188636dc47746dd84be1b723f6c7ed1176150c4b547ed86be1fb40b2854d12de11cc232858b18aa154414e830318511fb64b5897711760d7c046838106ae12942f186db0dc619943298d8b11de09a41ce8d210ad202d416f859d049606ac166893306e6041c16047af8f5e1fc425787ed0a8612641ab85e30dca19e425e87ef88ba1fba6dbc2551aad31ae2c68c6a8fe725d40be87f29b6b0a3414380d70642059404682069b3f02346cf46518ce219441014db396e62f546d8c071036536be5d08c1f126f13dc0d1479d926e1e740bc87f0926f05d40be886e8ce70dcc19186730cd2196449b4dad84e2065c2c686e90d8b1b141434dab8a820d5c2c685df0dc21b8c32f86531b53097c0cb820306420a1a6d3c54106ae126c2f18da58dc6368e30c8da184be19026cfc0d702c936766cc85e28bd3156c2f44d9b84e20b9c1434d9983d21b6c37186550ca618641198203038615da6cbc4971b2b117425e4d93832e194c1044d9188ca17425bec4ad16f9363e1348c9a9b1b11742124d8b83d209541024d898a8a12942f24d87894a33620fbc32103ee0a1a30ec61d0da9361634e84249b07041421840af87f602ba42ec4b110b932ae1be8caa9a9b07ac05a8242920b35244824d479a8e1bca482c3530b221782369c4bd0cf21b4a320c5250af9058e2568bba816319040b180b10fbe251c4a58d4d095e241205ec365014a059407580f10d1e11fc03f802519f621cc05e808a920b24144a4859106a6127c22e8d819a9217823b8c0a30ee135fe0f58267016a15a41c382489afb0bcc131838c9af70bfc1c64d5b8ab617b23b8c09d004902c60b180b10cad02be057808a8163058c32080b0851732442f040b186ca05fc1b681770516356c3f8816b02ca125406b80f301e203ac4b789130b220bcc1a685e10dce19fc370865f0ee225cc146838d04e2065412789330162095c4774d7984e216444b94d77896a2eea596c4a10ba22cb42f04d718a7e35861c68c7f0bc535361b0865701e6357268ac10502a93136138897386a635c2469c519036921ae0e08bc6816307ac1c1821b013a00940d880b1048521762d085ea8caf345442e817f10dd0a2e3af817f0ee9058e1ae8d4d04d60a2c1c0839d19360b7c184853302c624d447f884f0b1a21cc292855103d6305412c88dc82c7058c0bc865710e621c441f8d610b1a149437086170baa11744354873814a21ca32bc53303ce07ac32b891511a609642928d530aa2305232bc37304e2126c1a986710db61ba20b1c37312ea244c1a9827102c6079c0f5860f11de195c33381ad04b224de15c816f0461058e0b1886f1ab621ce0b28221043603c46ba41639226129c0b1896e851731346a6897704d60d740bc849b10e602944b9816501ae03cc48b83530b221784370865f1aee0e74198837d043624dc0ca8271051535de16f8309051209c449b4d7589ee069a6b9c525035a2fba6b8c2890cbe1b842f04d6f98e617726b6c0f3054935ae1358d698bfe0e92617c35d04ca30ba626cd4d06ba3594219826b07460e94198837f06160b7c626893311fe213c24d80a506a61634374816504361b8406b81950cbe0a32626c4b50b4615446a98c4d18d6349c6b3c1ad17ed35962f385fe9ac7163c2e84d6182f2126c374883e909f24cc0bc884e9abf06b415d4d5d814a05926adc0a510dd356613885a3035a0aec33486ef1775313646988ed11ba31346a24d578ab61b026a9c58b0b1a24426a6c6410fe60d743f884af02f21e7434784950fda1fbc29f858b08ba35242ee4d4b8cb219aa6a4c6e51a8f19e425e4ce39776162c3768c7119cd1906093817b02ea05f467186411295351625086e88c8325ac6a285e7024e21bc34780a508f611fc0b2896f0c8217fc239858b08ca34b462c464192ea12d41bd826b024e0e74666833106fa23bc110821b1266156c02484f7020e17b42a386f30a7219040b980ab0196) (q (ReplayFast.packedGroup 6 0x56407e409182b2207401e8161141900d62b9832b067a088401a89e1050a2aa42cc89b9007e07e445b8091017e280a048cac1007e293c2738185007a28741d5802702b2021402f816101220204313862d0f26182432280d9033122de20480350ae616644dc803f149e0cf419981bd03aa29ac5658513118a06da2ccc0350b320784565459983a6293c27881c7042a29aa142c04d00822454527403586560cf411085730b3200d4142840f01950a1614281fd02b2010401e88b70fbe28440b080810f2606f40e881d50252296c5458aa51a1628aa45bc03d03fa0ffc48b83ff081222dc50983e30a662862142c98d008200fc01e81f9139e07544ee8b59139a273c4ea832b06720a1201ac0350b3207844ee850d13ba074c6aa89ce806b16642b9853312da00d40f0840f13fd00d60f08035154a01344b8c1d3149500d61f2803492db10240f08abc92d7056440e80e5117d24d620f88be806b0ffc01a49318672123434183670b0d166619e83330b32231605a8248850b2794154841f050a22823efc7df009a01044ce47df935600fc522472f85960aaa2ccc5990e5e1f7c4ce88f103c206dc2898a4a8fbf1cbc2cc88f103a607540db851313691cbe2cc872f139e07540de89dd198e2742397c57306560cf411085990fbe07e4020856f118a1cbc52248c5808207540de88c507fe2a946638a5a918b15bc46247df94a207540de87de922f056448b45998ae60cac19e822102b605640ae8cbf0092166455589e3143e0ffc0fe891782c220723efca6d198e2b3a2ccc15d02b632fc2b9803f06560cf41108599131a071c4e881b70a2607844ee45998ade07f42cc872f87fe23122ccc9ab038e296c0db851303c22a9216bc43705ad15ce195833d044223fc2b9832b067a08840ad833302ba16640fc872f0fbe0924122818f004a24c448b89e3126715bc39b491787fe245a498ca4f017e24560e989b88fbf07e40ad815d0e421f7c48a8adf045629ac112c18f0449245639783ff02b6057448b802509961cd41e88914922f0ecc39b89158ade2aaa3efc72102b605744f089e30ade08ac4e8818f0e6e00920fcc1f90fbe27820fcc1f903fa293a2ccc32b067a0884541891513a515ce195833d044215cc54189d30b32245651f81ff02b6057439783ff14e60ecc01284cb07a1243e0e089a28b330cac19e822111fd15ce195833d0442166420783330ae6090c2b9815b02ba243c0fe872104b21cdc39a802491ff056c0ae88fe921f27440de81c9139e353c4ee48ff834a063426480248e5f056c0ae872f0e620092478c8f1037a074c4cf48f19476071c4ce48ad99c207540e48a3a8b330cac19e82210ae6056c0ae8a6b0b3200940c688ac8b330cac19e82210ae629ac2cc88ad837a293a2b9c15b02ba063c01284c90ae622b40d28a4e915b132428c81d50a5e2b2a2b9c8ad03f61cc42b988f103aa2772478c4c919bd15ce26483b307fe15cc45dccdf154915ce0fd85730e6d22b626483b3115a07f439883ff034a2912456c1a5139d1c860ad815d0e421c7c01247df83f6273a2ccc4c903490d9e14d81a2856b133c2618598841312dc695841081630ad4058820902fa05fc3ef4209929605ec3f840b1856a02c432b88ad02fe0d9c1b6858911760d244ba826111e202344b5854311fe244c1b180f31b121b8c37386530cfe08241c6819505be0a8413982eb126523fe45d897512d616242a182610692243c6c448f191da15421b3c8ad02fe22ec1b6865711fe23c44ba834904c20db41b348ff917625d44b58543011a09841a484a50bc61b8c37386530cfe08241c6819505be23fc0cb891291ff03cc153484f8692094c42748f395e22ec40e78b8a91e323b448948ad915a251a125c4b707b61042123c24b0662091a476c363169122b64a4894b095e22b422e88dd8932352466c48bd84a2213e0f482048dbb16cc36e479d85ea358a32dc3870bf5127e292825f18e6321a1b3c54119010ad6058879d093e22f415a836706be093c134896d11e207a44b883570a8a31943718653040608140cb808d1692245215ac2b506be0d9e4ba817910e10ad645e8cab126a0ad41d283a305be0c2c1b3837f0cb625dc49988ef122612d46ac465b922e23fa15accab0cb60dfc1c88d65065e0ad4177884f11ba0d5c24d82f903d2094449888ff19b2151407986e30542194c0ca8202856b32ac32d837f072235941b3832f122e23fc15a884f026703cc6b681650542028409942b5995623b4479835703d209440d68d530ce62f0c15a81b300e22da2476c5a316fa1bb46388d5306ae31944764d6592ee24cc47785a305de354e12881ad17f62f0c68bc51d0369196e655839d19360b7c47f834f122e25dc499858d096a09c40cb82870cb62eea48bc34f0b1a245c427849b032e24c42f085450dc21b8c32f86531b6931de24d86e8926b32ac1c0839d193625d449a82df122a245e1ab849b1b5923fe489891711fe12bc1ab849b1776354c62e4b4f882e0352599c45d12d33524632490f9b261b8a24fc79d0162127a475c35b06160e8244ec06d0365224612a81e90ab606b4119443d887a1a9416a483f9b0a1b823f6c55b0bd91b7608c82d68bdb0dec25a85ec8c3b149412f86dd0342165c0248b3302c22d3a24fc49f06be18743f6463d8a4a097c60c461d86be0d6c41f83450a82) (ReplayFast.packedGroup 6 0xa0405489f9153a284c4eb8085006d02a60548a1107c202c2054c42b02b204b405487070f45206e55e81c3148d1cbe52281c315491b46109881a8593123424381050882298c52f8a5b141602a6215841d025a1ffa037c4fb0591000e001800901522aa4058872f140601bc0318ac113720fac3688aca8e5f02c4001816f146e019403989b915820fac2998aca815302c405489b907e20f945658ac11a0e000c00c80090e5e29ac0e08a4e8153000c0318065140605bc51b40038152000c2998acb02b6057406489b901620fc45548cbf03b6293a45dc4f9079102a62998acb067a056c195815902ba031406389b901620fc45548cbf008e02a245bc3f101611d061f283d48e5f056c0ae818f00ea0092054c21d015118b60ad815d0c591c3625383590bc51c2e53f83eb14ed1a661f883f315411a36533822f159d1a2e03a8d508c7318e452a81e114cd18e60e381cf14fd039e01a80090d162644036869906560cf407382210d1a268a073c699006a1a2c4c8806f00da01ac275899f13460cf41998b5d137a0914115863901cd1a6601a868b132201b44cf89a3039226d2073c999133e26bc2438333067212344e282dd089210bc15b88de800f001c073468d9a9e23c2345c0ab0195017e0b78998806b000c02f80df0069198e0bc870c89eb0fb405843c3816203ee1e180fb07c60fb455c43c3953a2a941f38aa081f71a6455e40df89ea33ba01ac68b01be1a3402f8035007e03ec34580df016222b41e18662806b03ec06f815d02b6009426483b50d1600d402f470793aa2a2c0b08299142100d60e481df006a020c0588663034e1c2c1f18a5b0e0e2a2a385ca5f0e0e2a3a331c1d50cc60f8c5234707860e10a207dc05f0e0e010407d47078d16037c346c18d031e22b207dc68b13ba017c06f80030d1a103c4ff80fb0e0e0cf40ad81590666057427b803f034e00d4012871b04b2098c38687130486188c2144707915a292c28c81d102de2a5c6648a3281f7056c0ae8161143200f401283b5157a00f4552815b02b203ec0a680b10d330f84562468d8d16017c06f80030d1a1c1c19e833304921a62383c0bf00bd1a6602f8491090e02fc6a884108d1b2b3c552833d02b60ccc0ae8a67048a08ac45681c509ee00fc0d38a97004a0e9c14c8ad31432107c3a0468b80be000c248848709d614bc2868511017e1042331caa503aa2912020c15b02ba0ecc02080248c8b1c1c0ba87188c5b063401f80248a27056438581750ded090631c844280bf037c02f8533136a144c19e82410666102c12481c71aa2299a289c05f0a66144c55e459983ba2a5a289c05f0a6626d42898aa50a970f94058451381be056c0ae8cbf12e1138e459817910310b1e163802f142d0906001824109c613ac2a544e38006090402f80df09c626d2284c3e50a11138e29c81c703a607745338a4b152e063c28c84f711fe24c400884de8483000c02f80df067a0cac10d85990a26277427b84e3048114262048abc8483090428c81c714cd09062048abd00b2191456b8509038e299c12081b713fe089c3164645838e07745338683152d18b60428d188a271434001832b067a144c10d459980be000c195833d043626d4286851389ee14b2271c15d02b632fc20484e319be26d2271c8bb07ca337c55e405f80060cf40ad832b02ba017c2718513197e086c2cc4513881218b41f883eb0a2518b64d783e31355138e06f81e109c615cc06f462b89ea0f22271c05f01be0cf40ad833302ba32fc27189ab07c626bc2058249039235444cf405f81be078402f459989ea152a02fc9c901be017c0e4899f0b32077c4d34599890e1a0c661405f800627244c68409135e140c02f89c50a7217044e084f30a8d017e29c85150bde103c2b58991044e021402f8d188ae707544ce451388122a72271c1e101bd0a1629c8cf681bf037c2998a7f0006171454385c90509037e2998a7f14f6037c2718a770a26268c020818514e5144e01381db03c60fac0e78059147e29c452a80490d0628345438513024e0524513868d0d31144e02c80270e5e289c34c812b0d19138e2998a7f09c6144c4d144e381be14cc53f803f147e070c2714513839e138e52a83c38a3e06dc19e833319710eee0cd821a850b198c54241f980b2015c02a8a7714aa329c513419983c6076c538820f147d037e2998a7f000603f4539815d02b6037c01283b514ee06161f180b081bf14cc06f8a7e81fb13d41e840df831a063c06cca3f03862952048c1770ecd00d60ad815d1a25000e2b98035000629cc0268041147e268c0ed81c114fe29542778214800700d44e98a830ae60cac19e822109c60ffc04881ff147e0124506803f1346009c0ac80d901fa0f0c342868b0c5618940d184fb150a107c48c887501be000a07ec3f1098a29fa06cc03f1346067c06c83f107ca29fc6818a7681b30124506803f1346009c1e186850d1618ac31280d9000701f40018cb681b30124506803f026e268a048c03513a62a0c1ff857306560cf41108091007e01244d180d901fa29c40f181cb14fe29542898cc481fb0364506829b12d6227a06cca0d126a2a12048c3bb006a274c54183ff0ae6009c195833d044202444d1804f01fa036414e88bf0b162a1207ec9a3147e075c53840d987fe138c06c8127029e050c53d8a2707de015420d83c281b3)))) (q (q (ReplayFast.packedGroup 6 0x1f6225fc4fb0b2512c60868806892f03b401244918fb204244a0427784ee161a243c2a3054a01240d244478f1a1e4426f44438a82230a21fc4a5094e21da216c275004910ae2c58d9087f309141fc8248883701146a743f980da10a21ebc4c7098616ea1eac24105510f4e03381b2879b0c8411943c398322cfc5e743ad8336087a1b3c28f06850ce614b85fc863b0a6410f42d18aa615e2164c653109d0b1e29f82c198e60afe29f8c54852f154c1194241866e088a11cc359195102f605680bc8417125c6c641f7869e07da0fcc4ad19c503e628f80f883330de46ad405f8956017a0c5c3850db9062617c8daa82e30ebc1fc4141875e19d2074c4b501d1039e1ba80e6827b00e4105413b86ae362209ac3650d1d04ae1a68c80821f01d435240fd997a0a5c10d40e986f617aa073c4b117e102b605288ec8153181c658403186c205640528c85090205b2003c0850062001a03ec26b0745017e2268c8a80b30d8463682a280ab0d34632405388ba2522020c2c1063a0afa01bc4f3088d00be0bb8952805b05e43cd40298b661122002c003000a14cc0168639005e00ac01a80750a6600b4017802b006a18e40368028805f00bc53f81db147d00be0f08970805300b4248848700521042016c5330082039c4d189b5005615ca014c5390a660ce424686390a3200b4664802f03c2074c55e89ff1466292c1d6805909ee00ac01a89dd00320024014808519ee069c14c829b1432161c0678d27044e02b431886330c161a4425f8741197a2a92017c533005a1c2c5138a7714fe07e40ed8503147e0f5427b802b0d2600d44e98625001200a403e819902562832016c02d03c60784538402d8b3229fa015c0450481009e4788a55121e28fa002c533000603f402080a9000a13dc3688213009201141b38027009a068c140802d005626d44d885c9138100ae01b802f143227745698aa50276107427280e9005500be0e7869913a2282c5378a5b005e04ec1e14037958a073c531402d8006001427b821303460a04054836701fa1b440268049004e00240228195049e0104243848d028203043418443005a014c01b89ff13fa27a450389f50d3201540174053946628c42e28a38806f014c01b8ac51542285c56486990256106c1634037806e10b456b8ab31442138401580558d7e347a01bc159006e06240c587330e2a0d540b88650806f0154510803713cd015602a85c51431015601b85c513b900de0298085006e2a942e48aae805b121c2468443004e1f7c4d88995131a26644c889c50756347c20e80cf010a016c21686350f061822002c0a900820ccc00280410182264407e814100bd001607e80a900820ccc0a088ad027a2b140028075157a10ac1f48a4b005a04d402a83d2800b03f4054804106660504456813d149600b4562813500aa121c246868315ae110c002862100fa0fa43528abc800b10b409a805519ca18bc1e683d7157a1a2c68d822704720ab44628005021d05060ad8487091a01c416882cb194e10fc092413d81fa076c52480d987e602c2054c041027a0364054876881b3269c06c89b4827b010416480fd032a13dc3688213009201140048027009a068c35b8281018205043ef89a7132a26344da89b1027a1a041e1c41d01d1050602082c907861424029862d158a2a5c4ee8aa507de0504042807d0d8e188455e862f1a521a2a316c0530d32078c5078a8b152604ec20d868085930b244da899f039a269a284ca9b03c62b3a1e1c9ff03c627ca199c72f0e2626d207ec0fd07860304063881b09ee1b4410980490a66068c0ae815b197e0564058807b0666073c0f1852707e20fac52d8a8b0e0e2a7468d83070f4d0cce058815d02b632fc19e815906662a944ee8a1913fe14241f28161157a1b5c54b83670c5a2b4c346824d083e20ca40dc0fd078603040208491090e14cc054872f0ed21adc38c862d082103f61e180090da203f4299872f00ea02c440d83e507d62a92462c9ff03b627aa456ca3303b6288a40dcabd03b6291a38cc52901610b2616487188ed32a5c0ed8a428153078c054472f8e5e299c0e08a4a8e5f073c0ed8a3a8e332a5c0e78a588e27267c0e1899c8daf0ccc19c82df03c6072c533851f1a3601d465d82d707bd18b6653868b146608e40b789fe878702c402085330a5226d2164c1e30396299a06cc1d903c62672054c9b503ae292a020c0c9008203640968063015228a40b789f2815304b406c806700c602a40b789ed038a27ba120c4f704320692082c10502ee05fc38c41058e2605e43b440d980ca04b2054ca25038a06fc513810514450106243848d015205440a282c901b2063c34180410886090435283c2848313ac10a40d9815205140a88487091a1cbc06c84eb04821b5a06cc2c90e5e0ed431680c901b11cbe29980a902a202c406f80fa859301fc054412987ce02c2054c491090e02a406482c900c6019c0348065144a289c0e4812885930324096c0c5006904a65198b5d0821041601f86d0815302a4004803b019200d206cc8ad01b229fa054c0df018a032401a806700d2041427b81a7053202a2082c533115a02c453f8a550e5e0f8c40d40a9818a032401a806900ce02fc06f82df09ee069c2398333067a090c01a8051020a0564243848d08820b240c380a9142e29ec4fe89db0452058409487948153) (q (ReplayFast.packedGroup 6 0x32c447d89ed08660d742c684a7119a09440f489810886023c43542398b1a267a071c0e306be08e44928927123a310c1bd88d906a2240430d826b0e0d186e46c8901124a249c45189d511210d4662188d904b2156c1be83a304d6149445185ed0a86245c378423981c60d7c1a8898b188623f41bb82390ca223f44a2827104b2233c0cb834f03d2186a11cc35f06fa0e8c13588cf0b2e065c11c435181c60d7c32883508d1b09ac656435186a2038c1af8c430b2e08e40cb88c3112e0f0e25a89ea86a3038c1af8c4306f623ec1a8894304e20f0c328c0a504d6059465683310436141e11080491ae90f0e4e888cd069e09440f484430ca10d461af837d074609ac4e885970473110c2a68bbc81c708e40718925124e240449883510786228c617870711b10f0e0718925124e08e4480893106a2097c2d1863d0d1a30921aac1e904650d46127826b04d2228c46c855b035a07a44eb40e38472038c1a88355128a26242838c2f11fa096429283c28a0f06ac0d688fd06fe35321aac23906aa215c49884b50a0e30bc4cc88368a0f0d541a880e30a0e208a1aac35101c608e41aa8c2f0ed21c1c4c8476991c212d44908c928e0f09642ad876886ab0d440718239131a22a42a0819704be36ba1a8c239131622244c6894281c708e4127826b04d2038c3f983551116233c47e894506a2065c0f482710c37150432843558472093c135826901c60d5442b8823106e1c1c1a7861a86ab08e41348355132223821aac239049e09ac13487f3096a038c1aa88a913330b8c6ac47f391121a3c46688fb12860d440f482e304e219ca11cc239124a249c423899913de1fca4ccc37b049e09ac13488a306aa23623f9c1750f990d562ad83550fe508e617c8239133227be18483a4933327bc11c899906ba27cc4fa8507832e141a4fac1750f6d141e12f8506933308e41be83a28a0f110c6d7423984d608e418489990a0e26260c488ce8a0f09ac1348239061226644f984b513ea2ea44c4850702c22d424fac197112e06643768c71139926664e8858d133108e613589ef047227ce0c48822847327bc134826b049e05d43db87c3032e07a411c49ef911227b60ba880c93d70d4c4f4c19919420afa490cca103310b6665085e2836304540d882d88b2f165c28381648923154413c8c22847708ec24844b189f6165213cc58d124108ee08384b08037006c13c823a8d1f1a3c47d49e7814e1e76078816486031e741804911870224424f2c27f0685196e25c865a879b06b417783cd1abd278e0d983d300e2054a3b4cc21035a1da24f0c2f9121527760b2859101ae25ca4edcc7f19d9275e11989d58cb21bc42f449d3839e2f3a4e8c1971199186e0f4861a939f150409549cd9a8a231a4e4c3db00ed27161a685e29383105c06a833b0925160e28d858292630dcc1bd89448bcb0d4c2f24443926214fc2214931926223322e8c5a7089e17424dec37116ad24862c589208b0b161420b827e937332846bb49b58b221284070897293630d4c15f491186ba0e8a191c91106451e7617a82fb0fcd18c61c286308f23144426f430192160c043e64613889e1e72071c79111c20dd447e40db81b6038c30949a7843613dc4d349af8362090a4d5c2351a6d269e01f81a693471b6c649499f98663434616499d994221724cccc3315c62ea24cacd1711a617f24c8c83711fa26362538c891aed262659c8597175125de0ed8c2c92e3013469f496f92de2404179892e92df0b8c174890a92db011469c496b808a010c15046c792d61b1c4a2496b8b46169c4c4494986920812099c36302651fc6487803f054111b63f8846d08ca25ba3f8c80108c21fc249ac525126a31924a0c1cd160524d6232858b15c124c62a289808cdf13ac2fb43fb8cde1b520f8c1f107f5245e30c85768bbf34042ef4915897217f2487c2a1115a06922b3c4f70a9115862b0856709bd1d063a0824891ff11944c148f1882e124a14bc1ab052d1dee3bd877f0049231636d8c64915b0a8427d82a490d70d5c102881b9a0217923efc2a3068606540f382028fb30d5c632479b8a4615f23c8c37106f22512218c5a70826113c08684308f1b07645e3478395f22b9c0ec8afc8d23143434847138e262e6c4358b0a8e271c4c0e781db17051da64698bce8e83159c21482428e670bfc18187e68e5f168c2e845e986e217a238acb0f179e07045d0471395d2070c57b470b85de0c0c3ec468d8a1e1a342db47079112156c41b46dd83ba07840e38bd28daf168c61246d18ad20932363c5a1128114762b48d210a3a0fe235fcb03161e072459546b784e60b4a352c6db18de039a34cc47b08fe1042349c065023d1a4628785fc8c7318e4581468f835a250a2fbc52d19be143c2fb468d898e14b2149c2930685145628a8d090b6d1a0e334804080b3067402c468191a6345c2fb467580ce10a2104c071041118e657a81c3165518d61a685e08c6316cc2fe434b86960d2441145e98b4617a2100c5bb040109061b08241054115962b28cca8c4b06b4312462f8b3a360a316c59d1a4118965e18b3f17f118862ed81ef0685182e2a081e90405182625d85fa8b93056c13a8c82854f066c07a82a68b8b162c2328b2c8b7706541504231864208c22ccc2eb10ad161e2c982a28af301c40db45738b260a92284c0ef01ee0092281c30105d6) (ReplayFast.packedGroup 6 0x1d402880c9005601d40288057007e01a404183b5067e123c19a833b091606340628409017e0924045868b004a036c24b827501aa0b6c0a28cbd0ae1036e19f832d0342069c27b8220810b051c69180d480af015c1e78aa680eb01d402b802b197a2a9a03ac02b07e632f42ec85d7154601d42da8ab480eb171c2e08a8d0f222ac2028c02b197a26b2015c3b50bb617640c6805109be0f740c685d90bb60ed402884df0a2e13fc2428481091e0d042c1878300560fb41f884e1075601d44d089c7137e102c4c9822f010a061c2b68567137614dc2ae86bd0d6a15fc4e181cd0f2226a2042c1c9134901d60c683b50f060cfc19d848b007e069403a81471a4603540128771015d01d60648a7d0392299202dcd2302a20a92028c02b07da0fc427d84f709c20eac205805b00a201cc03a8069133626844d989bb1386264c2828409137e14dc117808511be271a042c1870afe0adc260864b035d016e261840b09f613dc27083ab065a12041ef8409045a00fc0248045033e26cc4dd89c3132626fc4cb816d131e32ec21b85010a6e107c1ff80851336271c43a89190ef2016c2bf80db098108b626183df081613ec27b822d1366270c21b85c1138d08b61da833f091e0cb40c680c5010603240458221004a09d40d0402b80ae0cfc1968335005626dc15684f7159a102405f80c501922b4450089df150232e411081fd0ade08b444c42ad80ae00ac4db8069007e0ed40c68783034e29a40c382810106049c1d5833f091e0cec24580bf018a28044ef808b00ba009424b80cd01aa286c0038147083a2b1a02bc18d09e216fa015c3ef158e0b4c015840b140205bc51a402b91be2b643c88ad50afe13941d58073197610e465386c909fe102c5348ad11402061c02b822f05ae0ab40d786470c921ad43198537159a00ac69989de85af052409042d395320b4c65d851f039629a2169ca990bb20cd419d82d705a612fc2ec85d70a3610ba16bcd1b05ae043a3c1c5db0bb20ed43c148df8bb2175c2dac51b086e16d23c8c5d9053612c22dfc5db0bb20ed43c845678bb6159a2b6c5db0ada26ec2b3c2130acd10be21b85be84570adc217822a89fb2adc1f289ca845708ac46f43cf89fa0f3a353c02d0d4e05ec0ba88648ae30cfc19a824506760b5455a8a5d151a29d455682b10ae208ac47145c38b860f8c1f38aa28b872aec1f68a9e897f2b642e184bf15a9139e1af8164878f139c1e3441b853625b2067c0cf000d0846108841a931327444924921919215144bd46898d122bc458981bf15fd1a2634481d703962e2a344cba503822f521e3c689078d245e29282ef0ba924061858c9b115b0e941c085fe8c6b1b3c31a43fd88ba162c25284130956365c35486ab0d3631c421085dd07fa11e2448c6190d5d21ce130838c90db0b841c6483f86f621723b4cd450b2220fa21fc76907e20fac5ff4431896610c2071c37301c507c624d843e816f02dc0f8433d867a001429e832b044121ae12c8d9890bf0d94439443d80e610f237ac17902fa1bd202cc4ed00b117861ab85e086a305fc1a847f39b0e2062335c17f0cd50d9e0cd836684eb03b413a4483896e11020b9c48302e51e0e28f84de8ed3300c1f28c068097012c1e546dd8d1e2c6436e8b248e232c2c58383e316111c1e26183de8dff063437f468f8d1e30ec1f28c468dff064410e46eb8d1e2c6436ec3e3163d1a3e1f583f11869161e29e800484eb105c13a44878d1e161a22fcd11090d115627684f10545011e02383ca809b01343f1845512ad013622f844d0fc9012e026804a8d6f168c42a404786c603dc02381648d1f1b7434781c903be2be2347c6dd15fa0714588468184e60e14169427584ea21b2335c1790e2119460bf817910bd00b60bf817d0059125e01e849701050d9e07a804e827711ac229813a852b0a541b3461b8bae09cc37545f782aa0a640ab45af8b5e186c2fb81c303b61e0a30dc5af03c607343c145f795d6073c5c245af8b5e17dc0df81d70f0517de5e981c1162116be5d18b8903962bba1eac3d50b5e070c0ed8afa8b5f2bb40e78b8687ab2ebc59281c117c9012e1b0804700960f522c3c58717862f1c0f18af68b0f161c58581cd1609161e0e781cb17f11606229845d12ad01b613a80ed01a901ae035806d0d6d15ce1b18159085b32642168342899f133c26185928abf06340c984dd0996161a1a8c17d0dfd08e6235823880a7119c02942c586e2357a11cc45d0fc505ce244841082070a942c08102827711743ff4103915a15ca080c01500120402071c4b3021a05ca03ec0e3196212ec08185530276249446c825906ee01f4451891d08860d5c6cc82be80fb0e0403e413b81c60e0403e813b01c632c430d80e319620e0409d823906a2131c3408189058a22a4686858d1acd0d4634085f7058b06246b988a88473038c65884bb0206157c1c085f90bae08e40ac835f195a10cc1d0826b058a006c1a1808903e60594005c00b01fd08e6071838100fa0be409d80e309760e042fc85af06a2149418482388c37062444b435193e606244fa413b81c632c41c088fb06a222246568981049e09ac1a989d1119a110c0f482030ca61b8c2c6813a86a3038c65888fb0976040c1bb83810bf216742a9835112861a3c17182711abe19ac32c8355119a01f61ae807c86ab09441aa435181c6))) (q (ReplayFast.packedGroup 6 0x66200cc0510006134400c837f04ca07ac1dc83f88033008c00c8011003e08920b4c37f04ca14d207dc0a5043502166a3816280a3014404280fa817f0c140dc4051817e135c264854906be134400c8011055a01442ff8c4303520e7c60f8cb517e606940de8bbc80a301440b483b50006139c05d869880a30e0421c8159010a014400184d709a2008c00c8011003e03fc3118291085210740f941a98992136c2c984d70a92000c00881a905ae31a46118bc10456319a05fc003076a030406380be873318e40e081db17dd0e3e0f181d915e9074635c838f03a207540de8bd2871f0f8c0df878c8667333c6cb427f8dd2114c6a44085810a09fc1cd8393073203241e3427f8032008c008801f010a09a411280c90992069402884d10a5a008c26d85af06660c24185827f071d02fe34c8ca2810b02fc4f783a506161344264852d0022069426d8595010a16343aa863d0e49107605a8246876f126c6a48062817f0ab400284c909a214bc2ff801109920694028800309ae0ed40118019076e136c00f83810976326c20880bf016a07cc11285af06120e5c4f243f386be32aa028c4d70992153c1568050872b0cfc1f9438f871e0e54134841c888f32846c340e18942104c0708768883f074c0de81d515f90f8e5e181c317f104be25e812f01610ee61848ccc873f0d6c1cf432b97420b665db81c91721021626880190852317c5fb81c3178100a658e80291645015e16c85ec8007083c22580030656037a014c3e31655000e04284bb0052021402b85d709ae13242a484a9055a000a014c08506be05641c080570bae083c26b801f0ad207cc1a1835f0702008c26d847308de0ee401480c711da09fa1dcc02309b632ac64d827e80af0ee4042805707020d9410780a504d60594239814f0871015e1dc80850ad2181c1b2820f09a2132400c8011014a14ac239846f015a336c0b28cb5061e069c02b85ae87730ee413581048773021410783b50772041407d835d070224441ce85ef0be6111a206c2590af50fce003821c810b083c22580df010a0cae08283f307fe107a042c4d709a215ac042832b087d021626884d70ad610340424447829211242374085887e0cb41af8084887f17fc621418784ca061a21cc35f073910be1a682be883f05f40bf8700883b135c00f83a3068609ac0f943ff893212bc0bf84bd11ba1d8c355872b18e202b46a2874887e705fc3b043ed82f21c6a1f3c473019d00a625c83b50772046401443b39782308c0de8bf6833f0c141d040df8f0e0044011801f00321dec26b84c90766037c2c58547033e31041de877487bb128c2c78c8c879f03fc0b2431d863a34f21e3c4d1099200640088d8f073a06dc135852d034a16ba1cfc305073d0a961ad82a48753162c14543a78b42327c0744341973a2e340e38af2866b0d6c18588eb074a0cbc135890e85170d3414542db86a632446a242d78b160b5a152c273060a0a9216bc58d0e9d0b5635584bc8007000c64742d399420152156c2ad0f02151439b42ad8a7e1504398422d83aa06f45f2420f819e02c20c3c37f19e5033e067812f88ce11843c340fb8dea1912067c4d1099214c4107822d000e004400c84d109920ed41d980fb1a82033c61d81c917b9033e097801100320ecc15680bf018a08b400384c909a20ed407d8d41041e020c0d38281024e0ea41f18be516762d0c0c38061038a309c0a283a705322dd46288b53083e033a156c011045a001c00c84c909a20ecc1da80fb1a82083c62381c917c1083e09783b50766083c15680c9180908b626884c9076a08b41698531188d0b4e1da822d175a04bc06481d5180908b609783b3045a083c156c0c918160f8c600422d89a21324298812f002200641d980bf010608b45d781d1184e051436f422d87c62eaa115c1fb126504be1d983b5025e077c107c4d1099214aa0efc68f07d20fcc1f78c36835f0f841f38b1a807300e41e3419f89ae134426484db088e14fc3bf412f8992134409783b3076a1bac2958b24825f132426883b5033e0f84097419f87660ed426884c9162e2c641f3852b1635051e1f68b20825f0fb42958b2081bf132426d859281b709a431140cd86b60e8a042c4a9191d01d60be81790f4d01a621f871080c70d5c2a0849b0bc5017612c8d5680b701241074057829a020a028c03f15c900ae0db82d4800f02c40038cbd005600fc27e402b80562b0c01fc5d70bfd001e003806300ca019c015833f065a03140648051007e0f8c02b812f01be088202bca5d039229d201fc02b000e018c0338065019200642ed848f0bb212140c68057007e28d202bc4850bb6123c2ec818d00ae00fc534405780a20cd419f82430bb61764242833b091606340b78a0113e213c426f850f0a1a0b742248a0904562812028c9fb02de28ba01fc4f109be14342084007807e00ac00383b3099213440d380510b8614bc5638abf07c22a9a028c08309a2032405f832d0bae0cec0a3815100b617fc6628add00a20f8c54881df14f101461d989f702de28b2003c33f091e001c06280bf0115001e01f8083024e00ac19f832d066a0cec245818d004a033404280c9018a02fc06d8281092e03540a281110fe21d0411089e301be001c53e8a95038a2992003c05114c227644fd8a9f142a061c02e83ab083a001a028c3e114ba29d40e28a8c8057) (q (ReplayFast.packedGroup 6 0x2fa40e08b2686a3076c0e18afe83fb07f41a8817b0e0907f61a887668123032426f84d30996063c0c680c10a5e16bc1cd80910c0a175c24b81fd091e09b20fec39303fa09b226fc4d30996063c0c680c90a5e0e6226cc1bf17dd135e6168bdb03862ea2268c3571b0e15143304399873218e45c881cf176d125e0c78191070e1b42247c15906ca3262242c49b120911be62e883e85170bd4145442d91a6345c2fa43dd8936163436786e8879b056c1da833c876702b442f420d800e0832072c0e507b906be1f481ae855f0954157402386fa008a1d1c2b310b10e56196839486570dc41e6401b82b6006a192c3870a39012e315804a856309844e742af86ae182a02cc4eb00b10a56003829484570abc1158191031a093c07d809084570d74127822a81f70d9407d42af849e008439482630e6908ae26c84cb090908a60c7832b044a2f3c0e18c18844b06f40ea8bee83ff125c01041fd864a06440c681fd018e088a0fec4d90996151a0fdc6ff19ea00d208fc177023d074633f8cec832706f40ea8bea825b12842c5844f0c69047e0bf8716804f09c44da4021832604b4013837f06fa0e0419284d3002e008426e85b703a21ce43a1825103f6047c185855e83f7063c0fe830b03fe1c220e8c4dd004e0e041be84d30b6e064c096837f002e00840e8830b023e07ec0c7818d0b46089437c810716be06f45b34225831e09440d686f7020e2d9a0fdc5a303f507fe0d6810716c107ee0c78bcd16de06b408386f883a31374013838106fa134c2db819303a207ea0fec1fd03fe0ac45b441ff856e0abc5e141fd97f60abc5b741fb8b460bbc5fd41d1804e13741c0837d09a616dc0c9818f031a168c1778bd9037a2e9a0c9c12d004e0df4393837d06fe1cf41288325031e005c0c9818d03a207ec15182a90722052c38a41d189a6132c0c7818d03a22e820fdc37d09a60dfc39e825103f6070c0fe8cc5183107f626984cb031e06340e841fb89a6132c0c7818d179e07461c8853103a104b6013837f06fa132c26e818d085a165409687270e8a1cf41288197173904b6013837f070207ec3ab812d0e7107ee26584dd0b2a009c1c0837d09a616dc216837f031a07ec38f873b032e168c5df41fb899613742ca818f035a168c5fa412d8e86063c0c68251035a065c5c140278946009c01ac18f031a00d45408a410386295a01ac18f031a08ac1128a4c804f009c096835b006a134421684cb09ba16540c680c503f504b60138191002e064c0968342806b13040c88193006a0c2c1ad8513068500d626080270996063c0078191002e13740c981fd068600d42ca80b904861c842378a8514de08a450341fd872e132c0c784dd031a165423783b283f707ec0ff81fd173907ee59881fb1669009e268802707460d6c247818f031a11bc38a81fb15ea071c5c843a38746009e0c8819309ae0d0c0c6818f004d135e1cb835b031e13740c681d11a1a06340c7842d068113460028c9909a2135c1cb84d90996063c0c685490d11135e1ad84df0e46135c12f875289bf163424744d7831e063438a448f899613742ca818f031a0d061a0848f1796070458644d189a6132c298800519320d6c260839709a2135c26584dd0b2a1634396852918bd136e5ad8b8689af065c195c18f031a0caa268c35b072e13440a8874b0a521d442338c5289a30d6c1af870f02ea1bf2264cbb303922e32260c18f031a12fe0e884a389a6132c29544978322064c1ae86ff0b0e0d0a048c66b01221c5a247c1d3037a2c0218fc6e30dce194c33f8949063e0e32242c5470dfd10b62c6842c88df1634391442d8b161d32214c1af162d0fe608682e70b4e0dcc63d43ed84a633b2159c2b307da24fc4a183f9015a240c1ffcd45194a365a1fcc93f08ba24ec46e88aa87db1f6c0be8942878b16c42d682d6825f07ac1218c97025e086a159c4af12850836106821706850abe15982af17990ac65b782b116c1000e00183c487cf000c21643e3800615ca1e3c0030a110ee60018560876b000c3b840bd800602f21cfc00319f50b5e00184de804b000c01242ad88260a462508768850b31e465080e88493092444f853f114909262a28541123d057606789f5104500fe01f815c844b0754112422b8392001c0ea8a3c844b06f4534420f87d602c20aec00714a614cc56e81d51512001c529853301922b740ed89ca80d7000c1c181eb04e632142e4815d067a25ac012806b135d06961c0891483330cdc19482a081bf037c27181771045060600180a10d7504be00184f7050900be328802f10ed041641185431111037e0bc817f1031033e0bc817d0f2501461838c5680230d1c6be4003800605fc06f40038006041406f800300221d843af80cf08960ffa00cc1eb04ce0922008c0df07ce000c3af81810e05000e097805104d60d741c0839d01be000c26884c90022069400c822b1936198c1f681a70a5a09643898151041d04be00180df095e04ba001c051000605a400c81a4825f069406f822b07da0a4409786a918de06640bc871c825f037c112812e834b037c37a805104d6135c26480a509ce151c0d28d3c8457014426b84c904550a4602880df09ae13240be86630df608ae052854700a209ac26480111a7a087c18581a6844b126c06f41a98a8e087a0d2c05b043d02fe1be80be80470c14660401f895a) (ReplayFast.packedGroup 6 0x16cc282839f0aa61264005853f06be1264105854f0f95002e2a9837706be05643e783530dd2163436d86e10caa197c30b856700361ee40f4867104de0d0c044853b03e6002c27345678f9e09ac052843909ce200c28382df01ae11740f3828d0baa07540e182328ac31b8c2aec61904b2190228bc51700ea14fc2ae815d0abf09546c580628abb05e429f8799070212e413581a504b214940d68475979211d45e345178a0a154c24c817900ea14fc28b815d04d6188c3cb854f86a6096463a454986be09ac052843909ce0a6417281ff88e607fa1aac54504a22f545f9839b179107e61b88354810b02142a481f902fa1efa2a4c08502fa1ff229bc35707990d560d6835483f305f404281790f3e08e43fd801f0dda31c403187b104d6029427387f51a8a1f2418e86230a7a07e43e9408582fa021411c852b82f21e541af852b04161f02295c17d0f8902160be8085102208e4295835f04162012042c499095a021400f86f30cf2099425e408582fa12b404285358f7214c646e8467016102160be82390a56126413588030bfe32b422e808506fa1f6a295c17d0a5605e43d387ed0de619e429584ad1b2e1e82297c45b090914ae0bc87a88a53119c25e450786be029407d850709cd142665e8028873f0e041cf446b8a3215e21e3c07700690e7e28483050372158c2bc426588d6119c3f7408b873e022a0b4c26502d10de60ad89c083fb0b7c0fe429f801a0f1a149c29f052508a61be822881c311440704295999a07ac1bf8265067a0d7414a431f86920c7a02ec37900b901ae1b0806a8783162c43043bf8a7e271213dc3c1077e09ea28fcd87114d14760d68bd4847305fc11c451b85c209c44ee43ed86920fb21dac34d0769145e1ab825519a508e60be87e1005a077625782390fc623743d68365038b082c3f440f786c603dc0b24085895a02120c6c18d17fa2f6c0e38b14831b06340ee81c48a270df40cf450d8972336c21640fd997a03f410e450b83c2071c5f744f3871e2caa154c4f305510f6628583d8852b0a5410d45098b66008a06ac33701aa0e7a282c4b90c611406374882883ff07fc5cc8bc50386302a26ccbcf1832070c5d044d789ae13640e681d91721136626c8bb689ff130c68e409f891a027a069c15b01a513f631b821e841332bc44e88d30366345c10441c5838a2c0a27dc22109ee086a04fc48b0b0a0d0a045c017013e022a27cc6c50bc913c622e895c87930aac66e404b879213e402544ef82b623c2212c45d11cd10562c5891883fb10540fe44018b161092149c007052500a60fd802880a3046402840a7822e100204fc09f014d13b62d1832a858b0bbc16244eb835a0ae20d2c8d31a2e069223bc5530b3a069223ac69119e9100608980168417117424c858b0a7e339c37086e30dca1a7434b8679097a11dc23a84011b3e082a272c2590649138e199801e89c30be469242e58436087c2758628804f0b9401341d383a62e4226ec13b11fe201a26dc58f0ba9029e053801689a711c460844cb92c6168c496416983d605a2260c6830ddd0b1e1a98523058d12fe1b289e68947340435143258a4a35ba0b4c569064a05a213dc27b0391123e35b888688c3149417c85d4882b078c4a043f18a7e150446043eb81e2029c27341c983921a5213dc1c90c21083613882c4825f325c10d812f04f6083201ccbd30d2214b427584ed09de13c45ea8bd717a22e1429f858d0b1600e2145c58d05150f8e17a82da879b31946508162878f047c3ce43b9870a16cc1dc42778c2a321a115c41504ed07261158785039211843b943b989760ee20b6c365014a05b21e2c3db090508ae0e4845d04550b56079827511da047c08b807f02a908ae0e484670edd0726115849b095e072416a43b98c0e17e2115c78f045612843c2422b8f0a08ac2c5869d0dc2177429f877c876b361c12989da8763044408a811e875706b4020422b87560ec411543af87960f24004870685af09cc183818a856f11e4462422d8a7e1c32115c58b09421082114c35b19f107fe11684da83fb30b459581cb17dd07ee0fd8c3f07ca312a0fdc3f107d630e20e4c3af076219da0c8c34910e5063e24d8c8902c5063658781cb179d003e00783cc8303003c1e2406b801e01aa08fc00f0301000e0078002817b003c1e34091801e0ee201ac00f0769009600780bc8043003c16b4017804a003e0078017004207f200ecb6103862daa00bc0910981003e048818f031a12fc251818d031e02440e484e10e2605140a881fb060e003c3bb8529181611843c4400f831e024411484e1006a134c0078191002e137400e8525178e302c5b581ff056e305c2db85f107c6047a0ffc75b08c21d720e4c0210ed6072412f822a839300840fd8307039208a43ac876b0a4a07fc39f83870122063c0c882450bde06343898bc7182e051415b8b6a83ff02440c78ce883931d6404884d3031e13743b685b70b4607240ff8c1703862f320ffc1c9031e06f40ea8bec839302440c7818d173e2ed40e48b8e83f7008424784e10456097c3b540218122134c010835d03f607fa247c4cb09a614c427184cb09ba16542478091031e06345ce8bcb038630520ffc22901220e440ff44e38712181c11444e184ba08aa0e9c1d31605137e0e38af4845302442518228892f181c60f448f8b1a1d1a1a8c8f306a2))))) (q (q (q (ReplayFast.packedGroup 6 0x260447a825b026a1254145405792a60db44c0834d1186110c130802f020a24e402b891d18fa0ba424a8d60820b254c4c088c304c200bc1b6812b123a02de183813280af098417082db12f1004600880b712ca04bc08282bf0db631bc29f84a5096a015c4f4855311d202d408880190706059a088c0b70022259409785e70a7e180c459854d04be307c0888447018e2d02088c4a50a7e041415f86e3096a27a402b85590aaa1b6c63780e9116623a405a8b4b02de2dfc0af81830c8604440b3cd77125d044629f876502320ec44af88ed0b522564485894b039216440cb8527077a13a2082c35306b20d5c4858865015a22ca05bc011025e094c05b810503d6099c1d984cc820b110c16988cc816f179c30180b703d6099c1d984a50a7e0efc00286e70cfe140c131836115120e7c29540b78bce180c2a68443020a098c60f836f069a12941df80571ac21b6c2a98c6f01d2167414182df12de06c44d58383016a2d2c126816f16fe0ec408c8111059e02dc21e80170d3203c40b34283818e23b2129c011025e0a0c47d8253099a0dbc1b28025097e02940b280eb015e005c05980cb049e0d22129c44304a62332141c4b5071a0bcc0bb828285e712d41b78135015a1254131834d0a7e27a46b082f311b10f8e0598016871b179c301854d088613b21a5c3b102a50a0e41b834d13d1041617f834b04c60dbc1c6867d0c3205dc0828282876b00d4065428384c61e6c4374011802204bc14189671afe0ed44b288e9125e06b425d86070a4a10b42998bee876b0e144b28d7f11d2096429f86070a4a18242a985770d8631c438689b110ca02b4485436b8b4e0bbc08684310cda0eaa141c9670a9a02a445988e912ca09542a1860704da307a0e8c69d01ca2562008c12f050600440e8853f131507466bf853f03a2250c252851a83a3074447d4349815a26141f1892483a3095c1a6834905fe074436a4011876a004413381eb07661392008c34d13160afc373867f11fa0dac27280ad0022249a1dac3b5094a27143708617094a0d244a1851b899a0d9405680a5130a146c49243498c0e133466d8987026a02b4091898506922492295c34d06da35840bb85988a070db40bb8011108d0ed6131836d05fe0d342528d60869316743094283825e110c141898b069a129415f86e70cfe233c130834d06da05dc6b0801111160b7c174892702662512141c0a905050b4e1b684a506922714373867f05a50a0e28188cd11f6110c097825383d2094c1b584a506920ed44e284d102ee1b6c37188890ce2194c141884f0a562492281c0a90a0514c603f8016826709cc099450388861534281452b811a23b2281c60709db09b41318c1e89cb05dc445446b816627220dcc385198206e423585fc899b05dc444422b86920b4a076c0ed01ea005a0f6c181045502be0f680ae888f22cc0478864885f14cc01442b18ab60ac2200c41308010ade20982b686ab111c42e42c58a8a0b146c342d384ba35ea164c6a51b0d0b1616486e284630bbc0d683ab058a05bc11842a185a635da0c8c12116e104be09781910ff20a8414a87a5101a35fc05a880f19ae154c2f686ed18e208b2150c2a10f850ac637886590dde19a427642a1901a1fe4252853f1002162c27241918f6e1fe41ab880d0a86369415f412f8d4e0a840c8826706ca029464b8355099a14e405a812f0a550a863e187e7069a203412d87f9085e1b9c33f873319d906463f3880d0ff21edc150880f06de10bc373867f0e660642150c0a90ff21a9c3e187e70f6e0d2440682a1101e12d44f442a18f861edc40687e703d20dac1a48261085e181c15884a509a20ed436d86e10ce21f340ca82df0a061a74137836305420a8c66d880101ae1624646880689fb099c64b44298dba077c214432b84b20caa154c4fd066e0aa2217c80d085e1f9a0fccd4b03f10f762d383dc852f0e142fe829705b9067e1ad819e8a2f0d7c62141ff86e207fa27dc3fd10c113ae135843883ff0bb427541f39b461aba005c1dd001605f40bf87e0801707740be800b095e07cc3fd829503fd07ce0f981dd80160774054800b095e05f427d829506be145c00d826511b9145e00582950a6913ee0ee84af0a2e14c40ae41dd82fa13ec0ee802c8a57091c33a80ca83bb05fc0ee44fb80160dfc0be826909f605e43d385ff188630bc1ad815d03121e5a28bcd7f001513ee2ff8cac873f0e0c67c435586ca02941338c970a8e0d0e1b281eb014a13ea07fc1eb01f5034e06980fe852712bc25e412f870605641b281eb014a099c0978018806300c414980fa852b09a40f585070473029414a40858a863682005c00b02fa1fec257808503ff1ec403186e50cf2365c3fa4085847202140ff849b00161fec1c0826b014a10e427387f505be035c2c5845d06861f4c62683550f910d0e31183430f910d560d285488687149457086e883ff002c0f9c17d02f21e7a00dc20b0f65002e11c800b02fa14aa005c239010a05f428b83810016006c0d2835f03e615340ff853f0416157c3d941ff8fb61ee417781ad06a907ce1af826b014a10e4273829905ca07cc1058ceb0fa907ce401845d03fd006e11c808502fa145c005837706be126400d820b0f96022629f84990ac21ba200dc7db0f9e0d4c13882e70dd216344b986db01ae19c427381e9014a1ee2005c3810bae) (ReplayFast.packedGroup 6 0x1f8c00583570656162c2374013807201440b180b70c0205fc2a6836f057e16e402f801312b61504458405f8a9a0dec25782bf0b7217ac00986ed18e2078c02f83f112c1058e01c817f095e22d44aa84f111b9014601c817f02f221a406f83570502014400f83c108dd01460bf81790d4e01443768c710fe61942028cd77107e03a4426805110c500e60b1817d05020ecc016819f044a002c09d8471007204842dc8cfd16f204343d587dd06aa1f4a0cfc37f0bfe067a1d9c0f309ce028419a416386b60a040b1843f0059058e14087af003e0bac1ad81790bfe10cc1d98179103e22040b1885287670ecc1bb836b0602267442d43b3904e205c02fc10d00bd0e3e448857c8667100440f430180c60e8a16ac2d50b010bde22e881e85b311741fc42a38b16214a0ebc1d709e62c520ebc1d712ee2ea20ebc1d7071e2eda129c45d116100c61c1826703d60564018422586f60dcc3ee41df89b2077c16c41f3800e0a8a0efc22509b106be24e84990f3d051e36e842903be06bc0a341dd8d7e142c4e98c18838b099c0f58361077500b600f802d062d033e22982f6805b00b40bc817d038a188c127826b03ba1e9c21880ce83bb0d6c011862304d6109c238813b0a9a12ac0ee87b911ba1fea0eec1dd041623743d941dd8f6214942a08c4e838b05f40bc802d084e04840e287a703e21e620e2c35b084e04ec23881dd021a169c5bc8d17035a2d8a016c17f02fa00b43f087e306c607120f8c49b0a4a114c25585a705de1b4c2e941dd8fb61f5410587d2839f0d6c289406782fa05e43d1403982fa019c3da87d70a6e1ffa00fc03906920c5c0be8179039e09ac0ee80ad193622141c08887003e02b41358c9b0702221c2ad862310aa123c12941dd86b620243d187ff04161fda0e7c17902fa0ddc1ad81cf06160774465888501e623b44bf808d085907760be8179039e0c046d38820839f12bc3da87f709ba237205fc20b0ffd019e0be880a80730d2418b842503ba0c2c0bc80391ad605e401c81dd06160efc1bb84af00ce2094446887f02c60e8c08c80bf0b3a0ccc2f5416382c6168c0f8406782f212bc033882709c6207a033c17906ee12bc0e78543110207cc6cb403983ba0c2c1df838109720b5c64d8995049e09ac2a68039104a0fec1d140398972265401c853f03d20ecc2688521032a019a1fdc54507f510b60f4842c886314941d9442d9b0e0d5c2a28206884b0d2418b800b02f212bc212842d10f221ec3f686f30cf2365c43a442d86160efa212c17906160e0425c82d719360efc1358879103a21444ca854d0a820fee0d682ef17a900e640b81ad05de149401c43358bfe0cd21fcc46711710efe13a80f311da026c050811f014e01fc0a943b38c2a018a1d8c0810a610eb60f482550946018a103c6db0dc619c4329826f0b76081a1d5c17d0fed0e360be880886930c5c0bf834912c205e4433860707190d261a4817910c60d8c4ab820b12a10d26303838d0692181c1c684af093600bc29f84bd0aba1aba1c6c00b06df09d447680a1023e0f2c03f80b10a660f6c014434982f2080a195c17d0fc90c5e175817f11a205e441488d511b6235c1af820a85fb116c1db42f38762060a175c2eb05e60d6c0bc82fd046609ac056882b19360e0441c8d770dde185c177883308ba162c39742fd82f20c5c44a881305fa226218bc179095e126c1ab8301166620ca180c30b01e6139c05083350bfe0e04063843885fb0d6c105889285e70bac0bf84af02f220b4056842511ca237444742eb85d605f43dd42eb85d605f43e2817905e61e5217bcd47107d0bce1ad87c104161efa175c17f02fa1ef2174c5a705de0eac1fd85d285b7100443f42bf8b42132a0e7c255039d080e22e886083c7147c49541db85e21cba0ecccf118c9073617581cc839f12b42ad85430d8107362d3812c80bf16ac07386a100bd010e021803d0195070e1fc83fb0ba107061af8596837f206c10141b78bfe01f20d1c5df040506860d08af31766073c5c64125801a002409241a18342070c0ed8b0083432fac0e08b2880230324008406780ce06840ec81bf17d106865d881cd1715019e6158ba503862f52008c53300ce004413584430a9a09a409981a30342130c00481b703970b6c0e581cd03c62bfa0e5cbe903962c9a099c133057e075c0ec8b26857f2c4c0ed8c2a82672e945d881e315e1019e09980118022049c03382bf0c0e0c5c61882e90a7e05ec4a942e982f6259216dcc2b1626073c5ea42d388c6115c4c142cf83d21342109c1650951019e0338011024e0c5a033c54d04ce084c00884ff024e019a15fc2f705fa242a033c607060233d45d48c2d09ae076c0db806716290ac613c8c328517028c1d642838506095e131825711f50a0e474825912c904460938110812302d4048824684a71bc432c86ef0cd20caa126c5e904b20ac2119c26b195507c637886590dde19a41b98251046107265e78d171849059e29282f902cd008e182827308aa14b410a850f004506c623284da83071fc40a9416797f213145c94133873601f2095c31b0c3d044622c84dc81270e1432a869f046606ac340862f198101462ce805080af189c0494011825e004402b410584ce07ac1d9405780ae04140f58267076600ba082c105123a02b4017410592a6260447a825b06da04140f8828a820b)) (q (ReplayFast.packedGroup 6 0x22610587ca810b0d4c01c817d013a12bc005813b0b1a360202bc0510072002c0be805702c6019c404807986be02fa02bc5ff007205f404e805100ae145c0168103019e1f42031c2390025015e0bc817d022a033c3d4405180ae02a401c817d02fe1f840d786a7095e00b43e380510f5a114c46e405782fa00e40bf87e1035e06fc3f54051807202941b281650fc6035c028403982f200e4031826b06ba01e401c806301fe015c1d1826b093602141c08c9b109231dc3728679095e14a443840858bfe22341d2818f0616212202bc06300720d74135805700f30094052816507d6017606580eb012e0f8a02bc1690072018c07f805d027a015c044882a80af04f424c805d04e20b9c03c805d027a1264140816900c614042c680570a7e063c37086e3106a20e430b8619010a20ba09ec03900c603fc428813d00ba09c4173849b00f3163463b89730db61b8406b86650c9e185c1b882590a4a06b448b81e50572112c03c8d14827b05a4418405d82d200e403180ff04d60c5c09e84af00ba0e0464d883b0a7e096429281f1035a21140d284b908e901762ff83a5061614fc02e413d82d20c5c01c806304d604f41c08c9b108104f607f813c8363269c110405d80ba212a0b4c03900c603fc1ae8169087d04f6428824d10f5018e01c8063004a12fc05280ad06ca0594075817f027a12bc0d8895b1a8a1b9433c8cd5129906c601c8025097e0294056836502ca03ac09e81b10072025c00b80b30196093c16380b0836312bc4a7852f128d04f601c8907121a2424257853f012e005c05980cb049e02c466a8527071d018e0bf81b1105a0714257865110ce04f424c806310c6080c25e81c30d5e141430c85530819070e0e2817f109a0b9c3288867036220b403188630502070a031c4af0932114c25e86ad0c2e018c23041c582fe194441e81b109f60d220e1c30f041206b4292853317a506c60d8813c83830d346b8413d8ca205fc43384af027a126410184bd0d5631c44d8413d82fe19440e088630072025c41e834906c204f413a826703d6005c03f83db016203f4302842e838321a40dfc499019d06c66bf8038803f16ac00f41af80160caa0cfc2fb0361008e1ad8022830712846bc417184d6141a043c347010d058e00583aa82bb11a41694147898e07b20a0c26508d904f605181c4822b05f40d740ff86ba08ca073c267068502be13380fe813b126c0974099862e2362016c2810059025e04e80ae800302640008096810b119c0b84053828e02c201cc08500a612bc01c88a11192126c45f89b10dca19e416c84bc80a712bc1ff80e700a60d7c0428039114a082c44f40e7810a039c08a8179010a0bdc2c784e11a8904560bc882481cf00e40bc881481bf05046c740cf895e033a042c08500a600e406f85510a9a07046d3845d1246248407340df81be04540bc813c82830ca40a0411588ba021206fc0850072117408a408580a6037c0ae808502be060c63b86e10cbe058a0c1c357093600e412485e30dca19e414941718a46173423b8574810b014c0ae80df0072021463b86e10cbe05e40b1c58d06ae065c17c818901260a1c1d1826f0612062a042c11506ae319437181790c322124042884082bb014c01c815d06be17fc21981c1095e058c2ff8533032e1c645db416380720d5c1db892912460f34481415d807215442ff854d02ba16342578c6702f215141db887882bb153425785ff0072154412488dd082a319a0a0c0b5183904560bc884281cf16340cb8bb881bf0454073803901be246c0c4897e81bf00e40a080df031225ea06fc05301be05741f9830900a2035c27380c3069505760c482b2828312bc1db891e81cf05e4073413d831221fa073c03901ce04f40c48884827b00e408180e782f22102029c17f00a6094c45884af0072121444d405382fe039c0298115895e2372073c17f0072039c0584103893612bc13f40e7920e31dc3728679095e126c29440df8b1e0b9c0e14093869e065c6cd408786d221b203ac2f9050d018e2c7886080bf0e1416e405788a60b9c1ee4051889a0ab2026c10d05d100e624d8012806702d4065401f8982039a00dc1f30fbd004e257817d02fe006c00987ad00161f8402688dc8027007c00d817f095e00cc028817f0036007c25780330072004a019c44b05a9004e0bf8013003622bc1fe803280a322c446e894e80730d5c4b44033850202a41a4401f8036004c00f80de80571b3c2f0401f82f205fc140860710ce150403186e30c32097c29285770aa602a4304801f070a07c4426401b82fa0a041ad802b005a00cc13480db0a9a002c09d84710242006c01c87db0ff60e342a2810d16ed00e62a0825f1819006e3d8801b0f7100ce0ae8da700e900ae0098381193600ac07980c709cd00ae0bc84af00560a043d7801f10fe114c1db881e80570a043d782eb06ee007c00983811936093c1858179095e1134019802b01ae00e41ab805103b20b6a028c1e90826113417e8063075a237436d86e10dc611e4049869d0ca6021c2ab8423055e05c4342813c807311340bc84af06661a6c3558d96806711341bb8179095e00e41ab81e906d60a8c1d18301056e15041d688dd10d6021c0df8557028200cc02b4039902e07c4412402b84e61ebc185835b03060a940818115099e00aa009c03902fe05f400987ad0fd6) (q (ReplayFast.packedGroup 6 0x660038097014e028c00c801101ea0a9c0cd80370481006604b8007014e02040518119002e0064019c60706660452012c4ff19e9005e135835d000e22b41ce401583f206b4174400f897e0094052836500ba0592003c007001e005401a80331a4e013c07f805711a6005a01acd7f020a17fc02b816304fe0b1c15883a703c500ce00a800f000e00d4027803306ba01fc040814502a2011405c81b10e3214cc0f781a90986154413c816907960f7c06781be808b1c64299855104f22dec0b78b44806b07ac05a818704860e0c1874033802a003c0038533009e03fc02b80350bfe12ec0198045097e069a022c2df0e3200cc02d81a7008a049406581550156103c2258cc30b3a174c3668c7100a6063c0f6822d05d5014e36586cd0c7e31c407182d505a608b415f404f8c0e0a0c04e40358a660054007800701fe015c1eb85ff072212ec2fe8719006625c427b80b1006a10240344035806a2bf4593804f04b206b40f6404f840614fc1124035838e2f7c1f2840917c500ce38c8713083e2e240e38aee802f17fc25d8cc2802b003c1858607002a005c29981dc802f0054185800f0c0e025c1d881450a661c6403681df183210640ce8091050500561858307001e001c04b8d1b002a0ec40a283d30cea01b405a851902e500562998607002a35fc03385b918c22cbc0f08c24802b181c14187191831003e008826704d60c1c303800f02a2005468d81b3036a002429984c307a2087200ac26b002202b4007814f04ce0052007c26b00220c1c0568267001e050c6d880158c0e093c06380c10a661c6459e8b5517de2d1c0b0827f027a094c106834d045e334a007c26b0022181c1b080c90bee05542998719007e00545958adb01f233440fd80b0800f025c00381450292044c00b8221001e32f4042400f828a044c08b8143001d00661b0828b03361a1c1b34017812e001c053814502320044133826b0336082430380158a660e62003c097018a001c008826704d60c1c1048607001a055423580ec801b02b4254804b0a661c6401f8adb016208dc0144007818a12dc0068155000e0f6c201840b0442022c254803f09dd001e062800d02aa001c25b8441082e334400a8017043e02ec1e3401789fe33d40294015896e110420b8445059a005401a80330375005622282cd096e110423e8135091a122c2448155016604041258361192a08fc469400d800e031404b814f001a088400780b300ee00241e58015002e15442998018802f0c1c31d81eb0411005600483cb09fe33d401b80ea801f00d400b821f0c56013a006c15b001a005413a8417169e052c1e5855101aa0cec27f8cf501f612a411b8018800f031425b8007038600540078219042e032c203860d09de053c10941c3818a070c110c3db08160ed20e1c533197a031404b81c3001e005c01b819b0031070e05980cb083603ae00c830b04ad006638c8279187a31242a58b28801f32f40628097001e00d400b80cb051602d420585330aa2070a007c00f072a12dc20b8019029e03ac25484830806124a00cc41704ea00340078cbd072a031425b8b4f01aa0554193832f04fa088429980bb014a12c42548379046e101400c81c284af181c10ec0290161070e13c871902d230f46248b2907ca06fa0a5c417169e0354193821c818b025c03f83b1029609d400880c482d31c6413c8c14829b009425480970762105c04080a7018a0534241840309de0cb419f8169072903160628417010201fc5a780d5064e06c20dfc1bf04b2070a0d4c1a70351002e00582568507002c141401180160042097c00b025d0d2e00584468693002c4c4423b801608ea13cc00b04f10d1e00589308687002c2214333801625ba195c00b0e150ca60058732862f002c44b430180161f0a17ec00b0f150bde00588e085d7002c49c42e9801624ba171c00b12f10b76005880085b7002c49e42d9801623da16ac00b11050b4e005897c858f002c4af42bf8016261a15cc00b12a50ade00589648567002c45142b18016242a157c00b10190ab600587a4854b002c45442a38016230a149c00b11650a4600588cc850f002c46342858016208a13fc00b10c90996005888a84a7002c43b424d8016211a119c00b10f9089600588f4841b002c41b420b801623e2101c00b11f507e600588e883e7002c4c041f1801626120f6c00b1285078e005896683b3002c4c541d1801623f20e2c00b119d070e0058974837f002c47741b7801624920d7c5cb0b8e0a120c7c00b10ad05fe0048015079d05f62d8856482f3002c0b1886512be002c4858c9303a21b8201cc1e9007105a606289a682c7058c303800b0022098c04e416382ee04f600588888277002c4e688a2822b002c2a882b08207002c17f89e081e3002c4a582f51225033e6248c3d07c2314205fc00b036d022e07880eb0115027600584908113149415940858a66014a015c62d005501f625984a1056d01e6005895880cf002c36340638826113c1484057801601f2028c36509f900e664989bd0db500b60fc82e30419004e0f4860e801700e4005817d0026058c404805100f2019a009c05102fa00e4016801306be021403180570f91018e01c817d013a018c028405781121f3a009c02d02f2015c01c817d013a12bc13f87971afe004a016c17900a200e40be802d010a1f243e7879706be) (ReplayFast.packedGroup 6 0x4f41ac8025193606dc1388c930b1a1b8432f8074809f00ac0db401783b2005c15f800b03da003414882c903e5005e00581ed03b2005c01783bf036e26e4015cd4503e1005e00b80051ad1005e00b800d05220d5c0f4800b03da07cc1a18d870dc61b6c32989bd040a06dc04783bf0279005e00682510521002e015813d0016005c1be8175055e013c0db8011073a35a4193818b19260afc370869d01ca07c2027c02b027a05d4157801700fa080c253800b06fa009414881e906ae09cc031835b0c4617fc12782d7057e07c4631858b0dc21b8c34e8653191a035c0b082008057002c00b837d004a01f41af8439068615341d08011009e00ac157401780160adc303802f02f605dc1578069002e0afc0db8cdb05ea01da031c00b039e005c017403b80da0ada005c063056e00ec301807f055e0c1c0178011013a002c12e8105052101fe031817b056d018e01d830506120abc1be80110bfe05d4656813c8077018c15b8309055e0c140db82df00fa004410183530b1a0ddc0ba813d03e6129404586e902e2029409a86db0dc2079c19b84e708f607c432a865f0c2e035c21580e1033e0a342ce82bf032a075401d829680c70e2403f817b055e181c66d8063057d01fe183817b055d00ae0af807f0055022e148834904a20b3a03ec07d01b602fa03ec26901460e94051808b185e09a406d82cd00fa34ec29981de8147022c13485ef01460b3420e40a3811609a42f780de80770d7c18482cb0236047408f81650aa209e4068803b068101f60ee84c500fa1c540de84de8117022c051830902ea04ba051c0a30a2e036c0258c2f0509028e69085fe80eb0d2403a40a1832e097c0b3408b84d234846b44085801e09b201ec03d05b1009e01381f080fb074c5e740778c020452023c361008e087a039c361001e0a2c0cd80478552086a012cc9d001f003c0068472801f0324006812f00fa00440458025053209ac007402584d60094007c533001e181c38c8c2c804b02940458097002202f4059813508fe11ec23e8361001a099c1358047078a01cc012868b1a4e104446986070245009603b8409010a0cc41118025016205741ea40858c0e17ea039c6030a66050438c8c52808f022c04b8011017a011c0398084811700441b08d5d00fb003413586a680b307cc47680f3015a02341a1829103d2361c1ab8206806f049c0ba817b00fa028409e82bf056e145c0e781f104060e8c0d6810705da028c232858b00b207641c08db90972265404580a70d1a2d64064803705360d0c1a840a7870226542fc8b6508762f9a051c3a504d615341a18db2814305ec15b807d02ea00aa048c46500b10206261845e80570afc2ff84b900560c142d980db037100ae2ff8303027a07c42c5846503e612941ad81270746041c040839b01160a54015829081170d6c10181a5035a022c05284e701de0a7414c8b6505ca1a4c0d0408b86860a442a68251179102061c08d8f09d6080c0d283430a9a147203ec17b02ea01f415b807f83e211440848427024e11c42ff8381060601fc1a1854d16ee30a4182812080ff04f411c84eb04060c141b583a280fb07c40bd82b702ea0d6c0e78c4307460dac101406d80da01f40bb817b0f4d01f6093817700d101b60af817b00d101ae0ea8bb880d30db41c4813d055e181c03188ed015a07cc046829106aa0b140ec8cb10405018e1a683890c0e0bf40db82f50b1a07c408a85510826113c031812d0942015406e807d18b2167c2d286e102921a740f98b8108420fdc1fa810b04f5019e131825f0525016e02d829304b60c5a02ec5ff0199016e12a826103f1016617885a306ea162c0ed85c502561b2a002c2690009014e06b8182809704f40c4824c804733fc074401b886a24dc2628d3b03950016011820d040609ac18b8541049e321c371861905a2080c011820d04d60c5c0298c870dc6194c37086170d3a0e4c02584a70a8200141ab801106b6093c2ff805905ee09cc282861b0036082c0f38589034606540cc80d7191a0b6202cc52505de343c2ce85cf00af162c16c40538096008c106820304d60c5c008835b039e0e8417b838103a226e4643404b80460834008830b02ea0c02011c26b062e0d5c10185410022153416c804f0602008c16f893480470044101826b062e15042a6804f06020d6c063816501ee03bc01182f705da041c5b986931b62012a011c01106b6031c0b58481040609ac18b85410a9a0894002824f0452079c26881950192008c099404f84d623b418580f3016e030c05089e300971a246a781ca808b0e7c09283e6807f2b842ee403d85ee009c04c403b807a00ec2734035889e0b72014c1e90645005e13988ed01e602b41b182f2801f049c194400d802e003401f800f02f20d8401f8035001a005c003804b03d635fc07e8603031a02c408780450051012e01f800f006a005c00382830cae012c0278533090d013e3458069008b016410a403f802e181c1338035000e14cc38c8c2d016207f40eb868b0a1100d600b80070c0e14cc38c803f019230b40818c1905060e2c03582ef05d100be09e801982ee0ada006c097096e00341d8827500220532006c035001e001c00c815319a2005c303800d04f2154404e8115188a0e2c078802f077a01e2006c0070032055c00b800c806b001c00c8157002e0044006c6070019)))) (q (q (ReplayFast.packedGroup 6 0x3c029800117fa098c0254001801e0c3400080b5015e039c01c82991a5e05b401e8698800302940af809703ea0cac007828300a22cdc2138209179e005402680010c4e33940098c0907b600ac05e807301062c3a029c0350d4d0146007823b0321013625281c1000d012e17481e3020e024403c4035801a005e00786030032005a016c0190139008e08c80d08037044401a84dc8033019c003401380c20f62008c01102ee0012008c00f070a00446bf8293000e181c2a0825f0c7a19bc60f40118d4e07e415c8377001a0044149400b82ea00160028285001a004a002c00504fe0974007800b03ea180c00bc54d0686307a009c0050d4d002e002800b01520832005c00504fe0bfc002827f07da19ec6388058800b003c003800b049a00640c782e7000a0834029804b00260c4a005c005041a002c003838104b2006400b8c9b055a063c1b880550036193432a8665005a07fc2ce832109760ce200dc01900160e0464d82ad00aa0d6c0038525000a083412c8017073a0b7c0f2813f026e01340d28b6107922d32005c019031e0bbc0054013801a0a12005c019031e002c18d8265096a2eec3768c7118ca08ca005c265096a00640c78005041a0dc40058bbb0dda1bbc33482bd00aa0ab4006828500a2004a002c019031e001412682710046018c37086170cbe0b9c2c68289000e006c156813908c1006e03186e10cbe00640c78005049a00340498284800b089c002837f19360ab4011801b000d008e113800506fe00640c7831906360d14028839d001a0b7c15680551afe008c132406380b20a146178d7f0bfd006600780630032001c1a9801b805208ca00cc2ad000e00341428541001a0a14184800f00fa0b0c00d80190499018e311824c80b31f641194055820e063a029c52504b21892020c1eb07063214069401984be065c00c403d8816346c20482468047002c0114027804e026200cc0191732014c57480d9007a01045cd8b97172a14442cd405380322e640298b9702520152029c05300ab14cc5cd405380322e6427a8b951a6a025200cc47300a62ba40a88533173600645ca8185172e34c4358401988e6014c5748151172614cc00c8b9a80a714cc5cd820f116e2e5c5ca88bb173a0ebc21b85c1173d006668285cb1739003e00c800f049e001c1a184a10b160c9200cc00f049e0a1c1ab80070a4a150416082e2802300446c385450dc61b9c329867f045607e400c88bc809b08340c7804d05a901461ac83570509013e0c984c8808b003409d404187de02c201ec3e9016100ee1b2817e80730294028403789aa051a004c009053d00be00780fa805b0ddc118402b80f602c2014c3031269009e0038027060200340c48316804f0a0401e80070052009c180402986a60bec49a82d8804f0a04002800d0612028418b401f8a4a0be45fc401986960ae200bc18f035a0832008c34d06ae0a4a005c18f0b460992003c011001607b40038027055d00460db8007006e0aba003c00b03da00ac0db8271002200a409e8359000e007c00b8019070e0dcc12281e70ce2268a00bc017040600bc00581ed005606dc014813d06b200e2015c1f1001607b400b830b056e0da43038029027a129c00382df039a0ea415f82830cb60062014c01705be00a40db830b015a23b415b829103e20d0c046805504ba0c7a014c1f1002e0b7c029859109420d4c00581ed04e20a0400b82df06920d0c27c4007800e15a400c40078052001c0db85bd1a12076400581ed0bfe14542ca85a318d5001e00b8029000e076400581ed061617fc28a826d05061b5a014c2030aa6005c00581ed005216742f7802b036e0c2c14181ad010a0722015c2810022005c00581ed061e00b44888290805300ac00581ed0406005c303830b036e16341a9827106e20b7c0038291069200a2015c4bb0bf20e04015402f800e0a42015c203003e002c0f68283035a02145e7401f805e007c00b800b1a4e234c01582bf0972330c286402b8076002c017801f035607b40d282bf021a00aa017c00b002e007c01781ed06e606ac16f80410b3a013c18581b704e20aec333865d18e20112027c0a9003d011600581ed036e09c41a9858d192601d4082813c808312e40be8cc91a360e1c2fc8ccb0892181c1cb823d0616027a017c1ab057e00bc015c01705be002c0f685a700da010415b8667061631c4027401f8356005c16f800b03da076401582bf003e00be005810d03d900ae00c800b041100660ec8017001607b41138019061600141bf85ff036e32b44c6813c8033076400581ed056e0a840f8401780560064101802f00b208d403182b7002e0e1c00885d702ee04f40ac80f306c623b41df8153013601c4022402f80c600ac00880c311da00ba02cc063005600bc007801111da0d0c2a686890422072a00cc00b03da018c15b83690056004400c813d06c6016200cc01900c700ac00b800b03da00141348069034a018a034c00b03da00ac00281ad00220bbc007829103d20d6c1ab824f0ce609bc0f880810b162f5c662871917a5018e15f836b03e100ae0158063005d00ae01581b700c60adc093815f077e01a415f402b80c60adc1a6800b03da0da413882e1003204f4029829100561b6c37086e70cbe19fc043867103ee16440f84053801607b4052836502ca014c0f84063802e002c0f683810872) (q (ReplayFast.packedGroup 4 0x13c5b640198012049c1954017812e0032008c00d1afe002409380110d4e00c40004011801a35fc1bf800f00b900160028175001100361a18533001e153400680110e32304a008c25f000d003600682b306a600240038029050d00360068293054612941a18009000e003c3118287054a162c23282f11a8500360bd8009825e00342a683430012003c24b801900130044097835f0012003c00b8c9b01e60e0419a4017802204bc006854d06860d7c299800f0aa209e460d8c5b0b2e01aa008c12f001e004448080050022003400b807d003e0a941598359008a0dcc4c682710db6071401a8670803f00140068007003e092424f403583ce00d200fc005001a14cc003800f0c39005e0028011003e009c0068533000e003c12c8017054a0acc0d685250b1a2f1c60a82b50369005e013800704b2149400b401f8022009c002800d000e0c2412c801f0a4a009c0038259002d007e2998007001e007c1594035801e02d42b48c1c8023004400680010c0e32c43038533000e003c02d802d8a4a3062008c00d0c0e003c01683070c0e0014299800f002200645fe81af18310046008800502ee078a015c00f0c0e0ca418a8bfc8037181c00782830036134a00bc277000d005600788ad0049004e052800a8003005c01a812f0c06001c01a832b068e) (ReplayFast.packedGroup 3 0xe00481270022000c141802b0016000c0088009024e0ee400d400b800600441418533000e003c301802c800700240058013001e000c02e8331001a0d840528165053200ba009c0150019000e0068009002600640048127001e188c1558017001a0074023800319660194065401d801e003419e83810032188c00a8009024e048425c82ab019a0d840ce806f051e00dc31080210302158c6614019801a0024009800f0702003400883610012188c00a8019000a059409a8d2d063a0a6423d84950a7a265400e8131020e022416d858b007d00762998007001e1b6400f801d04b2015a00ec533001e007200fc533001e))) (q (ReplayFast.packedGroup 2 0x140058385000600340048127001e0294008807d0872139c0138171007634b419b80130b661414359805f0046103c0214013800609e40048127000e003c238811104b2303a008c00b0006002409386070772154413c847102223162005c0030012049c00583110065002e0068381004a000c00481270625) (q (ReplayFast.packedGroup 1 0x400180be800300240bd8001000e001400181e305620ae41e181f88003003400481270d4e0d940528165026a12040ac8005000202bc0248040800b) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20059 : (runProg 6 (evenMask 217) (s20059,get4 s20059 0) p20059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h62 h64 h72 h79 h80 h84 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s20059 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5037 u106 106) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1116,Z6148,Z1116,Z1116⟩,⟨(R Z1948 u40 40),Z7645,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨(R u72 Z178 72),(R Z5177 u106 106),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1307,Z6472,Z1307,Z1307⟩,(R u109 Z2316 109),Z3620⟩,⟨⟨(R Z510 u106 106),(R Z5593 u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1432 60),Z6815,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2576 49),Z4080⟩,⟨⟨(R u16 Z796 16),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1583 93),(R Z7396 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2921 113),(R (R Z4608 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1145,Z6226,Z1145,Z1145⟩,⟨Z2157,(R Z7684 u64 64),Z2157,Z2157⟩,Z3351⟩,⟨⟨(R u72 Z284 72),(R Z5436 u106 106),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1354,Z6542,Z1354,Z1354⟩,(R u62 (R u45 Z2335 45) 62),Z3722⟩,⟨⟨(R Z561 u79 79),(R (R Z5633 u106 106) u112 112),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1477 29),Z6850,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2628,Z4316⟩,⟨⟨(R Z930 u84 84),Z5980,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1655 u80 80),(R Z7511 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u60 Z3005 60),(R Z4914 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5118 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,Z6356,Z1193,Z1193⟩,⟨Z2237,Z7760,Z2237,Z2237⟩,Z3465⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z5475 u102 102),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1385,Z6582,Z1385,Z1385⟩,(R u49 Z2505 49),Z3826⟩,⟨⟨Z585,(R Z5693 u112 112),Z585,Z585⟩,⟨(R u93 Z1498 93),(R Z7030 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u62 Z2749 62),(R Z4396 u106 106)⟩,⟨⟨(R u20 Z992 20),Z6018,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1730,(R Z7565 u64 64),Z1730,Z1730⟩,(R u60 Z3054 60),(R Z4972 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5141 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,Z6416,Z1216,Z1216⟩,⟨(R u60 Z2256 60),(R Z7842 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3569⟩,⟨⟨Z475,(R Z5527 u112 112),Z475,Z475⟩,⟨Z1414,Z6682,Z1414,Z1414⟩,(R u49 Z2525 49),Z3876⟩,⟨⟨(R u16 Z682 16),(R Z5739 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1531 93),Z7320,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u103 Z2829 103),(R Z4520 u102 102)⟩,⟨⟨(R u20 Z1008 20),Z6082,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1820,Z7598,Z1820,Z1820⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z5003 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5043 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,Z6164,Z1121,Z1121⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z7659 u64 64),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3317⟩,⟨⟨(R u65 Z226 65),(R (R Z5183 u112 112) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,(R Z6492 u64 64),Z1330,Z1330⟩,(R u109 Z2322 109),Z3639⟩,⟨⟨(R u15 Z519 15),(R Z5601 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1445,Z6820,Z1445,Z1445⟩,(R u49 Z2589 49),Z4118⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5856 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z7495,Z1606,Z1606⟩,Z2946,(R (R Z4658 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5102,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,Z6250,Z1154,Z1154⟩,⟨Z2197,Z7713,Z2197,Z2197⟩,Z3373⟩,⟨⟨(R Z298 u102 102),(R Z5449 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1358,Z6550,Z1358,Z1358⟩,(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),Z3758⟩,⟨⟨(R u16 Z566 16),(R Z5649 u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z6871,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u60 (R u20 Z2648 20) 60),Z4326⟩,⟨⟨Z934,Z5988,Z934,Z934⟩,⟨Z1659,(R Z7521 u64 64),Z1659,Z1659⟩,Z3011,Z4920⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5123 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1198,Z6374,Z1198,Z1198⟩,⟨Z2241,Z7784,Z2241,Z2241⟩,Z3501⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R Z5490 u106 106) u120 120),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1392,Z6642,Z1392,Z1392⟩,(R u113 Z2509 113),Z3854⟩,⟨⟨Z601,(R (R Z5710 u100 100) u106 106),Z601,Z601⟩,⟨(R u29 Z1502 29),Z7165,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2782 u120 120) u126 126),Z4428⟩,⟨⟨(R u20 Z996 20),(R Z6026 u64 64),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z7573,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u60 Z3066 60),(R Z4982 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5147,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1235 72),Z6428,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2260,(R Z7850 u64 64),Z2260,Z2260⟩,Z3575⟩,⟨⟨Z485,(R Z5537 u112 112),Z485,Z485⟩,⟨(R u20 Z1418 20),Z6794,(R u20 Z1418 20),(R u20 Z1418 20)⟩,Z2548,Z3880⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5754 u100 100) u102 102) u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z7332,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u103 Z2833 103),(R Z4536 u112 112)⟩,⟨⟨(R u29 Z1044 29),Z6102,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z7618,Z1827,Z1827⟩,(R (R Z3233 u61 61) u64 64),(R Z5008 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5053 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z6194,Z1133,Z1133⟩,⟨(R u103 Z2029 103),(R Z7672 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3325⟩,⟨⟨(R Z268 u8 8),(R Z5421 u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1336,Z6500,Z1336,Z1336⟩,(R u109 Z2326 109),Z3645⟩,⟨⟨Z541,(R (R Z5610 u100 100) u106 106),Z541,Z541⟩,⟨(R Z1462 u124 124),Z6833,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2604 113),Z4146⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5958,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,(R Z7500 u64 64),Z1639,Z1639⟩,(R u62 Z2965 62),(R (R Z4696 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5106 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1169,Z6266,Z1169,Z1169⟩,⟨Z2212,(R Z7726 u64 64),Z2212,Z2212⟩,Z3384⟩,⟨⟨(R u72 Z332 72),(R Z5457 u106 106),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1369,Z6560,Z1369,Z1369⟩,(R u45 Z2394 45),Z3762⟩,⟨⟨(R u16 Z572 16),(R (R Z5663 u100 100) u102 102),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1490 93),Z6956,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z4336 u102 102)⟩,⟨⟨Z979,Z6002,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7552,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3042,(R Z4957 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5129 u102 102),Z88,Z88⟩,⟨(R u20 Z1202 20),Z6386,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2246,Z7820,Z2246,Z2246⟩,Z3527⟩,⟨⟨(R u65 Z434 65),Z5510,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z6660,Z1406,Z1406⟩,(R u113 Z2513 113),Z3861⟩,⟨⟨Z611,(R Z5719 u102 102),Z611,Z611⟩,⟨(R u29 Z1506 29),(R Z7247 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z4450 u112 112)⟩,⟨⟨(R u20 Z1000 20),Z6050,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1763 u102 102) u106 106),Z7578,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R (R u60 Z3075 60) u64 64),Z4990⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5153 u100 100) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z6450,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3589⟩,⟨⟨Z496,(R (R Z5547 u100 100) u120 120),Z496,Z496⟩,⟨(R u60 Z1423 60),Z6801,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2552 113),Z3884⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5770 u100 100) u106 106) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u29 Z1564 29),(R Z7342 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2847,(R (R Z4570 u100 100) u112 112)⟩,⟨⟨(R u93 Z1082 93),Z6124,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z7625,Z1834,Z1834⟩,Z3244,(R (R Z5016 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5091,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,Z6210,Z1140,Z1140⟩,⟨(R u109 Z2128 109),(R Z7677 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3335⟩,⟨⟨(R Z273 u8 8),(R Z5427 u120 120),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1347,Z6512,Z1347,Z1347⟩,(R u45 Z2331 45),Z3675⟩,⟨⟨Z548,(R (R Z5618 u102 102) u106 106),Z548,Z548⟩,⟨(R u29 Z1468 29),Z6841,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2614 113),(R Z4172 u112 112)⟩,⟨⟨Z908,Z5966,Z908,Z908⟩,⟨Z1647,Z7505,Z1647,Z1647⟩,(R (R Z2996 u106 106) u124 124),Z4909⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5114,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1180,Z6286,Z1180,Z1180⟩,⟨Z2224,(R Z7740 u64 64),Z2224,Z2224⟩,Z3422⟩,⟨⟨(R u72 Z380 72),(R (R Z5466 u100 100) u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1381,Z6574,Z1381,Z1381⟩,(R u109 Z2420 109),Z3774⟩,⟨⟨(R u16 Z578 16),(R (R Z5675 u102 102) u112 112),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1494 93),(R Z6991 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2708 113),Z4366⟩,⟨⟨(R Z986 u84 84),Z6010,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7558,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3048 u124 124),(R Z4962 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5134 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1208 20),Z6406,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u60 Z2252 60),(R Z7831 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3540⟩,⟨⟨Z462,(R Z5516 u112 112),Z462,Z462⟩,⟨Z1410,Z6668,Z1410,Z1410⟩,(R u113 Z2517 113),Z3868⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5733 u106 106) u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7307,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2792,Z4470⟩,⟨⟨(R u20 Z1004 20),Z6068,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1791 u39 39),Z7586,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4997 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5161 u102 102) u120 120),Z141,Z141⟩,⟨(R u93 Z1292 93),Z6460,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3613⟩,⟨⟨Z506,(R Z5572 u112 112),Z506,Z506⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6807,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u113 Z2556 113),Z4066⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R (R (R Z5797 u102 102) u106 106) u112 112),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1568 29),Z7381,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2864 u40 40) u64 64),(R (R Z4593 u102 102) u106 106)⟩,⟨⟨Z1107,Z6134,Z1107,Z1107⟩,⟨(R Z1894 u39 39),Z7637,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3260,(R (R Z5024 u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5038 u106 106) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1117,Z6150,Z1117,Z1117⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7646,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z5178 u112 112),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1309,Z6474,Z1309,Z1309⟩,(R u109 Z2318 109),Z3633⟩,⟨⟨(R Z511 u106 106),(R Z5594 u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6817 u64 64),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u49 Z2578 49),(R Z4084 u100 100)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z5838 u106 106) u112 112),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1590 93),Z7489,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2933 113),(R Z4649 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5097 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z6238,Z1146,Z1146⟩,⟨Z2158,(R Z7686 u64 64),Z2158,Z2158⟩,Z3352⟩,⟨⟨(R u72 Z285 72),(R Z5438 u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1355,Z6544,Z1355,Z1355⟩,(R u45 Z2336 45),Z3733⟩,⟨⟨(R Z563 u79 79),(R (R Z5634 u106 106) u120 120),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6855 u64 64),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u60 Z2645 60),Z4318⟩,⟨⟨(R Z931 u84 84),Z5982,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1656 u80 80),Z7516,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u60 Z3006 60),Z4915⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5120 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1195,Z6358,Z1195,Z1195⟩,⟨Z2238,Z7761,Z2238,Z2238⟩,Z3473⟩,⟨⟨(R u72 Z391 72),(R (R Z5476 u102 102) u112 112),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1388,(R Z6600 u64 64),Z1388,Z1388⟩,(R u113 Z2506 113),Z3827⟩,⟨⟨Z594,(R (R Z5698 u112 112) u120 120),Z594,Z594⟩,⟨(R u93 Z1499 93),Z7152,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2750,Z4418⟩,⟨⟨(R u20 Z993 20),Z6020,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1735,Z7567,Z1735,Z1735⟩,(R u60 Z3056 60),(R Z4974 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5142,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1219 20),Z6422,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2257,Z7844,Z2257,Z2257⟩,Z3570⟩,⟨⟨Z476,(R Z5528 u120 120),Z476,Z476⟩,⟨(R u20 Z1415 20),Z6684,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2528 49),Z3877⟩,⟨⟨(R Z696 u13 13),Z5742,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1532 93),Z7325,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u103 Z2830 103),(R Z4528 u106 106)⟩,⟨⟨(R u20 Z1009 20),Z6086,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,Z7599,Z1821,Z1821⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z5005 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5046,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,Z6182,Z1122,Z1122⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7667,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3319⟩,⟨⟨Z244,(R Z5186 u112 112),Z244,Z244⟩,⟨Z1332,Z6494,Z1332,Z1332⟩,(R u109 Z2323 109),Z3641⟩,⟨⟨(R u15 Z530 15),(R Z5603 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1451,Z6823,Z1451,Z1451⟩,(R u49 Z2591 49),Z4130⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5865 u112 112) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1623 16),Z7496,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u62 (R u60 Z2958 60) 62),(R (R Z4693 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5103,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,Z6254,Z1155,Z1155⟩,⟨Z2198,Z7718,Z2198,Z2198⟩,Z3375⟩,⟨⟨Z300,(R Z5450 u120 120),Z300,Z300⟩,⟨Z1359,Z6554,Z1359,Z1359⟩,(R u45 Z2383 45),Z3759⟩,⟨⟨Z567,(R Z5654 u102 102),Z567,Z567⟩,⟨(R u93 Z1487 93),(R Z6873 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),Z4328⟩,⟨⟨Z936,Z5990,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7524,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3018,Z4954⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5126,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,Z6378,Z1199,Z1199⟩,⟨Z2242,(R Z7786 u64 64),Z2242,Z2242⟩,Z3506⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z5495 u120 120),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1394,Z6654,Z1394,Z1394⟩,(R u113 Z2510 113),Z3858⟩,⟨⟨Z605,(R (R Z5712 u100 100) u112 112),Z605,Z605⟩,⟨(R u29 Z1503 29),(R Z7166 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2783 u102 102) u120 120),(R Z4430 u100 100)⟩,⟨⟨(R u20 Z997 20),(R Z6028 u64 64),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z7575,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u60 Z3067 60),(R Z4984 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5150 u100 100) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1241 72),Z6430,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u60 Z2261 60),(R Z7852 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3577⟩,⟨⟨Z486,(R (R Z5542 u100 100) u102 102),Z486,Z486⟩,⟨(R u60 Z1420 60),Z6795,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2549 113),Z3881⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5756 u100 100) u102 102) u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),Z7337,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2835 u120 120),(R Z4538 u120 120)⟩,⟨⟨(R u93 Z1070 93),Z6114,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z7620,Z1828,Z1828⟩,(R (R Z3234 u61 61) u64 64),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5088,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z6198,Z1134,Z1134⟩,⟨(R u45 Z2084 45),Z7673,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3327⟩,⟨⟨(R Z269 u8 8),(R Z5422 u102 102),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1341,Z6506,Z1341,Z1341⟩,(R u109 Z2328 109),Z3651⟩,⟨⟨Z542,(R (R Z5612 u100 100) u112 112),Z542,Z542⟩,⟨(R (R Z1463 u84 84) u124 124),Z6834,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2605 113),Z4148⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5960,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,Z7501,Z1641,Z1641⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),Z4906⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5108 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1170,Z6270,Z1170,Z1170⟩,⟨Z2217,(R Z7731 u64 64),Z2217,Z2217⟩,Z3385⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5459 u112 112),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1370,Z6562,Z1370,Z1370⟩,(R u45 (R u15 Z2395 15) 45),Z3763⟩,⟨⟨Z573,(R (R Z5667 u100 100) u112 112),Z573,Z573⟩,⟨(R u93 Z1491 93),Z6976,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z4345⟩,⟨⟨(R Z983 u84 84),Z6004,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3044,(R Z4959 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5131 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1203,(R Z6400 u64 64),Z1203,Z1203⟩,⟨(R u60 Z2248 60),(R Z7822 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3531⟩,⟨⟨(R u65 Z440 65),(R Z5511 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z6662,Z1407,Z1407⟩,(R u113 Z2514 113),Z3863⟩,⟨⟨(R Z612 u80 80),(R (R Z5720 u102 102) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7272,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2787,(R Z4454 u120 120)⟩,⟨⟨(R u20 Z1001 20),Z6054,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1787 u39 39),Z7582,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R u60 Z3077 60) u64 64),(R Z4993 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5156 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z6454,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z3591⟩,⟨⟨Z497,(R Z5550 u100 100),Z497,Z497⟩,⟨(R u20 Z1424 20),Z6803,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2553 113),Z3885⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z5773 u100 100) u106 106),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z7348,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2853,(R (R Z4571 u100 100) u112 112)⟩,⟨⟨Z1091,Z6126,Z1091,Z1091⟩,⟨Z1838,(R Z7626 u64 64),Z1838,Z1838⟩,Z3245,(R (R Z5017 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5092 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,Z6212,Z1142,Z1142⟩,⟨Z2150,Z7679,Z2150,Z2150⟩,Z3337⟩,⟨⟨(R u72 Z275 72),Z5432,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1348,Z6518,Z1348,Z1348⟩,(R u62 (R u45 Z2332 45) 62),Z3708⟩,⟨⟨Z554,(R Z5619 u102 102),Z554,Z554⟩,⟨(R u29 Z1469 29),Z6842,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2615 113),(R Z4176 u120 120)⟩,⟨⟨Z926,Z5968,Z926,Z926⟩,⟨Z1650,Z7506,Z1650,Z1650⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),Z4910⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,Z6350,Z1181,Z1181⟩,⟨Z2225,Z7748,Z2225,Z2225⟩,Z3456⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z5468 u100 100) u112 112),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1382,Z6576,Z1382,Z1382⟩,(R u109 (R u103 Z2422 103) 109),Z3780⟩,⟨⟨Z580,(R (R Z5676 u102 102) u120 120),Z580,Z580⟩,⟨(R u93 Z1495 93),Z7016,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2720 113),Z4370⟩,⟨⟨Z988,Z6012,Z988,Z988⟩,⟨Z1712,Z7559,Z1712,Z1712⟩,(R Z3049 u124 124),Z4966⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5137,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1210,Z6410,Z1210,Z1210⟩,⟨Z2253,Z7834,Z2253,Z2253⟩,Z3563⟩,⟨⟨Z465,(R Z5517 u120 120),Z465,Z465⟩,⟨Z1411,(R Z6670 u64 64),Z1411,Z1411⟩,(R u113 Z2518 113),Z3873⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5734 u106 106) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z7308,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2796,(R Z4474 u100 100)⟩,⟨⟨(R u20 Z1005 20),Z6074,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1809 103),(R Z7587 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4998 u120 120)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5164 u102 102),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1293 93),Z6466,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2313 109),Z3615⟩,⟨⟨(R Z507 u106 106),(R (R Z5577 u112 112) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1429 60),Z6811,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2557 113),Z4068⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R (R (R Z5798 u102 102) u106 106) u120 120),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z7385,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R (R Z2865 u40 40) u64 64),(R (R Z4602 u102 102) u112 112)⟩,⟨⟨Z1108,Z6136,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7641,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3261,(R (R Z5025 u102 102) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5041 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,Z6156,Z1119,Z1119⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7653,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u1 Z195 1),(R Z5179 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z6482,Z1327,Z1327⟩,(R u109 Z2320 109),Z3635⟩,⟨⟨Z512,(R Z5598 u100 100),Z512,Z512⟩,⟨Z1440,Z6818,Z1440,Z1440⟩,(R u49 Z2579 49),(R Z4102 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5843 u106 106) u112 112) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z7490,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2939 113),(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5098 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1147,Z6242,Z1147,Z1147⟩,⟨Z2159,(R Z7687 u64 64),Z2159,Z2159⟩,Z3359⟩,⟨⟨(R u72 Z287 72),(R Z5439 u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1356,Z6546,Z1356,Z1356⟩,(R u62 (R u45 Z2337 45) 62),Z3735⟩,⟨⟨(R Z564 u79 79),(R (R Z5643 u112 112) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z6863,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u60 (R u20 Z2646 20) 60),Z4320⟩,⟨⟨(R Z932 u84 84),Z5984,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1657 u80 80),Z7517,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u60 Z3007 60),(R Z4916 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5121,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1196,Z6362,Z1196,Z1196⟩,⟨Z2239,(R Z7767 u64 64),Z2239,Z2239⟩,Z3495⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5477 u102 102) u120 120),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1390,Z6630,Z1390,Z1390⟩,(R u113 Z2507 113),Z3829⟩,⟨⟨Z599,(R Z5701 u112 112),Z599,Z599⟩,⟨Z1500,Z7160,Z1500,Z1500⟩,(R u62 Z2754 62),Z4422⟩,⟨⟨(R u20 Z994 20),Z6022,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1736,Z7571,Z1736,Z1736⟩,(R u60 Z3060 60),(R Z4975 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5143 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,Z6424,Z1229,Z1229⟩,⟨(R u60 Z2258 60),Z7846,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3572⟩,⟨⟨Z478,(R Z5533 u102 102),Z478,Z478⟩,⟨Z1416,(R Z6688 u64 64),Z1416,Z1416⟩,(R u49 Z2530 49),Z3878⟩,⟨⟨(R Z718 u80 80),(R (R Z5743 u112 112) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z7329,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2831,(R Z4533 u112 112)⟩,⟨⟨(R u20 Z1014 20),Z6090,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1822,Z7612,Z1822,Z1822⟩,(R u62 (R Z3183 u61 61) 62),Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5047 u112 112) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,Z6186,Z1128,Z1128⟩,⟨(R u104 (R u103 Z2011 103) 104),Z7668,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,Z3320⟩,⟨⟨Z247,(R Z5189 u120 120),Z247,Z247⟩,⟨Z1333,Z6496,Z1333,Z1333⟩,(R u109 Z2324 109),Z3642⟩,⟨⟨(R u15 Z531 15),(R Z5604 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1460 u84 84),Z6826,(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u113 Z2602 113),Z4136⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u64 64),Z7498,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u62 (R u60 Z2959 60) 62),(R (R Z4694 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5104,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,Z6256,Z1158,Z1158⟩,⟨Z2199,(R Z7722 u64 64),Z2199,Z2199⟩,Z3378⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5454 u100 100),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1360,Z6556,Z1360,Z1360⟩,(R u45 Z2385 45),Z3760⟩,⟨⟨Z569,Z5657,Z569,Z569⟩,⟨(R u93 Z1488 93),Z6876,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4330 u100 100)⟩,⟨⟨(R u20 Z941 20),Z5992,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3037,Z4955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5127,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1200,Z6380,Z1200,Z1200⟩,⟨Z2243,Z7789,Z2243,Z2243⟩,Z3508⟩,⟨⟨Z406,(R (R Z5499 u112 112) u120 120),Z406,Z406⟩,⟨Z1395,Z6656,Z1395,Z1395⟩,(R u113 Z2511 113),Z3859⟩,⟨⟨Z606,(R (R Z5713 u100 100) u120 120),Z606,Z606⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7215,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z4442 u106 106)⟩,⟨⟨(R u20 Z998 20),Z6034,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7576,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R u60 Z3073 60) u64 64),(R Z4986 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5151 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6434,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u60 Z2262 60),Z3578⟩,⟨⟨Z488,(R (R Z5544 u100 100) u106 106),Z488,Z488⟩,⟨(R u20 Z1421 20),Z6799,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u113 Z2550 113),Z3882⟩,⟨⟨Z722,(R (R (R Z5757 u100 100) u102 102) u120 120),Z722,Z722⟩,⟨(R u29 (R u15 Z1556 15) 29),Z7340,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,Z2841,Z4550⟩,⟨⟨(R u93 Z1076 93),Z6118,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z7621,Z1832,Z1832⟩,(R (R Z3235 u61 61) u64 64),(R (R Z5012 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5089,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z6200,Z1138,Z1138⟩,⟨(R u109 Z2121 109),Z7675,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3331⟩,⟨⟨(R Z270 u8 8),(R Z5424 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,Z6508,Z1344,Z1344⟩,Z2329,Z3661⟩,⟨⟨Z546,(R (R Z5613 u100 100) u120 120),Z546,Z546⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6838 u64 64),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2612 113),Z4165⟩,⟨⟨Z883,Z5962,Z883,Z883⟩,⟨Z1643,Z7502,Z1643,Z1643⟩,(R (R Z2994 u124 124) u126 126),Z4907⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5109,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1175,Z6272,Z1175,Z1175⟩,⟨Z2220,Z7734,Z2220,Z2220⟩,Z3412⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5463,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1376,Z6564,Z1376,Z1376⟩,(R u45 (R u15 Z2398 15) 45),Z3767⟩,⟨⟨Z574,(R (R Z5668 u100 100) u120 120),Z574,Z574⟩,⟨(R u93 Z1492 93),Z6979,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R Z4354 u120 120)⟩,⟨⟨(R Z984 u84 84),Z6006,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7555,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3046 u124 124),Z4960⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5132,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1205,Z6402,Z1205,Z1205⟩,⟨Z2249,Z7824,Z2249,Z2249⟩,Z3536⟩,⟨⟨Z455,(R Z5512 u102 102),Z455,Z455⟩,⟨Z1408,Z6664,Z1408,Z1408⟩,(R u113 Z2515 113),Z3864⟩,⟨⟨(R Z613 u80 80),(R Z5724 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1508 29),(R Z7282 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2789,(R Z4456 u120 120)⟩,⟨⟨(R u20 Z1002 20),Z6062,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1788 u39 39),Z7583,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R u60 Z3078 60) u64 64),(R Z4995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5158 u102 102) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z6456,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2302 45),Z3593⟩,⟨⟨Z499,(R (R Z5554 u102 102) u112 112),Z499,Z499⟩,⟨(R u60 Z1426 60),(R Z6805 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2554 113),Z4052⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R (R Z5779 u100 100) u112 112) u120 120),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1566 29),Z7377,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2861 u40 40) u64 64),(R (R Z4572 u100 100) u112 112)⟩,⟨⟨Z1095,Z6130,Z1095,Z1095⟩,⟨(R u45 Z1879 45),Z7630,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3258,(R (R Z5022 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5093 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,Z6214,Z1143,Z1143⟩,⟨Z2151,Z7680,Z2151,Z2151⟩,Z3339⟩,⟨⟨(R u72 Z276 72),(R Z5433 u100 100),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1349,Z6534,Z1349,Z1349⟩,(R u45 Z2333 45),Z3710⟩,⟨⟨Z558,(R (R Z5620 u102 102) u112 112),Z558,Z558⟩,⟨(R u29 Z1473 29),(R Z6847 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2616 113),Z4188⟩,⟨⟨Z927,Z5974,Z927,Z927⟩,⟨(R Z1653 u80 80),Z7509,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2999,(R Z4911 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,Z6352,Z1187,Z1187⟩,⟨Z2235,Z7756,Z2235,Z2235⟩,Z3458⟩,⟨⟨(R u72 Z385 72),(R (R Z5469 u100 100) u120 120),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1383,Z6578,Z1383,Z1383⟩,(R (R Z2456 u40 40) u64 64),Z3820⟩,⟨⟨Z581,(R (R Z5688 u106 106) u112 112),Z581,Z581⟩,⟨(R u93 Z1496 93),(R Z7026 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2734,Z4374⟩,⟨⟨(R u20 Z990 20),Z6014,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1723,(R Z7560 u64 64),Z1723,Z1723⟩,(R Z3050 u124 124),Z4968⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5138 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1212 20),Z6412,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u60 Z2254 60),Z7835,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3564⟩,⟨⟨Z469,(R Z5522 u100 100),Z469,Z469⟩,⟨Z1412,(R Z6672 u64 64),Z1412,Z1412⟩,(R u113 Z2519 113),Z3874⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5737 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z7314,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2810 u39 39),(R Z4486 u106 106)⟩,⟨⟨(R u20 Z1006 20),Z6078,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z1810 103),Z7590,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z5001⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5173 u106 106) u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1299 93),Z6468,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2314 109),Z3617⟩,⟨⟨(R Z508 u106 106),(R Z5580 u112 112),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u20 Z1430 20),Z6812,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u113 Z2558 113),Z4070⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R (R Z5802 u102 102) u112 112),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1580 93),Z7390,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2866 u40 40) u64 64),(R (R Z4603 u102 102) u112 112)⟩,⟨⟨Z1111,Z6142,Z1111,Z1111⟩,⟨Z1930,(R Z7642 u64 64),Z1930,Z1930⟩,Z3263,(R Z5028 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5042 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1120,Z6158,Z1120,Z1120⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7654,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩,⟨⟨(R u1 Z201 1),Z5182,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1329,Z6486,Z1329,Z1329⟩,(R u109 Z2321 109),Z3637⟩,⟨⟨(R u15 Z518 15),(R Z5599 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1442,Z6819,Z1442,Z1442⟩,(R u49 Z2587 49),(R Z4104 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5853 u112 112) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z7494,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2942,(R (R Z4656 u106 106) u112 112)⟩⟩,⟨⟨⟨Z35,Z5101,Z35,Z35⟩,⟨Z1148,Z6246,Z1148,Z1148⟩,⟨Z2189,Z7712,Z2189,Z2189⟩,Z3372⟩,⟨⟨Z290,Z5443,Z290,Z290⟩,⟨Z1357,Z6548,Z1357,Z1357⟩,(R u62 (R u45 Z2339 45) 62),Z3756⟩,⟨⟨Z565,(R Z5646 u112 112),Z565,Z565⟩,⟨(R u93 Z1485 93),Z6869,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u20 Z2647 20),Z4322⟩,⟨⟨(R Z933 u84 84),Z5986,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1658 u80 80),Z7520,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u60 Z3009 60),(R Z4917 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5122 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,Z6366,Z1197,Z1197⟩,⟨Z2240,Z7776,Z2240,Z2240⟩,Z3500⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R (R Z5489 u106 106) u112 112),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1391,Z6632,Z1391,Z1391⟩,(R u113 Z2508 113),Z3830⟩,⟨⟨Z600,(R (R Z5708 u100 100) u102 102),Z600,Z600⟩,⟨(R u29 Z1501 29),(R Z7162 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4426⟩,⟨⟨(R u20 Z995 20),Z6024,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1737,Z7572,Z1737,Z1737⟩,(R u60 Z3061 60),Z4980⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5144 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u72 Z1230 72),Z6426,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u60 Z2259 60),(R Z7847 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3574⟩,⟨⟨Z483,(R Z5535 u106 106),Z483,Z483⟩,⟨(R u60 Z1417 60),Z6793,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2532 49),Z3879⟩,⟨⟨(R Z719 u80 80),(R Z5746 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z7330,Z1553,Z1553⟩,(R u103 Z2832 103),(R Z4534 u112 112)⟩,⟨⟨Z1042,Z6094,Z1042,Z1042⟩,⟨Z1826,Z7615,Z1826,Z1826⟩,Z3211,(R Z5007 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5050 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,Z6190,Z1132,Z1132⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7670,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3323⟩,⟨⟨Z267,Z5420,Z267,Z267⟩,⟨Z1335,Z6498,Z1335,Z1335⟩,(R u109 Z2325 109),Z3644⟩,⟨⟨Z536,(R (R Z5608 u100 100) u102 102),Z536,Z536⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6828 u64 64),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u113 Z2603 113),Z4138⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5956,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1637,Z7499,Z1637,Z1637⟩,(R u60 Z2962 60),(R (R Z4695 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5105 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z6260,Z1167,Z1167⟩,⟨Z2209,Z7725,Z2209,Z2209⟩,Z3382⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5455 u102 102),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1368,Z6558,Z1368,Z1368⟩,(R u45 (R u15 Z2386 15) 45),Z3761⟩,⟨⟨(R u16 Z570 16),(R Z5658 u112 112),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1489 93),(R Z6883 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R (R Z2677 u84 84) u100 100) u120 120),(R Z4334 u102 102)⟩,⟨⟨Z962,Z5994,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3038,(R Z4956 u100 100)⟩⟩,⟨⟨⟨Z87,(R Z5128 u100 100),Z87,Z87⟩,⟨Z1201,Z6382,Z1201,Z1201⟩,⟨(R u60 Z2245 60),Z7818,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3510⟩,⟨⟨(R u1 Z408 1),(R Z5502 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z6658,Z1400,Z1400⟩,(R u113 Z2512 113),Z3860⟩,⟨⟨Z607,(R (R Z5718 u102 102) u106 106),Z607,Z607⟩,⟨(R u29 Z1505 29),Z7232,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2785 u102 102) u126 126),(R Z4444 u106 106)⟩,⟨⟨(R u20 Z999 20),Z6046,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7577 u64 64),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R (R u60 Z3074 60) u64 64),(R Z4987 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5152 u100 100) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z6438,Z1254,Z1254⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3579⟩,⟨⟨Z491,(R (R Z5546 u100 100) u112 112),Z491,Z491⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6800,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u113 Z2551 113),Z3883⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1557 29),Z7341,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2844,(R (R Z4563 u100 100) u106 106)⟩,⟨⟨(R u93 Z1077 93),Z6122,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R Z7622 u64 64),Z1833,Z1833⟩,Z3242,(R (R Z5014 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5090,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,Z6206,Z1139,Z1139⟩,⟨(R u109 Z2122 109),Z7676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3333⟩,⟨⟨(R Z271 u8 8),(R Z5426 u112 112),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1345,Z6510,Z1345,Z1345⟩,(R u45 Z2330 45),Z3665⟩,⟨⟨Z547,(R Z5616 u100 100),Z547,Z547⟩,⟨(R (R Z1465 u84 84) u124 124),Z6839,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2613 113),(R Z4170 u112 112)⟩,⟨⟨(R u20 Z894 20),Z5964,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1645,Z7503,Z1645,Z1645⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),Z4908⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5110 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1179,Z6274,Z1179,Z1179⟩,⟨Z2223,Z7735,Z2223,Z2223⟩,Z3417⟩,⟨⟨(R u103 Z342 103),(R (R Z5464 u100 100) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,(R Z6568 u64 64),Z1380,Z1380⟩,(R u109 (R u103 Z2419 103) 109),Z3773⟩,⟨⟨(R u16 Z576 16),(R Z5671 u100 100),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),(R Z6981 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2682 49),(R Z4356 u120 120)⟩,⟨⟨(R Z985 u84 84),Z6008,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7556 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3047 u124 124),(R Z4961 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5133 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1206 20),Z6404,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2251,Z7825,Z2251,Z2251⟩,Z3538⟩,⟨⟨Z459,(R Z5514 u106 106),Z459,Z459⟩,⟨Z1409,Z6666,Z1409,Z1409⟩,(R u113 Z2516 113),Z3866⟩,⟨⟨(R Z616 u80 80),(R Z5732 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7285,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2791,Z4466⟩,⟨⟨(R u20 Z1003 20),Z6066,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1789,Z7585,Z1789,Z1789⟩,(R u109 (R u93 Z3147 93) 109),Z4996⟩⟩,⟨⟨⟨Z139,(R (R Z5160 u102 102) u112 112),Z139,Z139⟩,⟨(R u93 Z1287 93),Z6458,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2303 45),Z3594⟩,⟨⟨Z502,(R (R Z5567 u106 106) u112 112),Z502,Z502⟩,⟨(R u20 Z1427 20),Z6806,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u113 Z2555 113),Z4062⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R Z5782 u100 100) u112 112),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z7378,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R Z2862 u64 64),(R (R Z4574 u100 100) u120 120)⟩,⟨⟨Z1096,Z6132,Z1096,Z1096⟩,⟨(R u45 Z1880 45),(R Z7631 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3259,(R Z5023 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5095 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1144,Z6218,Z1144,Z1144⟩,⟨Z2156,(R Z7681 u64 64),Z2156,Z2156⟩,Z3341⟩,⟨⟨Z281,(R Z5434 u102 102),Z281,Z281⟩,⟨Z1350,Z6536,Z1350,Z1350⟩,(R u45 Z2334 45),Z3716⟩,⟨⟨(R Z559 u79 79),(R (R Z5621 u102 102) u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1474 29),Z6849,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2617 113),Z4314⟩,⟨⟨Z929,Z5978,Z929,Z929⟩,⟨Z1654,Z7510,Z1654,Z1654⟩,(R u60 Z3002 60),(R Z4912 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5117 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1192,Z6354,Z1192,Z1192⟩,⟨Z2236,(R Z7758 u64 64),Z2236,Z2236⟩,Z3460⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z5474 u102 102) u106 106),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1384,Z6580,Z1384,Z1384⟩,(R u49 Z2498 49),Z3823⟩,⟨⟨(R u16 Z583 16),(R (R Z5689 u106 106) u120 120),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1497 93),Z7029,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u62 Z2748 62),Z4378⟩,⟨⟨(R u20 Z991 20),Z6016,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1729,Z7564,Z1729,Z1729⟩,Z3051,(R Z4970 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5139 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1214 20),Z6414,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2255,(R Z7841 u64 64),Z2255,Z2255⟩,Z3566⟩,⟨⟨Z471,Z5526,Z471,Z471⟩,⟨Z1413,Z6674,Z1413,Z1413⟩,(R u113 Z2521 113),Z3875⟩,⟨⟨Z671,(R Z5738 u112 112),Z671,Z671⟩,⟨(R u93 Z1529 93),Z7318,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u103 Z2827 103),(R Z4516 u100 100)⟩,⟨⟨(R u20 Z1007 20),Z6080,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1815 u100 100),Z7591,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z5002 u100 100)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5174 u106 106) u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1304,Z6470,Z1304,Z1304⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨(R Z509 u106 106),(R Z5588 u100 100),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6813,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,Z2575,Z4078⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R (R Z5803 u102 102) u120 120),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1581 93),(R Z7391 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2895 49),(R (R Z4604 u102 102) u112 112)⟩,⟨⟨Z1114,Z6146,Z1114,Z1114⟩,⟨Z1943,Z7643,Z1943,Z1943⟩,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),(R Z5036 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20059 ok20059)
