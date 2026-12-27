import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s38110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 98966650126366) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 138553498501216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 7305658333195195957270) (lf 16175145161) (lf 16175145161))) (node (node (lf 73733) (lf 3375485) (lf 73733) (lf 73733)) (node (lf 3691421747) (lf 9371765739143089799212) (lf 3691421747) (lf 3691421747)) (node (lf 130855441318030) (lf 1130534359494672422) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718443) (lf 1044936275599491120) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220741) (lf 13087653934) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 9371954891426951331886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 6789041405042750504968) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365750) (lf 8781623065464292442182) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368227) (lf 1080976073842098252) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9371954895824997842998) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 101164465455116) (lf 1892515) (lf 1892515)) (lf 3514795))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 9371810767442782191646) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 828739305504964620) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 9076689879462610255894) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3020005381) (lf 819744752982736926) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864341) (lf 8265105209906579554348) (lf 64325255864341) (lf 64325255864341)) (node (lf 14161584277) (lf 16845832248) (lf 14161584277) (lf 14161584277)) (node (lf 132507192107241) (lf 2097200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782210711) (lf 900827140072210486) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 17181769832) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229502117) (lf 1144031961552699459) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 9298122889031309770816) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 7969741115451901263886) (lf 7852564517) (lf 7852564517)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 123155906297886) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679563) (lf 1130494775867523092) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 101166076067876) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 13087522846) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 1130538759554515012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 8560181064089500958776) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155849) (lf 963875879145463872) (lf 5973155849) (lf 5973155849)) (node (lf 2056383) (lf 9298167918430513791028) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 8560117987306438590472) (lf 17114603743) (lf 17114603743)) (lf 140204310388959)) (node (node (lf 15503515783) (lf 1144046255204073539) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 17181032462) (lf 7047274567) (lf 7047274567)) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664260774) (lf 9371729710346070769708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871693) (lf 1130522263792844822) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 11140464678) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 149536802717704) (lf 1080971124496269356) (lf 149536802717704) (lf 149536802717704)) (node (lf 93696104730989123407855638) (lf 9371810776238875213870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 16846340214) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 7969885260326791331908) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 963880284506996808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 7527172402059630149686) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 9076770936559321677832) (lf 17248821465) (lf 17248821465)) (lf 1157564759124345056)) (node (node (lf 101166211170440) (lf 94568603549726) (lf 101166211170440) (lf 101166211170440)) (node (lf 8412634141899923931268) (lf 9371954907919625748556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 7969876226739257507860) (lf 16577781927) (lf 16577781927)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 7527091324072197799966) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 139654083887216) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 1044917583901753366) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 109960357789828) (lf 3506557) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 8855301941074556616748) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 101158828245019) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 140749836845104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563219) (lf 900818886352986164) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 666607514862911496) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 1153055658313941062) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078338053) (lf 1135019267223158860) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 139650191573046) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851)) (lf 3375377))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 7896125284738862252062) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 1130494775464869902) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 134150485868566) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472331) (lf 900806791725080606) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 9371909854331165917228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449493) (lf 1130537659237564472) (lf 16443449493) (lf 16443449493)) (node (lf 1153054011731837160) (lf 140753326932016) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870386419851410) (lf 1008906383028650038) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 109963242962996) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 91268592222216) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609606975676) (lf 17181802604) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 30239724199943) (lf 15033720928) (lf 30239724199943) (lf 30239724199943)) (node (lf 17248559295) (lf 9298167925027583557696) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 1044913185855242254) (lf 15638241477) (lf 15638241477)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 9298239963929923944478) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663115) (lf 1130511268542185492) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 7969885242734605287460) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911367) (lf 1144003926154002462) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 7896026214343152943150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 16845946950) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933637640) (lf 1080969474624847936) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1126004373065187498) (lf 9372026952319524274228) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2089183) (lf 108860778528776) (lf 2089183) (lf 2089183)) (lf 9445881521099197104318)) (node (node (lf 127005875298439) (lf 16913031292) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 9372026963314640552008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 7969669061156398088212) (lf 7449927719) (lf 7449927719)) (lf 3375405))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 7896017206044386557996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129756131049612) (lf 1130504672546062372) (lf 129756131049612) (lf 129756131049612)) (node (lf 69826572574767) (lf 108862791794726) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 1135014320024813612) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8265060175009817395246) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 1130533264412213352) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975162455) (lf 129755526299716) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12819095695) (lf 13423108168) (lf 12819095695) (lf 12819095695)) (node (lf 16980091053) (lf 7896125297933001785398) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 78074720927756) (lf 827459) (lf 827459)) (lf 1157564758318907584)) (node (node (lf 127555698213000) (lf 7084333437505344225310) (lf 127555698213000) (lf 127555698213000)) (node (lf 12027736542807803314182) (lf 139651667968076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960349040712) (lf 9076689878363098628116) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 100066161770526) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 74770012135432) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 101165136543766) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 8265042159511796252716) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 138001997414448) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 972886377069330480) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 12080930868) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 7527091336166825705524) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1153002877594271752) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 130856380121176) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 1144026463994478659) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 8265060184905422045248) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 8707836057283482812428) (lf 7315726437) (lf 7315726437)) (lf 3490065))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763625100) (lf 9298077834343338311710) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258756) (lf 1130512367651176462) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792429613) (lf 1153040261929697302) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552835717) (lf 963857187447791646) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 9371954890327439704108) (lf 99517816152213) (lf 99517816152213)) (node (lf 134154915823764) (lf 1130512371275055172) (lf 134154915823764) (lf 134154915823764)) (node (lf 140753663541480) (lf 7305793459875714990136) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3825393685) (lf 1135007172595253302) (lf 3825393685) (lf 3825393685)) (node (lf 417835) (lf 112162266251316) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 972852292208689160) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902529118) (lf 17181868148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10847144907794593103878) (lf 1135030264486920288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 139650862661696) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 9076626824669780443150) (lf 15906676901) (lf 15906676901)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3359083) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 9372080983420424912926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601153092) (lf 1130537656821645332) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590605) (lf 129753378816036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206178758790) (lf 864785697394393132) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 9297978763947629002798) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653084887) (lf 1130538759688732742) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549875) (lf 135252279214136) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220749) (lf 12885450816) (lf 1220749) (lf 1220749)) (node (lf 8389140541) (lf 7379562420672666271798) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 118756383326216) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304359002305)) (node (node (lf 15637733541) (lf 1144052854756982908) (lf 15637733541) (lf 15637733541)) (node (lf 125907840344261) (lf 8265105227498765598796) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 828743699055116308) (lf 16040927463) (lf 16040927463)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3211639) (lf 11208351879) (lf 11208351879)) (node (lf 4362477615) (lf 9371756731943835041836) (lf 4362477615) (lf 4362477615)) (node (lf 13624729743) (lf 140754334023716) (lf 13624729743) (lf 13624729743)) (node (lf 13503521126143666995246) (lf 129753513033766) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 945853788350218387) (lf 864786796906020910) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 100617327796375) (lf 8265105211006091182126) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 140754334580840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 17181474884) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843359) (lf 1135017070347386952) (lf 1843359) (lf 1843359)) (node (lf 4362592303) (lf 9298077847537477845046) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 6789140486433576091660) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 3020251147) (lf 8855220868584682405918) (lf 3020251147) (lf 3020251147)) (node (lf 15503794375) (lf 131955757547606) (lf 15503794375) (lf 15503794375)) (node (lf 1621357445551800392) (lf 129752305074196) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 7896071241543333707806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101460469257547055112) (lf 16845438984) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941613) (lf 107762206408726) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 774706001822973982) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 8265060173910305767468) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564352197) (lf 17180262427) (lf 14564352197) (lf 14564352197)) (node (lf 62129722695729) (lf 15838576688) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118208171532435) (lf 1135006070465912884) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 9297978767246163886132) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 7305586267904576503816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 129757942218856) (lf 2072701) (lf 2072701))) (node (node (lf 12148056197) (lf 14362632278) (lf 12148056197) (lf 12148056197)) (node (lf 35738222010417) (lf 9371864829330008408128) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852630117) (lf 82472901722126) (lf 7852630117) (lf 7852630117)) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 34637904994343) (lf 117658348077086) (lf 34637904994343) (lf 34637904994343)) (node (lf 1044953874296258696) (lf 1130537656418992142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091627) (lf 828752495148138532) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154239499) (lf 1080953531370700830) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025317) (lf 139649520484396) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 1130531062973005892) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679219) (lf 9076680890955053170744) (lf 7852679219) (lf 7852679219))) (node (node (lf 5973155863) (lf 900825483422752832) (lf 5973155863) (lf 5973155863)) (node (lf 1548459) (lf 9298122882434240004148) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 7231952413996934955016) (lf 6376054815) (lf 6376054815)) (lf 115457101795695841518534718)) (node (node (lf 11745419399) (lf 16107044931) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 8855401035659521736776) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1153030365788028942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (node (lf 105015105872015) (lf 8264925065921484406828) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 1130504671606538262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167116) (lf 17181212708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3288440841) (lf 963864884028997667) (lf 3288440841) (lf 3288440841)) (node (lf 65424633258007) (lf 8265006131814288850990) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 16846225512) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 1153049060304551992) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 8855301946572114755638) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818520) (lf 134149546344456) (lf 193520556818520) (lf 193520556818520)) (lf 141304224686305)) (node (node (lf 12416491657) (lf 7527046288075924013086) (lf 12416491657) (lf 12416491657)) (node (lf 125907571875973) (lf 9371909871923351961676) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 101165002326036) (lf 16577847527) (lf 16577847527)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3342711) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 7896026213243641315372) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040648847) (lf 16845684774) (lf 16040648847) (lf 16040648847)) (node (lf 132507192058031) (lf 1153049059096592422) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925139) (lf 1008913530592428078) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 9371909855430677545006) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 140754334695542) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 130855172161606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 1008918477656555596) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 9371909859828724056118) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 828739301008605196) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 11745468587) (lf 7527082316872943042590) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520135) (lf 139652339056726) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257865) (lf 1153049057888632852) (lf 15638257865) (lf 15638257865)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 9297969747952281223198) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 7969741119849947774998) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 598025) (lf 3391869) (lf 598025) (lf 598025)) (node (lf 3557187603) (lf 7527136367765052981292) (lf 3557187603) (lf 3557187603)) (node (lf 130856783528078) (lf 1130537658029604902) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203773485231) (lf 1062950674377408560) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1482901) (lf 1135002774548742190) (lf 1482901) (lf 1482901)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 78074452492296) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280234678) (lf 9002983994349209714758) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1400995) (lf 13691543628) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 131953610063926) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 7896107270340352737310) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 16845471756) (lf 128107668906183) (lf 128107668906183)) (node (lf 59930564993069) (lf 118757322850326) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5167489029) (lf 819741998096760862) (lf 5167489029) (lf 5167489029)) (node (lf 64324987297813) (lf 8855401020266358947884) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400341) (lf 1130522266074546232) (lf 16443400341) (lf 16443400341)) (node (lf 141303419363565) (lf 1062968266563715120) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782145159) (lf 918834384642424867) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 9298023803242437673012) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 7969732104954111623176) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 130857722298476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229436549) (lf 1144031966183538774) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047669808) (lf 9371909865326282195008) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 1153012773601722382) (lf 6778560549) (lf 6778560549)) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 9298167906335885885470) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 81367081902100) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 8707691955289546227748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 1134996726899245086) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 140750642249755) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 9076689898154307928120) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261038683465875464) (lf 1008911880586788928) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466539) (lf 9371954894725486215220) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 1153022668803866632) (lf 1827031) (lf 1827031)) (lf 140204310388927)) (node (node (lf 100617059360903) (lf 1144046259834699888) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336097181701) (lf 9298167929425630068808) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047274535) (lf 1153049057485979662) (lf 7047274535) (lf 7047274535)) (lf 3260711))) (node (node (node (lf 4764917767) (lf 3408241) (lf 4764917767) (lf 4764917767)) (node (lf 1071952929991475342) (lf 6715425585324827770924) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 1130531059885998102) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 140748628820006) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 149536802701320) (lf 11544059948) (lf 149536802701320) (lf 149536802701320)) (node (lf 93696104703966975552176150) (lf 7896107279136445759534) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068439) (lf 2097403) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975260759) (lf 9076689904751377694788) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671546511) (lf 1008916274136809507) (lf 10671546511) (lf 10671546511)) (node (lf 1548469) (lf 8265042165009354391606) (lf 1548469) (lf 1548469)) (node (lf 140752589668568) (lf 1153040260990173192) (lf 140752589668568) (lf 140752589668568)) (lf 1157564759124345024)) (node (node (lf 127555698213028) (lf 9297933719155262193694) (lf 127555698213028) (lf 127555698213028)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9076680871163843870740) (lf 15503777959) (lf 15503777959)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 7896026205547059920926) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 9372081028500401651824) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1107967979624464406) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 105564659515436) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 101163324604464) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 13153894448) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659603) (lf 918833290969448500) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 139649654702126) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 6789068426640514777096) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1153056757825585222) (lf 1024123) (lf 1024123))) (node (node (lf 10773348927599370608674) (lf 1135019264605519939) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 9372080996614564446262) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819)) (lf 3408145))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 8265060166213724373022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 137998239137806) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 135249997512726) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835723) (lf 900827138461597726) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740197) (lf 8855446056262632734764) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443285653) (lf 1130538758749208632) (lf 16443285653) (lf 16443285653)) (node (lf 1153054011731837160) (lf 140753461166128) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870385950048390) (lf 12215148598) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 7896125296833490157620) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1153012773199069192) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606910140) (lf 134156391448686) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 56628540203047) (lf 15033172035) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248559293) (lf 131954281152576) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 140747018207246) (lf 15638241445) (lf 15638241445)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 9372026940224896368670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 1130512368053829652) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091597) (lf 1153030367264423972) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1130522267014070342) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415221) (lf 129754720993336) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1261056277933621256) (lf 1080969471201927232) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548349) (lf 138550545711156) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 7969885227341442498568) (lf 1826975) (lf 1826975)) (lf 9408965512754617893054)) (node (node (lf 8486322024707295297670) (lf 17046986878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 138551887888456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798663) (lf 1153003977911222292) (lf 7986798663) (lf 7986798663)) (lf 3391789))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 8855247897879028072492) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062962225558880396) (lf 1130511269615927332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438324271) (lf 7969885243834116915238) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013707411) (lf 1144021519279570988) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 112161863598126) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1130534363923857512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 130855037943876) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966579343) (lf 13422362691) (lf 14966579343) (lf 14966579343)) (node (lf 2072765) (lf 8265060179407863906358) (lf 2072765) (lf 2072765)) (node (lf 843843) (lf 1152999579327774732) (lf 843843) (lf 843843)) (lf 1157563658807279808)) (node (node (lf 127555698196616) (lf 7527055295275178770462) (lf 127555698196616) (lf 127555698196616)) (node (lf 98531217821732469624815622) (lf 8855446079352376918102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621357445551800420) (lf 1153030366190682132) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 9297978755151535980574) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 1130504670667014152) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 7969822184643240591382) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 109962706092076) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 2056240) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 140750776483888) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 8264961099116549947444) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 6124994647185017716744) (lf 1007711) (lf 1007711)) (node (lf 2089211) (lf 134154915053656) (lf 2089211) (lf 2089211))) (node (node (lf 12148121765) (lf 1080981565829988387) (lf 12148121765) (lf 12148121765)) (node (lf 17114325167) (lf 8855355995265201438784) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 81373390077966) (lf 7852597349) (lf 7852597349)) (lf 3522833))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 9371864810638310735902) (lf 1433647) (lf 1433647)) (node (lf 972888033719779464) (lf 16845488142) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 59930162339885) (lf 1153052356557783062) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13758734477) (lf 963877533244899358) (lf 13758734477) (lf 13758734477)) (node (lf 134702322573477) (lf 131952938975276) (lf 134702322573477) (lf 134702322573477)) (node (lf 134154513055892) (lf 16845930564) (lf 134154513055892) (lf 134154513055892)) (node (lf 140753663525096) (lf 107764488110136) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5972877333) (lf 1135007169977540662) (lf 5972877333) (lf 5972877333)) (node (lf 94905178124558540946620442) (lf 9298077846437966217268) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 1071931485487235080) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529086) (lf 17181884534) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10847144912192639614982) (lf 1144037461594194016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 9372081002112122585152) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1153022669206519822) (lf 16443547845) (lf 16443547845)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 6641611587432091074604) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 1130494776001740822) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590573) (lf 130852890460196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739465) (lf 864785690951942188) (lf 1006739465) (lf 1006739465)) (node (lf 65424767508503) (lf 9371765740242601426990) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 140754334302278) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 17181376568) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1548437) (lf 13087801408) (lf 1548437) (lf 1548437)) (node (lf 4094074925) (lf 7527136373262611120182) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 127552476479496) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904033)) (node (node (lf 12416508041) (lf 6420241643651337650206) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342661) (lf 8855401037858544992332) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 9932505108) (lf 16577798375) (lf 16577798375)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3228023) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 7084369473998944649260) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040681615) (lf 1130504672680280102) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 130853024677926) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 878307492130979886) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 8855401021365870575662) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 1130537662727225452) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 118760544075846) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15101075615) (lf 1144024269602144328) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 8265105215404137693238) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 7181017131) (lf 95668115193886) (lf 7181017131) (lf 7181017131)) (node (lf 13490512007) (lf 9298239994716249522262) (lf 13490512007) (lf 13490512007)) (node (lf 1621357445551784008) (lf 135249863294996) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 8855301933377975222302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12101532535098123534344) (lf 1130522262853320712) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930667) (lf 9076680872263355498518) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 909820592747806859) (lf 878296495940796446) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64324987412517) (lf 8855355984270085161004) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449555) (lf 17181925424) (lf 16443449555) (lf 16443449555)) (node (lf 1657386792662171696) (lf 15972810800) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118209782145171) (lf 1144013272338382900) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 9371765743541136310324) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 82472499068936) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 130857453863016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15369412773) (lf 14362001475) (lf 15369412773) (lf 15369412773)) (node (lf 11806208975238779568176) (lf 8265105220901695832128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 1153003977508569102) (lf 7315693637) (lf 7315693637)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 9298122870339612098590) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296242312) (lf 1130538755930636302) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873101) (lf 11006246948) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080497671) (lf 1080971123556745246) (lf 2080497671) (lf 2080497671)) (node (lf 134702591025301) (lf 9372080991117006307372) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1130533261996294212) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 1153029269094957112) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825377289) (lf 900827140743299136) (lf 3825377289) (lf 3825377289)) (node (lf 2056381) (lf 9371909858729212428340) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 7305739390291907379208) (lf 8523603999) (lf 8523603999)) (lf 141304358953199)) (node (node (lf 15503581351) (lf 16107724912) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 118756785979406) (lf 1892455) (lf 1892455)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 131404458746023) (lf 8855220876281263800364) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601103884) (lf 1130511268676403222) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298240007368016167084) (lf 8707836070477622345764) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225005487863463944) (lf 1008900885470511148) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 65424633159703) (lf 8855301942174068244526) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 16846258284) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549813) (lf 1153052358839484472) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551816850382935736334) (lf 918844280247222339) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802136) (lf 135249057988616) (lf 193520556802136) (lf 193520556802136)) (lf 141304224686273)) (node (node (lf 15637880997) (lf 7895981169550786134046) (lf 15637880997) (lf 15637880997)) (node (lf 15369609413) (lf 8855446073854818779212) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 7969822183543728963604) (lf 16040911047) (lf 16040911047)) (lf 3424565))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703085) (lf 8264961094718503436332) (lf 7583703085) (lf 7583703085)) (node (lf 16040845455) (lf 1130522264866586662) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 891813885987192880) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220755) (lf 1080959579020197934) (lf 1220755) (lf 1220755)) (node (lf 135802505322647) (lf 8855446057362144362542) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 76974940848136) (lf 6510288969) (lf 6510288969)) (node (lf 140204310192311) (lf 134153707094086) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 8855446061760190873654) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 9395634188) (lf 1925351) (lf 1925351)) (lf 3416479)) (node (node (lf 11611234443) (lf 7896017198347805163550) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 131956428636256) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388489) (lf 1153052356423565332) (lf 132506789388489) (lf 132506789388489)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 9371756724247253647390) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 9372081019704308629600) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 828744798566744086) (lf 1925227) (lf 1925227))) (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 3691405331) (lf 7896071249239915102252) (lf 3691405331) (lf 3691405331)) (node (lf 130856783495310) (lf 1130538757541249062) (lf 130856783495310) (lf 130856783495310)) (node (lf 16040943791) (lf 1071957873766367280) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 1144009973803499566) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 9298239972726016966702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 1152999579059339272) (lf 123159866687688) (lf 123159866687688)) (node (lf 1112522164304265398) (lf 9076770970644182138950) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 13690830915) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 9372026953419035902006) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315)) (lf 3383707))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 8855337962174994251806) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 1130537656284774412) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930661) (lf 127553416003606) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5167751181) (lf 864780749256523806) (lf 5167751181) (lf 5167751181)) (node (lf 93089501971846011145191444) (lf 117659287601196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449541) (lf 1130531062167699512) (lf 16443449541) (lf 16443449541)) (node (lf 141303419363561) (lf 140751984590896) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 819742003734659206) (lf 918834390481076278) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499739) (lf 9371810779537410097204) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 747672308155727880) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 134156257230956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113556504708) (lf 1080987068958376032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187618913452080) (lf 8855446067257749012544) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 828740400520232974) (lf 15906709733) (lf 15906709733)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 9371954882630858309662) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 137998641790996) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 107763145932836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480971) (lf 1134993975838007326) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 7084369475098456277038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 140750642700356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1153030368606601272) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056275651919880) (lf 1008913531800387648) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056371) (lf 131953475846196) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 107761266884616) (lf 17114587351) (lf 17114587351)) (lf 9445881521099734106334)) (node (node (lf 127005875364007) (lf 16912769148) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755778) (lf 131954818023496) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986864231) (lf 6789077440436839301140) (lf 7986864231) (lf 7986864231)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 7084360466799689891884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 129756131049668) (lf 1130534358420930582) (lf 129756131049668) (lf 129756131049668)) (node (lf 1957999) (lf 1153022670817132582) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 109962840309806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 1130531064315183192) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 118760409858116) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12819095703) (lf 1008916274136809539) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 109963377180726) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1153049057083326472) (lf 843877) (lf 843877)) (lf 1157564759124213952)) (node (node (lf 127554490237064) (lf 9371720695450234617886) (lf 127554490237064) (lf 127554490237064)) (node (lf 56630687899719) (lf 9298239989218691383372) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 108861583835156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 8264961087021922041886) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 139654889193596) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 140747555078166) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 9371810775139363586092) (lf 16308936883) (lf 16308936883)) (node (lf 1761491) (lf 138001057775664) (lf 1761491) (lf 1761491)) (node (lf 17114718383) (lf 140750642249776) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691241495) (lf 918833285130903604) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558581) (lf 9372080992216517935150) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 81372987424776) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 127557845188696) (lf 1040507) (lf 1040507))) (node (node (lf 10773348923200854310916) (lf 1135019269370642508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 109964048269376) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440913))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674252) (lf 8855355976573503766558) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 1130504671069667342) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 17181098006) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11610988677) (lf 918823944785068062) (lf 11610988677) (lf 11610988677)) (node (lf 101716973740181) (lf 123156845821996) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154915823812) (lf 140749836845083) (lf 134154915823812) (lf 134154915823812)) (node (lf 132507124990184) (lf 140753863868464) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870386419851398) (lf 12214362166) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516123) (lf 8265060178308352278580) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 828737101985349640) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703804) (lf 17181818990) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10846928735012479320070) (lf 15033983072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17248559289) (lf 9372026958916594040896) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 101164599672846) (lf 16443613413) (lf 16443613413)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 91277957880799342247591950) (lf 138549069316126) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 16845537300) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 118758262374436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222791) (lf 783720904101576748) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 8855256906177794457646) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1130531063107223622) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329300533) (lf 130854232637496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 253979) (lf 12885426211) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 139650057355316) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 9076689871766028861448) (lf 17114587295) (lf 17114587295)) (lf 141304359002353)) (node (node (lf 12416508069) (lf 17046683715) (lf 12416508069) (lf 12416508069)) (node (lf 11953940561512599404548) (lf 139651399532616) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 90169885884436) (lf 7986798631) (lf 7986798631)) (lf 3457325))) (node (node (node (lf 13355786375) (lf 3342709) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 98967589650476) (lf 3288719405) (lf 3288719405)) (node (lf 129756131000460) (lf 16845668388) (lf 129756131000460) (lf 129756131000460)) (node (lf 69826438291503) (lf 1153030367398641702) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9298077843139431333934) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 1130537662458789992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798732086116386390102) (lf 134153572876356) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 999903581552427150) (lf 13423370312) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 8855355989767643299894) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 81373255860236) (lf 942147) (lf 942147)) (lf 3162371)) (node (node (lf 1400875) (lf 7895990176750040891422) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 123159664394326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040712) (lf 118757188632596) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 9371765731446508404766) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 1130511267736879112) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 9076626829067826954262) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9371846803936382615596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 138004279394352) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 14496235568) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517546408279781031942) (lf 13087703092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719541) (lf 8855256909476329340980) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 675614714117668872) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 135254426697816) (lf 2056435) (lf 2056435))) (node (node (lf 11611185285) (lf 1080981571400237142) (lf 11611185285) (lf 11611185285)) (node (lf 17114325151) (lf 112163071557696) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 6124994650483552600078) (lf 7047258181) (lf 7047258181)) (lf 3391763))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349415) (lf 8265105202209998159902) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044945627757707400) (lf 1130531059349127182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 1153056754604359702) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 1008895937332641822) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 9372026947921477763116) (lf 134702322573461) (lf 134702322573461)) (node (lf 134154915709076) (lf 972885277557686299) (lf 134154915709076) (lf 134154915709076)) (node (lf 1990771) (lf 7969876246530466807864) (lf 1990771) (lf 1990771))) (node (node (lf 3825393673) (lf 1144014371850010678) (lf 3825393673) (lf 3825393673)) (node (lf 1564861) (lf 8265105214304626065460) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1107960283043069960) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 1153055660595642472) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120685952352403462) (lf 1144037463741677664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 8265060189303468556360) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 107761669537806) (lf 16443547813) (lf 16443547813)) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124496039062568972) (lf 82471626866710) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307497500845) (lf 134151425392676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3288457229) (lf 900827139401121836) (lf 3288457229) (lf 3288457229)) (node (lf 30239992635415) (lf 7527136368864564609070) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 16846094424) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662517) (lf 9076770962947600744504) (lf 16443662517) (lf 16443662517))) (node (node (lf 1548429) (lf 1144019869408149568) (lf 1548429) (lf 1548429)) (node (lf 8389107765) (lf 7896071254737473241142) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 129751499767816) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904001)) (node (node (lf 15637880999) (lf 6715389548831227346974) (lf 15637880999) (lf 15637880999)) (node (lf 15369576645) (lf 117661435084876) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 972858889278455828) (lf 15638257863) (lf 15638257863)) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 7583703087) (lf 7379517379178834346028) (lf 7583703087) (lf 7583703087)) (node (lf 16040845511) (lf 1130511269750145062) (lf 16040845511) (lf 16040845511)) (node (lf 132507192090799) (lf 134151559610406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941843) (lf 918829992434565166) (lf 3556941843) (lf 3556941843)) (node (lf 135801968418967) (lf 117659421818926) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 1130538762373087342) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 127556637229126) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843393) (lf 963882476215304227) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 8855401025763917086774) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 7969732107153134878732) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 3154468875) (lf 9297942726354516951070) (lf 3154468875) (lf 3154468875)) (node (lf 127008023060679) (lf 9372026971011221946454) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 17181081620) (lf 132506789404873) (lf 132506789404873)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 105563719991326) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 1130538755527983112) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722712141) (lf 1153029266813255702) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1155085) (lf 783715955963707422) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 112161729380396) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352149) (lf 1130511270958104632) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792662138928) (lf 16375513136) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 100615985488007) (lf 864791194952532022) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897460) (lf 8265006135112823734324) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 7969669054559328321544) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 134155988795496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15369281669) (lf 14362894422) (lf 15369281669) (lf 15369281669)) (node (lf 11806208975238779568176) (lf 8855401031261475225664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 90169483231246) (lf 7315693605) (lf 7315693605)) (lf 3277079))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 9371909846634584522782) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 140754333843470) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 972867685371478052) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154239495) (lf 10940039198) (lf 3154239495) (lf 3154239495)) (node (lf 134702322458773) (lf 7084360467899201519662) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 1130534361507938372) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 108863999754296) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972860937) (lf 918839882200670272) (lf 5972860937) (lf 5972860937)) (node (lf 1564851) (lf 8855446060660679245876) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 101164197019656) (lf 15101321431) (lf 15101321431)) (lf 141304358953183)) (node (node (lf 12282290311) (lf 1135039055815114819) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 9298122893429356281928) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 129751902421006) (lf 7449944167) (lf 7449944167)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3309935) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 1130512368188047382) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1153049058962374692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 149534520999944) (lf 1008913530458210348) (lf 149534520999944) (lf 149534520999944)) (node (lf 93694038668630720082395158) (lf 105564793733166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 16846274670) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 1153056756886061112) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960965571011592206) (lf 918844288233209928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581245) (lf 9298023804341949300790) (lf 1581245) (lf 1581245)) (node (lf 15101321433) (lf 17180983304) (lf 15101321433) (lf 15101321433)) (lf 141304224555201)) (node (node (lf 15637717129) (lf 8264916051025648255006) (lf 15637717129) (lf 15637717129)) (node (lf 13758931077) (lf 123158993305676) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 1153022669609173012) (lf 16040911015) (lf 16040911015)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 7583834161) (lf 100067101294636) (lf 7583834161) (lf 7583834161)) (node (lf 130856783528134) (lf 1130531060959739942) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735727) (lf 12348489776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147925139) (lf 11678277678) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 1152998479547695112) (lf 15101272279) (lf 15101272279)) (node (lf 135805189939383) (lf 135253218738246) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 1080976068271767587) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 972854491231944716) (lf 1990887) (lf 1990887)) (lf 3449251)) (node (node (lf 15772000427) (lf 8264952079822667284510) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 9298240000213807661152) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 90170020102166) (lf 16175145189) (lf 16175145189)) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 7084369466302363254814) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 138554572243056) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 10066722838) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004101) (lf 3473789) (lf 13490004101) (lf 13490004101)) (node (lf 7717969971) (lf 8265006130714777223212) (lf 7717969971) (lf 7717969971)) (node (lf 1071978770662473870) (lf 140754334040102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 1107986671322202160) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 819754092724666420) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9372026949020989390894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 5534689829625983565832) (lf 778333) (lf 778333)) (node (lf 1144050110474928310) (lf 1153049061244076102) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1351717) (lf 13691805772) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 138550679928886) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 118756651761676) (lf 1925283) (lf 1925283)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 109961766567966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 1130485979371716622) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662989) (lf 129752439291926) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11610988683) (lf 878307491057238046) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337380) (lf 9298122878036193493036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564237461) (lf 1130534360702631992) (lf 14564237461) (lf 14564237461)) (node (lf 141303419347177) (lf 140753058463792) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963857191810515078) (lf 963877534855512118) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007677) (lf 8265042163909842763828) (lf 1007677) (lf 1007677)) (node (lf 137453853360330) (lf 7305658325498614562824) (lf 137453853360330) (lf 137453853360330)) (node (lf 1153060609606975724) (lf 135255768875116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1368103) (lf 15033172003) (lf 1368103) (lf 1368103)) (node (lf 12953575609) (lf 123158187999296) (lf 12953575609) (lf 12953575609)) (node (lf 16443580645) (lf 9529851918) (lf 16443580645) (lf 16443580645)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 131951999451166) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 1130504671472320532) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 108862657576996) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222795) (lf 1135014319085289502) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 7379517380278345973806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 140754334285892) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 118759604551736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056277933637652) (lf 1080969471201902627) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056363) (lf 9298239976024551850036) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 7969876220142187741192) (lf 14967038111) (lf 14967038111)) (lf 9445881521099733975230)) (node (node (lf 127005338427527) (lf 16912449603) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953832472922519257092) (lf 9298239987019668127816) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927751) (lf 82473304375316) (lf 7449927751) (lf 7449927751)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 7527082324569524437036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713499443340) (lf 1130538756467507222) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856929839) (lf 107763280150566) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 82814444134824463330082835) (lf 13087637548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 7896125293534955274286) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 1130538760896692312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 65428660084791) (lf 127556503011396) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14966579351) (lf 1080973874818842696) (lf 14966579351) (lf 14966579351)) (node (lf 1548461) (lf 9371846809433940754486) (lf 1548461) (lf 1548461)) (node (lf 876645) (lf 6789041407241773760524) (lf 876645) (lf 876645)) (lf 9482770506746634698944)) (node (node (lf 1044936279761125512) (lf 6715398556030482104350) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736550504451858498) (lf 138552156323916) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1908841) (lf 7969885233938512265236) (lf 1908841) (lf 1908841)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 8855256897381701435422) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 7305739397988488773654) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 7896107278036934131756) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 138001863180336) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017710) (lf 13288128560) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 963869282075697204) (lf 5838725143) (lf 5838725143)) (node (lf 3825655861) (lf 7084369478396991160372) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 7969660047360073564168) (lf 778323) (lf 778323)) (node (lf 1007723) (lf 129756868477016) (lf 1007723) (lf 1007723))) (node (node (lf 10773348927598900822020) (lf 1144026466477916236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 7896125303430559924288) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 17181016076) (lf 1876069) (lf 1876069)) (lf 3457297))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 112160789856286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 1130511268139532302) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792429645) (lf 9076770944255903072278) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13758472325) (lf 918821190502998046) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025331) (lf 9298167914032467279916) (lf 134702591025331) (lf 134702591025331)) (node (lf 118761350267028) (lf 140754334187576) (lf 118761350267028) (lf 118761350267028)) (node (lf 140753663541484) (lf 140753998102576) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675913) (lf 13087719478) (lf 1543675913) (lf 1543675913)) (node (lf 1007679) (lf 8855355988668131672116) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 9127198728) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 135256305746036) (lf 2089087) (lf 2089087))) (node (node (lf 10847144912193109418018) (lf 1135030262339436640) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231151800) (lf 138551351017536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 8707691943194918322190) (lf 15906676933) (lf 15906676933)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 139648580960286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1130531059751780372) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 127554355527716) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745353871) (lf 810742495423397932) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 100067235512366) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 1130534361642156102) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675403390463279156) (lf 134152767569976) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 221203) (lf 12886237248) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 9372080995515052818484) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1153030365385375752) (lf 1843297) (lf 1843297)) (lf 141304359002337)) (node (node (lf 11208532105) (lf 17047249022) (lf 11208532105) (lf 11208532105)) (node (lf 13758963909) (lf 9372081006510169096264) (lf 13758963909) (lf 13758963909)) (node (lf 6912794663) (lf 747678905225494548) (lf 6912794663) (lf 6912794663)) (lf 3522861))) (node (node (node (lf 10134610055) (lf 3162487) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688749) (lf 9297969755648862617644) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681671) (lf 1130537657895387172) (lf 16040681671) (lf 16040681671)) (node (lf 110621361578709332567834670) (lf 118758396592166) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 9371864819434403758126) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1130538761970434152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798700558169410289718) (lf 135253084520516) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1581215) (lf 1135017065582231619) (lf 1581215) (lf 1581215)) (node (lf 4362592311) (lf 112162400469046) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 82472767504396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 3154485291) (lf 8264925058224903012382) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 9371954913417183887446) (lf 14430052551) (lf 14430052551)) (node (lf 1621353597059760200) (lf 127553281785876) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 7527136360068471586846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745161) (lf 1130512367248523272) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1153022669743390742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7896125292435443646508) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 138005219033136) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 15570108464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488019) (lf 1135006073083625524) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 100067638165556) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 6789077433839769534472) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 17181638744) (lf 2056427) (lf 2056427))) (node (node (lf 15369347237) (lf 14362001443) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 9298077853035035983936) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 6789077437138304417806) (lf 7047258149) (lf 7047258149)) (lf 3424531))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349391) (lf 8855401012569777553438) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262138234951729288) (lf 1130534357884059662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 91270471270436) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 138550008840236) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1130522266879852612) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 8560172056890246201400) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877321) (lf 900825489529700416) (lf 5972877321) (lf 5972877321)) (node (lf 1548467) (lf 117659824472116) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 140746615554056) (lf 8523604055) (lf 8523604055)) (lf 14093884496544365527102)) (node (node (lf 12282355879) (lf 16107462768) (lf 12282355879) (lf 12282355879)) (node (lf 680003) (lf 112163608428616) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 108861181181966) (lf 15369543845) (lf 15369543845)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 7895990184446622285868) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153036) (lf 137998776008726) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127393965) (lf 135250937036836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288457225) (lf 918841537910636588) (lf 3288457225) (lf 3288457225)) (node (lf 65424633258023) (lf 7896071250339426730030) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 15570108443) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 1153040264211398712) (lf 16980549861) (lf 16980549861))) (node (node (lf 12617678988) (lf 1144019866924638272) (lf 12617678988) (lf 12617678988)) (node (lf 8389107757) (lf 8265006136212335362102) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818524) (lf 130851011411976) (lf 193520556818524) (lf 193520556818524)) (lf 141304358772929)) (node (node (lf 15637733513) (lf 7084324430306089467934) (lf 15637733513) (lf 15637733513)) (node (lf 13490495621) (lf 9298122895628379537484) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 140747420860436) (lf 15638257831) (lf 15638257831)) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3277175) (lf 13355901063) (lf 13355901063)) (node (lf 4362477613) (lf 7527091331768779194412) (lf 4362477613) (lf 4362477613)) (node (lf 14966907023) (lf 1130512369261789222) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 17181229094) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243022085866012676) (lf 1008901984982138926) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015642742935) (lf 9298122879135705120814) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 140754334629998) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 129755660517446) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15033958558) (lf 963882476215304259) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 117659958689846) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 91268860657676) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 7181033515) (lf 9371729702649489375262) (lf 7181033515) (lf 7181033515)) (node (lf 118210990497927) (lf 138552827412566) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175145191) (lf 1153040261795479572) (lf 16175145191) (lf 16175145191)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 9298023791147809767454) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 828739301008433164) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 108861718052886) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3020005387) (lf 878297595452440606) (lf 3020005387) (lf 3020005387)) (node (lf 64325255864357) (lf 9298077842039919706156) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400389) (lf 1130512370469748792) (lf 16443400389) (lf 16443400389)) (node (lf 1657386792527921200) (lf 16509747248) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 118208171532423) (lf 864791188510081078) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 8855301945472603127860) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 1153003977105915912) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 135255500439656) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413499013) (lf 1135024766928781398) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 117660629778496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 91268994875406) (lf 7852564549) (lf 7852564549)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 34637904994319) (lf 8855446048566051340318) (lf 34637904994319) (lf 34637904994319)) (node (lf 7181279307) (lf 1130493676355878932) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639757) (lf 140748494602276) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154370575) (lf 10603749406) (lf 3154370575) (lf 3154370575)) (node (lf 6936804533563976614036) (lf 7896017207143898185774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1130537660042870852) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 7969885253729721565240) (lf 16443662515) (lf 16443662515))) (node (node (lf 5973155861) (lf 963875884313002048) (lf 5973155861) (lf 5973155861)) (node (lf 1564843) (lf 123157382692916) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 7969822176946659196936) (lf 1843423) (lf 1843423)) (lf 141304358887647)) (node (node (lf 15503646887) (lf 1135039060579942512) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 9371909869724328706120) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 130851414065166) (lf 7986815079) (lf 7986815079)) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (node (lf 855780147877691534) (lf 9297942734051098345516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 112713566560397) (lf 16845553686) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 828753594659766310) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 149536802717708) (lf 1080958479508570156) (lf 149536802717708) (lf 149536802717708)) (node (lf 93696104730989123407855654) (lf 9298023799943902789678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 16846323828) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980596) (lf 108864805060676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960982613777399830) (lf 963880277192015939) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980123837) (lf 9371810780636921724982) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 9002983960264349253640) (lf 17248821471) (lf 17248821471)) (lf 141303419248833)) (node (node (lf 15637880969) (lf 8855211861385427648542) (lf 15637880969) (lf 15637880969)) (node (lf 15369543813) (lf 9298167931624653324364) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 107762072190996) (lf 16577781959) (lf 16577781959)) (lf 3408183))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 9297978762848117375020) (lf 1466419) (lf 1466419)) (node (lf 122059348295822) (lf 1130533259983028262) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194287) (lf 972878680487821360) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 11677491246) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 9298167915131978907694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 639585917098639368) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280365782) (lf 17181491270) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1351843) (lf 1080976068271767619) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 9298167919530025418806) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 140746883989516) (lf 1892547) (lf 1892547)) (lf 3482023)) (node (node (lf 11745452171) (lf 8855247890182446678046) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 9372026976508780085344) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 1153011674626949142) (lf 15638241481) (lf 15638241481)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p38110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x434672690cf82823902866c3b30b9612e41f5505d9c6e05ec82e8e3b04761a64865d0930361432624684f0a18f396426a90c58ac21412849d0930f8d430e2538dcca18304f46e650bf82220faa84bc87f212d42f609a8dfca17720b43e250b98ac2396285bc5d90e76412485ac5830d1d134e2c885ee899b134c2668526a15f42bc2f750b38bde42c61f490afa0362122856c165069142ae11e81b0a1530ec42cf83caa14f1fb440683e8a14b050472650a38e763962277c7010d061632276c4ed0a3613ba850c48d09d5427e35d85b30b19427623c8e52a13704bc06c8dcd213305446b950978ffe0f2a84ac2db2109424e3f6884f0bd542462e584bf07d50c1e2ef806d08010c16182833d060d023601f905480b7016c046800aa10b05ec842508f8e4a3edc32c508d82560044044478790ea1e1a845c4d708014226008800d0249421e0068126a10b170c03081b28593066408282c585920cdc1625083829a1c3429983810e6a3d140af48718a860fbc27346ed8ade1bb441f887f10e142062a4867b0e893e561c98f948cc704b4591835714c904b61a8834d069e29ba094c12d003204a232fc44108fd15ce33185730cbd41fe385852d014a400431a821720fb221c3e6c8670f9941ee242847d012e03423e7c7fb0f9d41e62e085eea0ef201481d507583de093a839c5b7034941c617e82ef03c541be2508526a0db1aec36f506b8d7616cc36f5069822e03b4163831ca0cf02946c55065871a0e440e5506387160bfa830c0e9024d417e2b885730d1d41762e085c31cd1416e35d9048a0b3040c1615057811e034282ac08f01691c1e38987110ec91c0e381857d0e0d414e74c8e9b0d263a5a828c181209f17840e5504d870a3e623f5c3330ff61faa825c2e11127224c3f0c87b0fc141262ec873b0e01411e24b80fb0961411624786c6a087060c0fd8028a0831cec347503f85a206ca81ec01b0b1940ee2e783e987660fa281cc3b300ca0faa81bc7b710b621aa81ac289069140ce0c085dd0b1940c629f847ea05f019c807502d8bda40ae0d890298ff22122654c1f904bd3146654829d18a13d463858f50a04f1a34068847ea04b163438a86c10a4d408e00587b110fa1db2441c37107391dee441877b10621552810c3510e39407e295871a87930ec41e4501d87660f9a80dc87d100906360bc818c8e3b1c2c38e501980d2022280bc1e303d606e4044471b8e161c6a80ac70b06aa1c7235ec7150d79404e39f8fda8d7b1af429350118b2a10442f7500f83f20254068500d8db61ca2805c54d072a1d227fbcff70aa940261e78466a00f1c4c2a286fb0e8d40160a68379021a057a7e8c3711fa1400e36b86d10b1940061ab86350e413ffe1a8852b1ffb14c47fdc5571fef0e84395c83710721fda285c713071215043ab87470bb20d7c395860b1fdd116e2a08ff688ab1154285845a9ff314b43148f509fef1c4c3ab8ff587121d227f9c539029a043c0ae84c51fe31df43d44fef8e221ca439586bb0b5a16323b9c00b0ee61dc27f6c01f012604ac7f5c4df0a4d3fa62ab87371fcf3d0c4174fe590661e8643d87a09fc70e4c3a54fe18d2e16f42f84fdf8b2e06327eec4d508013f6e24f85269fb30bf47dd4fd7812a094c0684fd585220d227e9c28906013f3e0b18fcf01a13f461a883a09f9f007c0934fcd8ac205da7e5c0e902551d2e389874a9f930ee40bf805100513f1e24685269f873f0c2f74fc589ba149a61bcc370a4d3f0e3d9884a9f8316dc02883e09f7f20b44004fbd82c6049400f80d08f6721fc3d94fbb8d761c123ddc0eb06911de63bc87ba9f733e041e548238676055a3d2c8230f493ede22084669f3f3e7c3d24fb58cca09923c2c7a50f0a3ece41785569f6338341d68e049f5f1c4c0e585dd0bc21d2a7d6c68d1f493eae0c081ca9f5303b40924fa781d204927d2c44109053e8e3468fa1819e09927cfc88f105d3e7608080fb00513e6e0678f9983f209927cbcf870aad3e5638985490d1a1d227c9c1810bc6072a7c8c48d09653e3e7c7874f0ea62f927c7cbdb0e9a2f7a3cdc85b0f35214e43a88529f1b0d947c5c7110e553e2643f87fe903f223c40f47cb910a1f2a7c3cf4d1061208e4478880904320e4411477d8efa20827c2c801105a1ee27c1c35b1ee93e063ff887f10953dfe305865a90c3218434d4f7d83f20982446c5d30c0519560fc8655032e08a2432c5d90e012186446888f10c11dfe3bf88649ef70c247bcc34304d13dde0c1818506913dd60fc822c9ee71c441b486570e593d761b78f5c9ee33d7c1cf4f6f9ebe0e723c8c7f701be1e063c087909edb064c1b082268fb322143ec4f6b877a0efc2934f6985563d8a7a7cf4f0d3d3d9e31582169ecb0a247b1c1f906c20d227b0c0f3028d3d7e7a687f09ebb0a04170483d8f621fe643e87bc8f071e0c3fc476f8ede20f42b747d390ce1f4a7adc393070a1d8a7acc24f10c21f4644787d09eaf03a40144f55891a12c27a9c19903cd3d4634d87211e9f218c7a6c88511053d2e0a6827d06e60e840b08f498fde3d1e44787a49e8b22543d6c8390f593d0e447888c9e830d841144f3f8ade212443e883c9e7b0e84446888f0fdd3cee1958216874b362c6bd86951b190e8e1d2831f0745156e0a6853506e6057a2acc55b0a0e156279cc31106de0e8a79bc44708f9) (ReplayFast.packedGroup 6 0x39340e584a71b9a38ec097911b1bf9121622085268903120428e84848397391c0168e4f03961334726840d224f077c690480990b620241f6510590ea2162266ce4f03be1332436c20d0b36113c31b44cd9c9e00b469084091c8a16a41dc8e3b080631b443680d91ae6012c1f0849908821334882852690db00b42048e45094e37340978dfc8397391c0e5886ca24700b483bc403011121b601684031c9a1014722840d218634820e5c1cb1c8d0bee33887c70fda217a0e5c02d080638ec0e58d21224e072c690802d0806445c72782fb0b4e39542d4858f224641dc71b8e4100ca3734150912b1cae40fc35b87c70d9e1fb4436512b89b212cc248912982c6049a17dc1cb1a4238ec016840305f6449e8678d9c85f7072c690802d0806445c83b81cb1a42448c71b8e4100ca00b42018e4f18da430c17d8e57207e1f1c3f6880d011200440b185cf00ca0ecc0939125896e0fb217dc5d309b2180c28282fb0d761b0425942fb8e0a1bfc17d87530a821d2433e8fcea247072c69091219c8200b420191151bf9447e88b8dcca23b395c25f83eca19f035486d8d72a187011404441cb805a102472281cb1c8141de86190771c99430e0168e4f081a075c69050779c9e390483b802c8fcb223c3f28332a0ef075c69084091c8a072e09d90c2805b00b483b80731b3a01b40e58d20a13317548675077805a393c83b81df005a348484c8e3b223701bc88cc0d71b39444672986071ca143660bd90d8a13334846fe812f1b9a38ec06c9098a1c714fc2b150e18d761bfa85ec3ad1f2941de83b80671b3a01a46fe8e4102623734852ce3b01aa426283bce411c8e348483b90a4a17712ec85d50779c82014c85e80751c6e43841d9813b1b9a41dc43e87fd21c543e62d2860b0d421972871c5cb21c542ee1d985cf21f2200616790e4805b393c0168d211002077c2138e412176422c885ce4d2222022285dcdfd1c82109c88a4801805a348472781df1c8e390488c8dfd0766075c71b8e3b02f601942e790bb011210bc885880107d6202c41687c521ca06c4165823b21ba3e9a400c4b71c6e019407488010255442e720910b1c9942ee2e7806502f6003c008803f1ae603546ce816301a2049481d8233059642ec405511980c60ecc0eb8e370b9e0b3c87287c70fda20341f584bb1c9a10bc88ad1150111445e0208088a22b0104889c1311b99443e032910ea2230104885c13f1b99435603290d5207d43e686883eaa17742ec0da50e98a42147427350db807e0222214d0db1ca500b672790e9005a43e46fe908b0851440e16781b2a1a70ee4025910a805b391c0168e3a8b97129c25491031c8900b606c8d73005a10a6726813d21a500b606c8d7301ae36740168c6d222239040ea8e370b96395c2148e450b3e39542548dcd025e37f40b184d905de04a2888c13b21a5443e86690d1207f05ec81f510d826a05046fe908b1c9918de3038636a20f1b0c380402d80fe00b4874cd7301b238ea016c02d1b3a072e06b8e3a805b00b472381cb1cae43a471b85cd02f631b487c8dfd02c6415c119847108ee06c43df887f0ffe422c72690ef027a39148378dcca11717541dd908aa1f304bc86950f78992149a874c02d1c8e17541dd90e903aa39040a08e4d2117108c84550e78052201e2488526805b00b44038e36a1230ecc16d909121ca434685d880a900f072c72b85cb1c75200616590d521c9172e0bd85cb00b2035c6ce8801101620b43e290e503620b2c16d82331f7a37f2016c1cb1cae016471d80d91ae62004403887f0ffe434401690d382a23732868c3b321a243e487348018b960fa20e5c1cb1c76035c06c8d9d1ae6441c72390d31c6e05ec02b90f7221a39148778801105a1f140d885c9213944361dd85a50096107c885c46307c1434e8838e471fba393406b8d9d21a60bf4272910aa20f441c87380d71b3a429409a8dfd05fa136488550f588be149a867c5a921e9072e71d80d71b3a072c7238fdd1c9a433c09b8dfd09ca0bbc885c163025144262a185268397072c8838e3aa1f304ec87c51079c6e01f406b80d903c236746b991071c9a173c02b817b221208cc0d890d5a1aa1f1a884d05702c6434a883c0d91ae6035c6ce85cf00ae05ec63690e108523914884910b036208cc883510b8766425c3df51079f7a441a884c2ef220f426c6fe4429877216a4214804b07c2117c24c852709a244162ae85048397072c7238fdd21a143c61d883ca9fbb0eec2e984231fb942f685e8e40839738ec06b80d91b3a072c6b9466f836e1c0a0e5ce3b03aa390472885d30cde1b0c0c08c6d21e2072c12990d784b205541a4466f9cb201640c090f10396435c38090490466202c3978e53105a181c34a85c710ba19ba853d0a70f8d440e2cf8e54a203016486650ff8d7e0d2217cc5490e950bce17982f9069143f643f883f0add21a6377886910df21f443750fb826e393287cd0e31b9943de71d823d0476394c23c8d9ca07f173481f50f5883e180a879c4b7059604aa878c2fd217943be1d88031079543b61008348a1d705ec2e682db036543a66fe813521cf075472050e582f6173c0d950e3894e0f2c72250e1806200b46e690df894e391286ec1631b39436e3528e58a1b308ec0d850d787661c1482484b71ca6171c1f550d58fda203481d50d183aa4342869c1371bf9)) (q (ReplayFast.packedGroup 6 0x1814030803300da433a08ac60500c200cc036802d084a1dc472b82db1c7642143e387c30fda216c427879d1eca396488f80e5022a05641d68fcc9ecb00b43028425221a01b41dd85c3096e10042ed8e531c9f1a5c2f548059bfa38dc0308e4f080639043028e3700c220140194e4f90d639346fe81391c8135ce33f86b090d737f4435860500661dc472b910d005a35cc2df9029212935ce30281d31c6d21ae0198dfd1c821814212880580da44523b8c4250776135418345cb8c1619621e5c15902ed00ce0168e470066393420583cb0b8231b471d902b1ca61dc46e69097027e391472085cb10fa21242f785f109a6393c72c858f0d22394472a8725075a182c32c876308ba404a2e5c0331c9a0f2c0168e3b0b9637f4723840b02f617041d990dc8ee318141e5802d0b9637f40348e470b8200cc726840b01d243cc43e88492231172e0168e470066393420583cb026620146e685930b2a431a019ce3b10d600cc6e6405b8b5e434a019c5cb080618140168e47080e391402290191bfa03941e5802d0c0a391c2e584071c8a0114201910d034e05ec2e083b30112019c6ce823b20ba06c472887bf0b5e434c43f8d730ee200cc02d486b805a391c2e5840721bd20160bd85c1076641e4424887d0f7a201485f81b290130e2c7b245cb805a443485943cb8796100c3028e37005a391c2038e4503a639042e0840b1c9a129c6e681311bfa129472a82a1221a0ecc72c85610a0a12dc26c8e570d6e1b3c404886a8797181471b83cb03a637347238e410b96393409c8dfd01d24334405882d109a44bc01645cb9b9a172c01690b3a166391a1e5c6051c6e074c720813f1c9a443485c83caa21b443401643cb805a391c2e083b30c0a41e4425884910fe21f43ff880507d612dc282842b1c8a00ec1e551338fda1f1a898c39102ed43ce0bd83b30f7a20140d990f307d544be2e09118a19b1814035802d081617041d983eb219a12dc72b82fd02550b9e1738348a1671704859502b82f63f8411e902aa25b0eb40bb512b888211a2893c605008a44960338088a1f7176487d502d82f608f434b902ca247182c79b50a78b82429a86ec7bd100a06cc0d883eb059608ec25b90dca12f00ec84b9010a05340a42f751218a964476220847ca1bb4374094511b876216541e55119a022393c863d0c71c89426e1d9909aa227111c32c509790960ec42ca9096a22305ec0d9510382f6170c881510d8b264432302c6051c75443672a8595094a391287dc73b0dfd413e03a818105fa413a86bc5c107d1431e2558e54a157031c014509b89760faa845c5e30bb638dc7298fe982f642aa7eec5c321b13ee62ca85bd0d2e17b2727c59320f134862e090b090e718342934605805a179c0f586051bfa07944398d2090eb08841a4487385d601d463680d701b236746b981631f7a3ea47eb90d68c0b426c6904031876200c47dc44c98d1a3f8a0e5c6990bd900b67278605224e393c0e585d5077600b42018c6d099237f403b84012116150c26e8e4d082639142d48fe88993132443982db1cae43ec43a8e3a899b1f1c2b787ed108d13260e5802d1c9e38ec26685a91c8a104c72684c91bfa20fe03b908a899300b47278e3b099a16a472284131c9a0ec42d28e510b4e39542c7887300ae05ec0e58c6d099201cc6ce823b035a1efc43f883f025e37347ee8e570b9a1adc2b786071ca611d623a846f093b12742934fdd8396393c26685a91c8a00b42098e4d0806431a264c02d1c9e13342d48e45082639341d885a51ca2169c72a858f10e6015c0bd81cb0baa0eec2018c6d08023f742a184c91cae173435b81b30f7e21fc41f856f0c0e4306293846f1ca5133672781cb0baa0eec016840318da133472684131c8a04dc6fe80770802150c26e8fe99fd2430242fc4770a4d1336439817b00ae443472b85cd03661efc43f883f005a100c72781cb0baa180c26680771bfa04bc6e684a9094e395472286b70b3e0ec488844cd90e605ec02b910d1cae17340d987c70fda217c01684031c9e072c2ea86030d220eec63684010a861324293847108de3674729823b0999443601684031c9e072c2ea90a31bfa21d487d50a3877601dc272840090eb393c0e58fdd00e64462439c8731c6d215e338856f10ae21fc41f48738c0a075472748598c0e19c442c887510e61bba302ce410396181403690a31c9a04fc89180411b99428e72781cb0c0a01b484591209fd3013c24283e08c0b18140f046b58a663fa2302ce4f03ae348472781cb00f2443472044cd8c0a19c2214c3830605072e72784cd1a42077c72381cb099a34840358e370b9e01a46fe80530766393c72088010f8e1fb440686b51c9a10a42e9911c8d6b072c03481391bf910a60e584cd1a4201a46fe8e411c7610a472284a7222510a60e584cd1a4201ac71b80691bfa390472385cf00a60ecc40087c70fda203488e81cb00a6391c2668d2100d237f40358e3710021f1c3f6885f101a019c6ce823b0b9e393c21485a51ca21ad472990a30aea0ecc89286fe8d6b181c34a86708853072c2668d2100a6391c0348dfd00d638dc40087c70fda217c3df887f107e019c6ce823b0b9e05ec00d801d076600b42018e4f0c0610a435a86bb1caa167c888c56f0c0b396435286a7222110a6348858d0c0a19c421444cd9c8e00b42048e45081a) (q (ReplayFast.packedGroup 6 0x43ce2469108a1cb200c3bc818ea1bf01942e78fe89f9b17447e650dd808602227c2c5a3031a3e1487850d38a863e92867c54309cd433601e90f0a197173c032823d1019431e32786ac84bb0974860c5dd1f5542fe0db80cf025142ee24b86c301e1426e031909a9fb317847ec50b984424236307908ca1670e0c1d750af8aaa1e5c41850a585120afa851c1510589427e14887bca13b08042c650978a36148424150938af61962848c54b02d9423e309908d8122080a2f4cf810bd1422e1d690858a9e05da840c4f717e141fe2208464a0e70e3c1a450698fe60e8a832c061220541760a8809aa08b406c3a4503b8d821c12816c5c107d21654857502b8b2a17ba814c4412011404e07e80f0a023164c2f7500d8d7643ea805c54b071a05b2803c335061140060228ff98b520f827fac67f09013fb608783ec9fbf01147eec06d01113f5e01d90a89f9f0a2c0784fcd8d4a180a7e0c5d321c117ce14780f08be30f842d984b08acb17cc2b285f09f7b16bc8954faf80da223a7c9c54d02d93dee222809a9ecf0e2c7bd4f6586860c227aecf8921e139667a3815e9caf11242414e5580ba3f72729c5c3036139462ca85ec9c9b176c2004e478e923916868884e9c831694301480d901a1d2271dc5930be538de2d783e09b9b146c290847e901b203489981b09b3b14fc32f4c6d8bc61002447c5d508012216074906890ff005c7f644ef8bb213ba43ec70b1ff121ee2e1902c839716440e5487780ca42ea436c35720fd219e0378fbc90b701bc7e7485183023eba423c3571ecd211634a886c9087015c86c48418772427a41cc065212120060328800906f05e47ef482d8e164002285c7112019116e285845a82b705340ad4161829a0582391c70b0e45062e0bc818a832305e40c8418f82f2063a1e2c3b107890f1e1d883c6879b0ec41e647fb861a3d720afc14d02bd05760a6815c836b05ec0da41ad82f606b21f5c3b307d506c60bd81b0835f05ec0d747338e1a1cca39cc70d0e711cd638687348e631c34398471f8e161c7a1f6c3b307d91c8638587208e6f1c3439b47e38ff61f8a3d7c7fb0f5d1e8e3fd87a28f271fec3c947e790721f9a40dc839106d1fb641c881a8eef1fb43bb4775905a1dd2405c82d1015206643388189023219c408478f90ce1e3a073c87b01cd203e43d880e8fb721ec3ed4797910a1e5a3cac8850f291db6442876c902f221440b4609911e18223f4c88f0fd11f7644787dc9057216c43b400b90fa002a304c8510c1115be423856e905321142b74827908615ba412c8410add146641585188fd3209428c47e7905214623cbc8270a310cce3f483328f2b1f9c19940e78f2e039a3b6c79501cd002e3b6800a8eeb1dd400547778eee002a427c06521c90c1e1dd8306909b103488047ff830241923e3c17f20e51ef638a90448f3b1c4c840474980ca40ea3a3c7131fe91d160388fd68d8f1c5436342038306080a396c7130e891ca638987468e4f1c4c3a441a582fe069230bc7170c2d181638887288acf1c4439344018776100214ac18505291376388872c87c30ee41f044c98a921322269c5df21450f9e1c7900684631c4c80541b380f23e4a08ac3b91f8100ce1a1833f060100b611884030366391c1d9802d0b82045425b83e7101620b442685430066019471b818100be367471d84e109a63f842c785930b2a39447298e551c8a1774239860b07721af42c641158366391c01980651c6e017c6ce8605022a01a40b18fcf036e04a2118c2310a8612dc0d98e470c0a0454034802d09ba393488684e1080e430c72244e18b820ecc85783e689bb12dc08a81b31c8e00cc02f8d9d00ca38dc71d802d0b820ecc279840b07ce202c416884d1fc2394c12e904f05f712342734231822a06cc723803300ca38dc3028069211a06dc30281150366391c019805f1b3a01a47e741b38c0a045403481b303a6390411884251c9a04fc6e683ef20c2058c8528d9c8463181408a81d31c82178c1dd80690802135c88541b3805a181417d84211c8a109472684031c6e170c08a90972022373442480e910fa1ef401685c302f6181408a806907de08c409381b302c601746ce42fb9c6e00b42e1817b0776181408a806905f6393488684d7080242342ed82cb1ca6395c71d42fb805a170c17d84791ca6449c72284112022212c43f87ff0f3a38ec000902a85f704546ce82fb09ba13843e342fb9b3a017401685c30776181408a8069080231b42ed8e3b0ace394c11d869705f6422a3e3c05d109e00b42e1817b1c7608ec3e390ca9caf08f434b9093035d31b6302811500d20eec20085db1ca600b42e18d9d00ba38ec34b90932115213e302802d18da164c2ca8e55109e39126fec4e50bbe0bbc7dd479da23600b2118c605084239142128e4d08060fbc01685c30596181408a8069025603a484b8dcc822b18146fe811500d61e7472081311b9a08c488b486b8b5a423a118c79d1c8237f409c8e4d0c0a100c212886b00c6391a115c22b067208c2427c045077616cc1f0849f0909201633f86ac8f8f00b4636869721811e7630281d3022b37f471b8805022a39340998dcd005a01840198e3b022a39342e1817b1cae367411d81b10f8e1fb4427879d0c0a00b421090111c89395e0198605008201b401685c31c76022420184211c8a1654816909c8f3b) (ReplayFast.packedGroup 6 0x1bc89450d980ae44da7c2c03d1f091c3e02e90d881cf053c07346098e1e18223b6c14f0ed94a7e29d929ea2b30dec8ac52978a7e3e9288fc03d223d49362ec924ca28b01948a251a980d2418280ac35723513f6626c8fd89edf3dbc80a52638a964a5a800c5b124c503ae15a80ea885b10b48004c6d80f231b23e3c0510f8d4ab62ec8704a5570e047a38f430a764a7c0af86e1020e13aa954c3930d124a9e0dd8f7ca54b14a42ab52a3822a016c11352a18202055a94fc3810e694a760db9062a2b314dc8ac529b8a820e3c3945299869e09dc1cd4f3f8c5a3cfa94bc391019e05b294ace95026e381a949c47d0a4e4a462ef84db08014a3e29985549f7b3ef4233528d851645ca945c1bb0cf23df2944c76b1f29402e090900aa50f3d0c39b87330a2a0b5c3f2528582c24a0e68c80e0a50314e4087815ea4ff13dc2ac527d8a6a1c342ab86b5105e19947a3904d016e058293dc55524f33f9c39a51498716452293bc54d072a1ca293ac67b046149ce1a18337032608a28b9c26104ca023c8b9516186c245841605271821a056a937c4fd0ac549b60389050a4d349a4241526b8f0a0582934d05700e611f2933c2bf01f2410a932c19303d53e4e1ca8f9286630cc41b7839b059b0b341245263809208940d2445d88ba149a172c595006241e2171c2e506520b8a075c0eb2275394e02b8e52a4c31104879525f80d23f2a92ec10f0222284292dc4d50e054966151818e9ebb00f47ae52478b46491a92bc06708fd2036032880ca4ab436c0f05253807a168c0c6503d803a40f2928c47904bd20362e7880c853b168c14e524f907a20da858d0b12021210e2e78842a49b182c39d86a30d1d3e5e7cb8720a4973e1c3905249897a2dda91ec0672479491e01e911f10061de40c652458a760582921c5910bd949067a4839ea47f1f343fa523d80da11fa43bc40d10ed48ee2e783eca4730eec23e52378cfe098291ac47904c148ce1138572a2db14ec8b64fc99f920792918c83d036148160269204a45f1ecc42585eaa45b019443d522b80b20faa914c60b2065489e0bf818103c510de1dc83bb086d48962df85eea44715ec330521d8f8a202c1f64191832248743dc4855808a010425743c990aa3efc1e452218a5647ae29a91eaa43f015c7f4521d9f7e0f3290dc3bb090d48661b9839ea203440441b5217821e0572285c3650a15485631d86470b19484e2d785ad09593fd61f780cf1fe948461b782dd073e483e3f087f2a41b1c5c308c6110a4d482e0c1818104bd482608c811f0051481e24684ff095d481615e8266a40707fc132520187720ef423251ff8c8a18e42c651fd8da61b642c64f3f8c66188c79f51fb8a6214cc5d151f9815200a28fbc36b0e22192c22084dd1fb611928facf9f0ab147ce2ac80df0f271e4c41d51f182ae12ac23651ef8bea0fd421851ed815e055a8f5c16104373e7c2aa421584360c8c10a51e99e863d1c1c091bf02c219948f3c0b7090d420e246854307de13fc43884e90dc2041c84151e5870e0e543b451e39dce354c2048ef4a3c306dc13151df837a0c128eec5710af61984356518f8e16463a79fcf3f0bd9476e1b58604a3af0d3c13591d6a3b301cc27842678b6a0692131c267067e098a416c5290ef620b28ebc1ef042d47560f491cb03c1474e0db8304a3a31d4c8e4c67d2391463e8c78720a39f06dc8e6c03304c1472e2d581a4a3930e4c39351c78fa209228e2c1ef04da21b28e1c49501e147061af8f8aa37f0e0429d8736a37b112404d51bb813a084285ac57d216946e62968720a36f1b0c8a151b5816e3ed28d9d1af049d46c62a487468fbf1e543ef82dca35f1eb43ea51ad836e09828d5c5b50b6213728d4c6350a5a1c8a8d3c36b1f154696296882ca34706e401451a18386418a8cfc7751051467637986f92337192431e858ca3330dd439a4821904213128cbc19305160afa8b7c36922dd46560c982bea32719a439b519185120b0a8c7c7e7111146367b7871ea3171b840838304a31306f417f51879ebe1c828c2c7ed08a1224e17088930e69460e2d983e0a3033d0c39b517f851e45f624880f0a2df1d648b7517b8e4a08a28bcc193058145de24684e8a2eb0fec2c6517380e200a28b8c66910c145be3268f8a90c3218439b516d87021cd48b5cf4502c145a630c822ca2cf1bac5f851658b4a19642bd8602a2c70b1c8b0c3430451457e19f8228a2bb144422b515b870a099224dc49b0a4d45663758734a2af04441704821904222523f6c7ed11114556443881908ad454e11381fd0cb14546256914f809e38da8a6c5ad0dbe160c32c514b820e1b841815149836e097a8a3c0a5017e09b4700c1611a4f037c68cc78f0f55344e1c582e704d1015602a8d1900ca018c6894d1980aa349c0308d1880ab015402b80591c013ebe2138fae9eaf01bc7ab51458b9e06c28a1c0eb05290976038825ca2831f9489fc7c9042d43362d190cca27b0d2489dc6bf052944e62cb8034a1ef080c1a446138c26080a267c4cf21ed44de1238e52a26b11c423b906ea25f0d740ab485f88e2217a7f4c5c91fd1446e14f911aa24f169c301511f8b460f2288dc5a1031d44662218616a22b0a24181510d80ba20f486c510b896e14122f4c5e9079100d601a820903190a7601d829d031d440e03082cf222144063d9884b0bd9)))) (q (q (ReplayFast.packedGroup 6 0x21fc2644f9b8a92110499f847c90ff05dc7cd8ff5019e498c7d2848107e60d8c081812b02ae004443f536386222df29abcf4902b54d4e1a1826083470f4460183c5167e19f40d18176a5ff3d241d041a38a9248e426482890726033c931848305fa047408b844904d20d8c9a28183005203fc0d182bea5ef0f3c23650598bf61ab23a1c6c90e830d8c82c43d1878a2cfc60193630ed64bfc3b5936f06a24bdc9a9932b07421fc47a68bfb23721d041e893568e831c4c3a1874117f64dbc1a8932b07421fc47a691b926ce3a229bdc60b04514d9e1b0817726ce02cc7b5815701f203fc158834920860fcc065865e85630d841a182b1044d4d4e97b87410e861dac9b787130de62fec9bd935311161e0c7e88a5925c218ac1e88ea8a6a74dbc1a891b926b20f4620185731efe163c2d883d126a54dee14485d906c23ddc1a481fd226e3dac9bcc6dd0b194dde05f8a3ea5ef1dac97b5375818a00a29b9d04f10a201c47c953718326078c0f5808510a14dbe138827d15f54db60d38fd2a6d70974428807502d94da60f68348a6cf0c445b553658a921ca29b1d28918054d861a1833921394d7e0dc808503cd4d761a1833905814d6e0618028a4370ef490d4b7396e6043c50653599d5218ac55653579d523a243159350a6ab236c46e858ca6a738fc746911f007a43929a8c31114f54d3e3158a98a6870e4c7cd534186c2040c0ab822505894cbe2238616a3f30a2c01450e786c23d8c7bb828d0b190f161e28ba6a0770f3c96a84ac910b092416a815a878b300c59f83c5110a40ec87393350c320d44185934f0c76191c33d932f0d4e0e8c3f88f4d0e3a1b240bb83630e2615341ca93091ed63ddc3609341010e02141e781030966055c24891f88d830d8c7bb8f6b0b1a0a3436083492686149a9a7d0e7266a18641a8830b07461fc43e58f4d0e4214b45748a990206475c1b19329813a055a873d0e726514d364d489ad2429439e33e90e6a6971e840a452fb8df24bea873c3930e260d8c7bb81770a9a3dac9a4934b02ae118405480af21cd4d2e1b18f77055a03fc07c834903fe00a29a4c1b90192098a994c67d07261c4c1b183170c02040c0bb81570a9a3f8c43f808703324ca299bc7810fed40ee6018b3f078a221433d92f1266e0c5c2a4844108fa0fc41f787132256149c934839520761d2a99bd33506a20c2c1d187f10f964cda9a3c52108f94d161b1828926754d0e221844504054d062ef83cf08694ca60259329268121fe05a905510fe05b29a0d207086a177c382533f8e263f8c29385df0d82136c382533d83fe09a299dc3930e261be4379909ca673012c21d509d9eee42741a442df84fe0d0c16f81a704d14cde57e8aad17ba07bc95e533584e209dc52c532b86e24caa999c0b71f26098c08381a705c54cc613b92e0a33b19ec2a4838f233a1d2a997c6010d614bbe0c981e4910b22149774dfd8d921c72442c1770cf6152491c83610e260e5493a874b0d4e4cbc848848105de0fbc1f98dfd03262212997c3611eee031406580cf02c60c5c0c9905103ca021c014932d851603e48be532b86de2b2a994c28d0d764c9e08182c6a64b0e4c7cc4885910a04aa991c28d06914c861dc83bb08614c7e05f81608b730f5436e85b8a63b2bf405f8a40a63715d42b88704a5df19ec977531987e610ca91cc3bd24714c5e03a8850a62b490480253139ed6410a956c01f025525ee0338f9292f315340bb43c5974e0c2c1a883c50c321dac4bc857326160e8c3f88f4d0e3a1b2418b83cf0206481c2598177091e49dc956823092f318641a8830b1ed20e8c3f88f4d0e3a1c8436485070a5a0c5c0c9830b07461fbc7a3836125a625e44bd8b6b200a040c51582c724ee08c414685d90c161c142c685af240d3da61a8830b0e2609c413e8afb062e0e4c5bd8f6906de0e7c3f88f4d0e4214b49894f6983f20d847b48226a62702cc5ed43c586a20c2c3b583c526160e8c3f88f4d1d524c4c8dc862b25b62a62989d30b15564b8496d8bdaa6230f3c232530f812a080a985c27d04ee2aaa1e2c3510616100c98583a30fe23d341e2530d89fe45da1e2c19306c208149398ea9045608a471f817702a2060c0fe859d24ee08c4163818b0bb21b2442087b90e3e3a347df852d07894c2e1b0827104fa2bec0c992b0a61315341ca874aa60f040c0ab530586c202cc0ab82b704554c0e0a882c6a6031a242c652ff846205da97ec2711fa14bee379858ca5f349d40bb52bd8c6a4af297bd27702ed4bd60fe9118a5e71e0c1cf52f18cfa4bbe30086aca5db14e40b052eb813a4022974c36725cf02cc11652e5816644aa971c0bf24e14b861a891a510da222c195878307414b7e1c68348a5bb064c93982bea5b70f3c83f52d9822614e40af52d786c2064c8b14f4f8c523d3c8dc52d58a421192969c36102064b460598156a37318a48dc52cf833607aa966c1ff22914b2e92c8260a593040c16252c783361632962c2b1045d4b0e3158ea8a5831c5c95fc60f06914af60528216a577093c3e887eea573054415f52b78ce619dc2c652b58a86120a959c36103424ac60fc8228a55f0fbc27652598cea19e42c6514786fa451a35ac70d0d690b9620382e4a487170c921502d880e40b28c9c37f23253ef62208fbca44b164c91252178b4249628bcc539242d44de1b09178a253) (q (ReplayFast.packedGroup 6 0xafca20815104561a9c3b0854922250be60d9819328b607ac2eb8fab00ea00741a1828d24e63db42d286a72452054416291270ec20be4986c7050e7a4c32a2dc19303020d8403594431f5615fc933d40d1eda0d0c933542b83d6175ca158faaa6d303f49ba4c2b98564da412454598d4a1202a20c361288150ae038942aa8af1104243545586c20ebc0c981e103c6064c1b0933f288606141a1828b24e63db42d286a70166029c32c85850af600a40428602a8a701a409254518bee1632889c47f0cbe444a699ccff048e34caa27cda510ce3812a26c5d30e95512e8079057045951261f794478a8611f29f9c06927e551161a18226a887064c9ffc361008200fc9ff53c18a864f02a20c1a10b4e0b02a1fc3490a4a026aa1ec37f1ed22902a1dc5d30e0150e600780d0a86750cc565543795962bc458089ef286b14e41c0915902264e8aa19cb7b141a2e04a18c37d1ed150be21e8456a85b07f4997542b80ea4242a14c361033e03fc15f542783162e9aa12ced71c6204d46b1540d815a503239cc6e10e71508e037900ea84307e412f8f7d016e1994a0fcf45248950762eb8260a83706848b05419802204aaa08c1c504c150361b08151014e47e415f540b857e4fe60a88f6ca7071b542c65189880617ba8b2c1eb03c643060359050a02f01ac8604f698cd24e4c7a2cf45237d068e08e918883170e5c60093f903f20d441b081a306ea062c185839f0fe23d340c9822928221864a06418b83460dd41a8818b1ed2222c3c183a104fa2fea7b4c1032705068e9fc81f903160d8414b81a3202e0c2c0c9822928224a8c30c940b04fa3da45ff5017852e068c9fc81f903160d840c982291eda02cc0569165202d505e30c869ea7f30d440c5936f27f20dd41d087ef0fe23d0c7a68bfb2372505c9698ae8a82f46e48c985070e422f7430c92e4a82b14dc8c954138ed63a22a08c36125a202cc15b8226a81f07e47d052b38c924acaa06c7210a5a2f72a05c361045218641a883a30fe23d3438e81030d9212cc25a848d0a09062e0c581f9281305dc7d0c3911f41501e0568226a80b04841815403821a0b820c5c18b180150063328d3703be1ac29fac07d010607943008bc2976b0274983418ba7f21cbc3b2837503260d443488205052e4ff49b18bb5073e100c30087ef1e864fd471f8ea70b2e062c3d9884b0bda16fc2de8732a7ff3db41a182bea7f34fe49fec31706c2064c9fdc289267d4fe614b81a3176b2ed49fac27115f92ed6995936306a20e7c3f88f4d0fea1e3c1b092d302064c1c04e93f50a5a2ed49fbc08301c54fd6390871f0c321b2496b53f380ce42429f8c543071e1bec9ee53ef871e4e1a9f6c53b20094fae6e684e8a7d30dbc188839ea06f40dc36753e78a9a0e549b553e5851603a415f53e386860b1a9f0c3510e3d4f7e37d874aa7bb19ec3a553db8f9a1eaa9ecc66923654f5e0d38304a7ab1fbc1d153d395fa4e4c52053d1a5720d227d0c67f1f4135fe6bf80d31b554f3e191839aa0b3416410853cd8dc2199439c53cb832608aa9e4c6891fc54e7e8eb834f0f964e7a9e3c3a1069e2ab29e2c2bf0692061c0f68210a787080499753c1a68e13a20e0c5490d0e07043a585d303cd4efe94c923fa47e475a9dec3ef08654eee7a380bf110a144c0b053b99ed63fba9dbc199057d4ed60c382c0a7670e4c34482610bc24c229b9c6e109914dae9b9936b26114e1e33d9386a76315247d253af8e9a30029d6c64b1f1548c60309230a757152433d9268a5e7012c2574897a5e6225a9d4c3ef09014a3619e834325194e9e33e8f9aa74b4a7c9d1cf4502bd452e94f914b02bd4e762a5867f27394e86290846aa73f1fc41d0539d819e3e929cdc18523f14e0e1b09382a36b46fc8da9244a733113c75953438d1a4d0a9cbc33d057d4e5638b81fd069122160a68f470fa222143f253938a764c7a943d28704954e4633286aca66f4cdc070538f87de10e29c1c19327054e3651f884713b946ee1b1870b0f961e5413f91baa71718ac0f78212a6ef4ddc57d5389a3722ba29c3c5490e4d46ee15f81872376055a9bac0cb26e94e160c986190d9245829c1c2bf058a49cc36493818c321c72949cfa50882032c949537f86fa05829becf4d0e4142ae06690aaa6e30a2c7b1535b81924d6a9b3c6fb06054bb60d18ba6a2af03fc8f65059830e0afa742c0bf06fa4bb23f1c7e3111516e605b8f928347068c0bb43d1a0ae003482a41a38346300c59f83c507a216e433d9309072a1534389836320b23a141a491570bbe0fbc9b38704a2af3cdc24080c504053a169b19335072a4cac1a8839f0fde1f742a6867b26124dcc370870b04fe3a141f7848108fa219c29084ff09d141661ca854d0cf64c2491c915720b217d49b850598e260d8c1a48f7720b14cfe08182bea0b307f433d9367233641642c6515786c60e543898f770a9a19ec984937d0bea4cfa742ce8522ad4df6146834324721c148cd83ef04523cdc0d0858ca6cf1aec3a0515795e2455c5654e859d0a322472f82450fc94d361e79206a5730d8410e92b8a67f0e542a69370a33b49a480445b98cf605dc2a693090df21bcc91c85b9266a2ab49708bdd08824d3498845b9871e0a2438983611eee0d248ce81fd25f617ec0d085b890ff03e407f802883470f4459f8c030e260e4c33e81a30a92) (ReplayFast.packedGroup 6 0xdfc3868fd1294e1fbc3f887cb1e9a1c7c38e850d0c321f9413f8bdd225641661b1809d02a241627e8c363128a250c5c8854b08821af47e8930702c60544057917da6ea0a2c8be4fd18882120c33992a89f9f18ac3348ea91efe3aaa54cc6c906c62a1c55788dd11b62ac41b883511fa21fbc3f88f431e9a1c7c38e85070a5a18642a587371532199422093070206120c23280af02c64dd424f8fce83470e340d153358c3244aa96fc28925bd4b1e3e593b50f294b061999392a3e34cd4a598ad8a38f05dc214c50b085136c605f8c03293646bc9c9442986c636c42144daf85820d240c381ed0425365e0818741058a0a349634429a3e205bc0c594c108522bfc5218c0517fa09b40f794810e6702fc6d7442983160d8c0b791f1298210a41ab8afd04da07bc8e38a3f148a19a496087330f92365a399d4810e163d0c3e892870e66092ca1986e126d94b0633481ef06ae1c2c19e8383058228340c392870f924e2a8e3c36302de47c457e818b2982513c1d7442986c610a46d8c389075d365e5da938c885347c40b7818b298210a44f78a43147e291413683570c5619a46fe88870efe1a6a214c18b02de47c4a6086c9085209b40f79481017e530c6cb8c0517fa36be9ec93929b2f02fca40818b298207bc13686c906c6365c1448daf0f4e1eac7a687d30492069c18086e11b6245b45ff4db186ae1b24a454daf86ae02fc0f7826d272605840ad8bff0a0e041c31593fb0e46069c8e388809b2f53041ab870b017e52040f7826d029a52dca1987a70f56043416687950fa609fc12482d71b2e16b4960865a9b2f09b40f79481049e199436490151c2e219c6cb8db11b5e04a4315854309ca515c5ed54c3817e05bca4081ef04da0e0ca5b87ab0fa6093ca278c050cd22ff2a27c16f29020e0ca5b80bf03de09b40a6870b06ae50cc08682cd289d10a657f8b0115f60d5c29d83810c561c744408f471e864fb40af929f1596041c3708428a983522452c43338f5a0cca9fad3f5292947c61b191f1075e0cf43a054bf814a18d410a54bd8f52523e3d08142a7eb09b457e51f1a91e47c430c8afd06c605bca4a826d03de4fd452183571bfa221c3e68bb5042d4fd61b1816f15fa47c430c94950d922ed405f81ef04da5204a5e8c0527261e9c3d587cb0f1e1f4c10a80db0492061c0d393f4a97b0d5c10b87c90f9a3d1c44381610a0e1c8aa5dc1e303d601ac7d554b986c62ed2a5bd39325c62e028f8c363176a2bf41b1816f290a0ebc19e83831802062c55683571482062c36494b729022ab40f7826d06c652443e48211030e0afc0a891f0a96f2ab40f7826d180240545ee54b5a11a0d22811cd1901b5039e0739022a96709c41368a86a963192c26e54af912a1eb494054ad8e224982a55c75b0a1552a60d38300a50f0dfc3e89286a94f0dd41d0519f835606a48cf54a580de0492a51c1ef04214ed613f93b5042152862a3816ca93f1c343858c04a93b3d7c1d0540585125012a4dcc0317f60dfc334824ea78b09fc9e25023a046063a80ac357202a41f495e54998a963e92a4bc5df0e0152560c58aaca9071c34a41549386ee0dfc5c054919e8e4eec9c98b8088530a24214548f87124e1aa46c5e10e01522e315871ca9132ac44ee94311555521e13a826d1555502ea2f9393034e502a615c28928be4e4c0d387ab0fa630aaa42c3890eaa0ebaa41d393059b1e9c3d587950fa60b32a40c37d06fe29124bcc38912f151fe2928097088e43daa05d1af04914c9e2d685a70d514aa624186770b1a48542d98464a1cf148c25749798eaa4e1a0c5c36103161c44a05947f23b61374329864d0c824c9c3b48393255225e4873532783160d84a3f84dd0c82193432991db0326502c3889481062e1da4a41854d27ce47947b58f77264e15340c98361051a0a2c156858d02ae513405680a703ca25ec0145483a81605daa40c18b06c251fc9a084dca8ff1b6c0c5497992f23daaa26c5d1289951f61df83b90965479e40b878f08ae037c21e91e6a8c31a04a30547b8bce079a989c167023a045c989547980da1202a3bc343056608a2a3ac71124ee08c42a685d9277151ce0698d2ca8e31b6c26e540b83160d8418d940b075e064ca38872526ba4fe4162547183160c6c0c986db22c1502e0c9831b06c20cf419f940aa8df1d6c326946da2be0eba43ac71106c2476c8d382bb055e21d40ab526786c20aac933546b86c2067ca0354698ea2142aa33cb0128be27baa32c5dd0d1d518e2a487270e521a0497d54618d0e47f2a2fc53b07020a2418093fb274b1b8408393a4a8bb029c04d54278cca46fa9a5d34b0f510be61f884808317062c5d382f9074e0be419f833d06c2509aa2dd19b28ab4cbc2c6544197821104a2454278326502a9d1c3810a764e8c8df42f985f2509aa06c0cf04d10be618d944103020be40fc81931eda06e44d6940ca8830c6ca2a542b880e3522a10c38128414fee14482fe85f3062c17c8ba692f701a44bd42f986360be29f9d00f0691499e10f83489aff35fc69b51279e86456217cc18b06c20be44a2894327e6064c9338289037a0afc07f9126a4cf0be40bb82f927e6064c933942aa7e70be40c981e102ee499ea21818b128625149f9912783260d849335113a6ea424217cc36128aa064c9fd819306c20ebc0d9945b03d6175c7d5807105f2))) (q (ReplayFast.packedGroup 6 0x99416490aa9a6b06ec1314d338e2e43b2692c7610e261cec1a48c1184aa0c02129c25320c51856342868b0b19184e24684ff079e12b2156cf43284e1c341bc814d1e8e3d0c92282ad016e1f940f682648853047416cc11700510b5e94e816323c10ab61bd853b253e0b640af42ab8e2a4c8a143c04700920b120a7c047276d025604a86128133053c1b29307029e1c44143817705ae0e541b2809905120d240c5908d28e102660a782d706ca0a1c0bb8711072a3ddc16a874d0a9a2bf40c591f108520c2c7e8837107461fbc3fa87d10efe0aac0ab80f305760ab426e83490c3207b43078203002e025404c8f930a4e041c7e584df0e961994127861501a64efc34d8aaa8c2b0e8ca4787f2855710a4185814f06ca0a1c0bb82d70e220e547bb82d5031647c47e883a30fea1dfc57e837127ce1d3404e8c1100fa185426e8619211a4efc1a48aab055607942f3869e8c2b304403e8429029e0d94143817705ae1c441ca8f7705aa062c9f3874d0a9a3dac15c86d30db20abc0f28349289a180c84791fd0e961854a24870498230274214830b029e0d94143817705ae0e540c591f11fa20e8c3fa878f15fa0dc42a680db016e3e4c60884dd0c324efc5564c1186ca1c4436982af0692024484782030e9615ec30a8feb0e0925961ca854d12c71d2c7c9888589ca120216bc429062e0b5a436cd2f1b4e034c6bd42d7a92a2bf4a498287029e062c8f88365174e0b5c26e8619176a4e7a16bc6db029d0b568d394750c1608c2143c14f08520a161d6850a829f10a418b8c01085222140b7886d0e5e062c8f8830b052e0f1457e949506ae3f44995839b0fde1fc43e5915702de47c40f7932b06ae1c2c9f38363052e0b54041808116c625944b19307020602748eb82110c4218c40c787b70ef21e6c14380f7029e0a143f242d5a6561c2c9f38d251a6e30443f28b7d05ae0b5469a8d150e76058c699515786c636c407f803f02ad3f464428dcf82de2e9a6d8c97b011136be1b1915698874c242a6871325250a1e6e78c4303561f94143856e90db30046018b7d110a05bc57e949503de062c8f8886d06ae1c2ca498765031647c45d393c70fde3d0c94386651b5e020c8ac8bdd28822fb26d7c669085250045fd488588520c6c0bb4429910a30842144c2b872a04849b3442998560d8c442871108520e546d8818b23e22ab47e884dd0c322e9c1a7932b195a4d8c3f88c8919161f2c6d7827f0f2a07bc57e51758bf2078a8a5c48d096612c427f805a885322146108428a0b312542934c1f86c603fc9db442995fa0d8c21488851b62062c8f8949503de1da4a498ba7069e32b49b187f11fa252c460f80a517b93f4636d88849bfb4d445434db182de30ae6158176995b0d3c1d04c2b95fa062c44284290eb61d44a4481ef290e52046d88a4098430a24506c6db0e8122162148c210ed630040b788850712062c6108afd290e1c4c1b1949503de0d5c6fe862b1fa232b41bb8a0d051230aa656c3570e160d8c983809d271a1f3444387210e3a14343648cad22813f46315835703de1c2c1b1814d017e0df482c8881110e1f943e68fd0a0b305341ab870b0e421c7428386c902c21e9c3e5879504fe36ba6fec35715fa07bc385818b1842521c4428363147e4ddc0a6837d1bfa1f24983810320b246ec14487a725c62dea6fec37d029a3d1c9dd87e51d0a056c5bd827f17d6041c9b34c2ba60e1d0482c907d1bf93086442842918564eba60fc7cb0422061c60f82c502a23082615cafd031610a4442875523e21cbc14b92ed185652540f7886d0a9a1c4c33d930925262f72615c4290eaa05da57fc17f030a0b02574c4830902111c8ba4a9982222082442c429110a23e60b78764910b10a43b0888502ed22de4f78b0127da2b2a442d3f5031622141c188b7155e2bfc6028a4303de520454c48b7910a4fd447c838306c62ba445b9306953302fca0548b783de21b41ab948105120d8c0c5815120b20b0c3e487cd0d923d1c443871f0a0e22dc98f8a44916f3d0c1b1828902a20afc0bf86c10e6a22dc51586e115320c02574d48106c6062c4ee8ab1017e517c615807120ae4c1a47cc38305120d8c0c5946711f24c1a360c53b07021b0247cca5911f223dc1b18151057e061c54c8ae9234a41f4a5f48859802452c9fa836303161c2c57e8aad06ae4c1c081809d03de52041b18c03263a4f4c5208b7d110a1e9c0a694830f921e5464693c4a2970ea42144a9986c6054496482bf03a22a6495b908f0e2a0d2254cc44124d21ab428f94b48d833d1c7a1914a88530d8c54c87130852469c8e3839504623ddc3059474885330049ac8a990852062c0bb823124ee17641ca854d0e260d8c34086c125860a249b6c10325914b0e21492c3031647c49b18e88a6b310a40c591f126da15cc9ac8bfaa5930afc2da82c2a5872a640c5842923e24db48e38231150e4b0c7bf85ad0b624b22961cba925862e929b6c42925f22a662858a98a58f1b8427852a98892121a54cca99180532b613f874095332bf454c818b085247c455692a9069e07bc1bf870d294e1fbc3a0827f05121f949b18cac983f1f2c1b192c70422307c0c390a2a55310a45d3501580ee04aa54ccc03153230027e8c27f1f9f41649834a99831610a48f891c715fa2a647e88bfb0c563f3c2d68ea89fa31b240f7901506ae) (q (ReplayFast.packedGroup 6 0x412c8ac53a7861e2df29c6c2f104bd4c963469324a7173d1c92253679e8e3d0c3608343236909460c382a6849b0944195824ca6c716ac11553598ff6483c1cd5351891a4d429aac36f073d46d61c091b4a6a31b8427552d986f24b629a2c5710dbd4c762d386dea6030e141d74feb80062d0ca188b3c8da70efc1dc84ac83372df40c5cc030dd62fb2069cd811a7a034c6d64099869e084a001c00306ca0264983416b9af251cc6d2409980064c740c5819b02d64c0c04c81770ed21b4c1a18fa387223e8a369c71106ca0e447d68fea85b31a0c9804285a616506405a416ba606000c1b287110132066c0bb83911eee062c36994b109ba191431c86a3269205ac7f5815701fe03e416c858905093fae0a8934482d70e441a1828b04ca3fac00a816aa68b0d2416381ff033202d2369c19b0006026438881770da61b64142c54b1ed60a12999c34f042d0a161c88fa111ba06ec9b0419b83360a1400153239b76361c0698d509fa30b0c02682c083374c8c1458343000602641c283650e223ddc4d6819b02ae03fc7e8419b800626b4991828b051a0d0c1b2931d01320e143888f7702a20a1c8b982c503361852991ca0d00054c7e0dc808503c105ae0b58f6b26b54c7636d8002a617005c00680b49dbb1c0c76e53038a16000a976c7511f294b3629d838102bd4b0e1b29470a48b0e0492252938bea0fc421a5287a11240623f6c4550fda46927cdc68d1f35471e1cf8f4927d9468633f8fa4a1db0aac2c64fd9820e05725edc63517b53eb62a680cf1f5934960ff80a91ef51f8e05a81568f83081c38e4787813a43b21e2c5ab0b4e0b1210cc3ef0183150c9f5400384320c5c60082191a4a05dc14b80030ed61d9439783c5013219f4984854d07220d8c0c593a7019e498c7d088dd2406134c1a181cd260e040c05a8487058e012c2908fd9095d000e69281770006030475042e38b5a1982060c09901ae033c6e040039a4a05dc10c830b0132000c3b587650cfa4c2437080c105c62dfc5d48f390fde1fd43ee878f29724ccc06d42e39a4a05dc00187650ed61cbc10c8297078a026433e9309019e498c2698480818334940c591c71a4a05dc10c80030eca1dac18580990cfa4c24370818b274e498c46e8107034e030413b8aac81832a1c5ab8b9105c61f8c8d24003a3420864692817701320a5c69b81d303b2077c7318e3f1d4e170c2cb81590466033c6d5805d03621efc3e087b30f0e063c00180c091bb033c46e51a1843234940bb8099031646848dd51c7955e09dc5d451bba6162a1c13d8ba4a3430d8c067939d1f4219fc13183430402074c0ea81cd1a0a1aac06a866119fa16b498151318222043451a50ed81e6055a6fec665016e098a692c31b0431237633f826291b7160c2bd870485af0f3c25742199802086469288db013237f40bb88dd05ae1c4c2a68f6b02ee46ec46ed0ed051223741c58363058603fc07c815105b24a740b1816722920d1c7b542d980524d6c0ff943e85af0a2487683510d920b644da8375294e1fbc3f88f431e9a1c7c28387370cca0b5a876c38b0302482c0b193fa9bfb08645d348dd823a468216cc38b05120d8c3b28c9b069207fc94e8c1f03460b6246dc2890132062c876827702ee237446d929d183e37f2876c289128a250c94e8c1f02ee37f60d18163022e4b340144d259a4a08645d3818b261637f43b590ec9bfb37f4a094fcf8b5a196a692cd2506860864a0480989f9717843824d259a4a08641b1818b1f962abc5bf8ba906de0d3c13b8311191a4a641a487f103da1f2c7e74fcb9a4a08641b1809922621c4c33e8f77069207fc0bb854d1f960b0c07f80f91ed64d6c0148f9322af01d41314fcb813219f4984854d06c61c4c1a481ff1eee0a5c39792ed1a66062c35d91c71f9615dc2b892c90e0a03fc07c920926b605b27e5c6bb0a9a1c4c1b191571ed63f2ca2685e103d1471e33e93090d761b748ab9355037617dc0f4513184321d940c58aad174e43b69b182771d1141f644b87369f9734cc2c6909d128624a413b83111919349610c91310131304639d8c10843308646004bb583fe46f210ccfcb05121d047e5828901320e141b183af043243b469242198d923f2c1448099070a0d8c1d7818b04321d84389834903da471c46e89a5176a41f28e3c7612377132436e9344a2d7060c0c082609f97300404c838506c60ebc7e587610d1a45ac04c838506c60ebc7e587610e263ddc98381030e820a1ca3e928ca2d702641c28363075e3f2c3b0868d01320e141b183af1f961d843898f7722d60d0c14682610dba15242648f6b0bc23fac38291a3888e43ca8b5d4950d9202641c28363075e3f2c3b08713069207b4983809d17f641f61ab827b0c56211c83e871c9c733a0c71c820f1af13f2e04c90ed0cfe26b404c838522d606147e5516b86c626b404c83851a660b0c16080ff01f205fc0cd8feb03fe00a40dc90ab04c543b604c867f043142368df83810a7645aa10cc363135a02641c283af043206141a1828d05160acc9839173007e07ac35385fd2786423210cc9ad02060d8c0c58aad26520afc0c3817f259202641c28d330d920d5c7f590ed03da1c7483e8218a1db02641c283631a664b2415f817f0c321b54846c58d20c717dc3564feb86c60aac13081bb0b193f46855825f237a468a7e5c3430516) (ReplayFast.packedGroup 6 0x6406852cba07a008c06852a188f210c24a2c0ed2095250e4a2894326b5412e36182948227044c82551b386ce4b428a0c10d27a544fe1b380ad2541409603a8fa89fd702fc9424f7f86fe4e4a7a2c38b26cd38267a392809b9f52f40af4da988c612d262ac2471cc507c6a2f8b3e813f07c404f82168317062c5fd827d1d412ffe2208b7ba0de11aa57dc54325552b061cb81769563048493144cd82f613340d7407b87fa01ea4dac34d074126c61a88720916f012c82a46e5a616436a11ac23505b911862ef90248317062c2308ba68d9b010c80c446180062cfc1ae944102de1b349d691db234e16b430c864d08c24c041858711070a290439186e516f91dbe3d487e10f0d1b960868281029a3ddc5568c03135a0d4c38693ed0f4e1ea43ca87e103da0b741a481a70d7e4b2a230c003167e29043b7846128122ac458086e517c11186140814d28121c3423087a7155a28fc57e476fa81229ec5658b6b0dcb07bc1368353014a524489f46cd80061b3459f835d288205bc1c293010616290439186e516fa300c086828127da1ea43f082dd034e19fc7be472386f20e045c046e586ba51040b7838526020c2c5208b7d18060434140814d293e4fb43d387a90fc20b740d38aad06a61e540f692368d9b527c0b7835d28821a440019409136a0c2c57e8b3f13621864520814d017e52dc3d387ab0f521e3c3f08b7d0f0e0a0408682dd147e2ab43278c030d9a300430081db06aa22dc3ca809d29ad1b360d5817b05023d343728c0113562f741aa852d0f2a1c8c0fb82350d9a1dbc42485eb1b52219c7044a3f83de0d4c3ca49b186ba51040b789b515fa502451f8aad158218040ed822b013a26c45204ac18d5619945208c031e8a52da51fcafd281228fc522c6650d5d28fe13681ef148202fc8d994b6936b0d74a208003167e4e9c76949b1817e52dc3d5878f116f2f0404180dc8faf193c974478785020c3ca01472386aa1c8a399c5710b6252ea230d409272622da0c5cac11b9e05dc8d391db0d920dac38887190006062c320944108c216b41c281f91eee26c41a486bf0b1a06ec30a8f7c88c3000c59f8c03274e50cc140940917f62bf452080bf0e664e4c19187a70f561f643c782a90f0e521a0c5d1db234e0dac3888003167a28fc1c283af06162bec0c58ab117fe26d431f871106d63ddc2d686c90da2400c0dd846103da1854130446180062d0c5c08281148a0de40a6835308c2055c07982a90fae3d1c3f28513200911865c08a45021a000c5a1828106f205341a9827b0c320274230914118aa43cc094418b80062cfc0018afb0316290257dc5ad0cba182c1008d3304ca03ac89d8157002241520c5cb7d05020e0408693ed0f521f841709261031528fe59e8c0315f628fa59ec36b28812beea1e8afc947f000c59e8b7b05021c340018aab15f64ddc59e8a3f06a607bca409245029a0cca754c0ad02ad2b066e78ac102ed2ff61c581b7070214ec94e93a506012b065fe8c0106ba000c5608385075e2fec59f8c0306aa07e45209421292607344408227237202cc5ee4ac186ba5104560943317f63aa41858afd04ea326c7bf8a45017e04346d588671c193dfe13a8ac128660a041aa94091ed219a4a39887d28e228d2754c35506ba0ebc1a0830f1d1209d4a1b88b70f4e3d34930938897fb30041ae944118062ab45fd827b0c563aa42b98c9b289d2b0600189fd1fd62b02109c7cb0f2a0a6c1094bdf9efe182ca3a4bdb8f4e1eac3ca87d304fe52a41244aaf97b62f7c557862d17f92f6e5ed8629269d2f6e5ed8aaa8163065405849b193625254a74c36906912e969b78ba515b14d661869358a9cf065c0f154518bfa5142a72c2270c1616c432c54e38042006c06854e1871e1524a6886810e95537e320865325f5537634694c4a9b70c3c17054d98c3208aaa6bc1ed044d535635f86dea9a73ddc1a48229292a1b0c0cb858ca9a315242c692fb0d0e1d2a058c0b1044d1b1636284950529533e28284b4a99b0c349aa51c78702471aa65c291060153260db838b2841531e14082a6a98b06dc1c58f7ca0fb0dd483e54c3892e1b1a908c281242153066e08ea101ae3572a5fc27d10f952d675094b39b1e03646ae5211861a4842a4dc71505260d22a4ac589004e0a52a49cf471e8646d2a47c35b0c9a1d6c7c5548b8cca1cc2a44c1f9019e4522a43c27501bd1cce13a8732a90707b48b4547b86aa46e25d2d36f04ea2e92a3ac5710d1d51ce088904aa8e349845ee538ba7161fba134cf471e8649148df80b704d11e463c883a2a8cf01f40c3947a84cf078c13381e8a8bf0c4c5d342698cca09a2a27ca4116fa50d49308bec8d771aec38053df871e4f7aa20c383287f0c641d7473386fa1ccaa0cc5d50b1909463648250a82701240f0540b8e9a49d2a04d49315960dec5805401836e3d9a9fac68d04c14fae0db914904c630461a18c10a39b0e2c0db831927d61eb444a929f237e1b8433291cca7d70c641c0853b248a057c05b8107278f4f1c8a453d9a5fa3d2c3f8850726f94d4e0ae810723a64a7439d9352a7a70de43ee8f4705ba056c0d380b704bd4f1e1a1929ca78b19fc8f053bf84ee0e8a9ddc491091e0a5212bc36f2531025612b8094a76f06dc46e42678086099a125c1a704954ed60db803323a6058c8a453af834e0b72825c37b0dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x4f42949c51f0a4a11f245bc10325ad0a1e143930688ef45f48ff84df0a9e4da4a0e86ad260e11dc36d864b050d11de98380c7019a1ab43b283a922d622dca1c84410c8e18eca3f8daf08820f3c21a9293077611dc90a939b0e2a126aa1cd43920a922de983810306c622dc954805b21ce12bc87983bf0a3612440148daf29dd4aa699092a8a83b153c9b4917d0d5a040c98383d108c6415c220807324d210d428d85430a0a12ba9b4c54f09be45f48ff86a725861d941d49369088244ac2329201011e0f741e78103283a0334a7a939aa83b49a482b854300de4314a698e22a6d3153c26f86a725861d941d4835923fe4da49e1916b02064c1c1e2828720aa1b5400a814f0b1a0d0ca0e5369a2fa0f44983c363260d45f62a5923926d247fca54917d03d54da62a784df0d4e23e696188f8a2fb06649b4917ca3ff153c8ff912ca8ff14142a19261247211f438a83fb28fd54560418148a807105477252a98876533c1eb87170c1e500a8ffc54b0a9e48e495491feaa271d94a7cc64d25854aa61b08169075a040c89f917d0e0e3dda8ffc4df0a9e152c91c8169075a033c954951306c64c1c08183ad0eca1c1c96186db1eee452ca7c91ff218a012c94955138eca0d8c983810325861b6ca7c804b0969388e6a88e23025e37b2a88c1830451529e1a894a6850f0a1c82a550f83d21ab49118faaaa1b178c90a51eb870247aa9a3d34709e1542e10582091b1554262fb8faaaa0f169c2d582c0aa0b165491655038dd62e7aa80cf49195953fe1bf837b13cd51de1b09476a9fb0eb43b254fb86ca47f426e527b8a6649eaa7cc64d0c9641540ab539b86c64e6c16182c102fe21faa7bc17f0302079aa7ac6d50d4e17dc2fe93c328fd52a60bf94a8a9e7045416254f18c321ab2a77d223080211f479b85210cc21b7425950138516404aa76d4ed0cc200a436e80fd096553b62bc85870cc1488e2b89222a9d714d410d815ca9af0dcc1d042bd822a0af2a69c4f709f62eea15ec4af057a12b2a67c43b079e0f5433054bd8b5212b2a5bc00f001a03429ccd3991d9552a60c081e0a3f33bcc786840f1aa1067e0bf85b1033e19828b1c36122c5067e1b0821f033e47e2a4fc38f0de6532a7cfcf9f02bd527629a821b02bd41ce389828920e538f60b180f093d338f44f454958cf615249f8838f08021be43a5549186860ce416353d59e8e4f52a3fc58d22d64b2a26dc4db10bd51c629585291461513e20e842309661ab436e8660a86f14ac9f054338a5614a45cb48b78a42110445b84aea8133d1c802540786c6500e7bb91f9a3f20d229bcc81b0aad4dae7af83a2a5e7035c6a849e993ae09b44f452e58c9e4b92968c351293a4f8271ec27704e2274a6becd7d041e38f2954c3630b064c3c1554f5386fa47aa26fc0ff0eaa421207fc3630cf61524389854f072a4c247bb80ff09be3d4c08192d11ed645f47c992a926364bcc9b583e109a612bc2908486a6d70be42408705202a1b5482352f38a0a0be424184810e0a148420e92958daa12ca6eace7f1a6204ec6ea517d82c645f27a9c0ff06c61c4c1ca8f770cf64c242a482890de61be41a4939506c6040c983821d1ed64de416348859036156226fd13f01ff0d8c38983951eee19ec984854901fe3eb406792632436137c95492952805137e33d80ff24c64c24442828905de307a07fc3630e260e547bb80ff05120d2426f8f53252b19ec2a4921b289d3d4e062930f0b0a4dd4214932c89bf0a2418b8c1e855f4a5469740ff8cf64c241ca85490e2603fc6d784411f4a3d4ca248c4281ff15241ca867b26120d8c3898f77055e486c7c994071f2619ec98483630022003407f812b09be136497981569cff39fc696813d1ba10abe1b182af20aa4c1a7a9c3631eee236c98782ab06921c14145857f26e90abe2a4839526d619ec98483630e263ddc00a82af1ea61bdc37894369ea70d8c2a488db261e0aac3829409289a3d4a157c3950e2650cc157545f89f6020c20c42af872a03fc33d930906c61c4c46d930f05560d2438282af28be4c1a99bd3370745517e2a7808d00964a4ca67544f9f26395c214543f8a621302a1ec4f7173d221693180cf0cf64c24008800d110a04aaa1cc04903d550de1b19307050e43cc36e84470b1950ce07f8363260e123402590f309660abca3f540986c602349835407a552500e95680b5260d4aa627292a924114ab600b92aca6cb0df40a69364974b2e940b653d3a00618129d3c2430f294d967a387dd0fca056c12182dc96e70a0451f494386ba50fa0f8c1bf03d1062e4a1818b071207c49b2476fa2622dca0f8c1f106ba51040c58389075e0c6c3708f95167e290457e8b7d06fa1dbc97153a5880e3e129c9c3790edd4e261a88f4aa6ef16d436f47458e8a0bca14ac31906360a52965d4e325961632981c0672872022293bc5b1034946ee3e381a50b6211925d2c9450691250e0f8817689df4d3ca5241f1a606062c0b79277046217641ca871323760d9c7bb81f112860c747448ba503f21a0c1a494d3128a1b0ca4a8f9309de09740cb89a58b4a078a4a1c16f03161c4c1ca91bb06ce3ddc7508ba503f245241a4828f134a09f44a19367832a501a4d2c9a5227e4d6a8ddc16f23763a8216ac3950e260dac7bb82d4928b0bd44a24d6d99f6361c09e8d6ca6b30dbc9ac534f803e) (ReplayFast.packedGroup 6 0x4662a76c53326f246627f3c5350aae3f9c94f54cf8a4212b2a61c53d22ed51fe28d8562a7a30d649e883aea4f314cc93c5477805a3cc414f8ed2a8db0d6ca365473867e0eba7b7c34d04f218ac7b7545b821a0de4a4e4f5589fa3d52a2ad2130cb221ce38b8872a89f0a04a39538ba7160e8aa0dc27919594a36146861525194f0e1a882790c56461c65653ad8d361dfc41a538386be1d6c9d64a99953245629bfd1bf26fb3f9c2ac51198c7e44629b4c6510dae137275bceb709014d1e1bf927aa5e70c649da52178072485a5dac0c717694b3e14994c28d0b1a149e152bf805e00b2435c4a510d549f61c0927ca2e745ac8b9518f86a2463a8f4c53b23d13e5e2958f96a5730dec56252a98b4e506a44fc37f113d460629991810aa9486e26b8fa0a4170dd41b8836f15a544b61dd81812a192bfe27b8aa485670d5c38f428786a24df20ccd0ed08f9053e2e99346820b14cc29a85311479005e082854f02ee0d8c15986730cee19fc35286a303320414143854f002e11042329201094a44b457f8d96802f0eb41b183a9002e0a2498381030e82053c96486d522fa4ae42c68349077a0eec7a9c51f08fd053e1b1930702061d040a792c903d21b5405a80232065005e1b183a903d23eac9678017207a0aac9328202886f02fc7a9442386e64a021e2c0bf26fd0ace2a78105033244b41e2828702ee0ea4a7b81eb259e07a41b18481212e1ab421b83bb0bc64c1c08182b3229612cc20e850485671b5415992bf0b190f160cc828728b2108c2ea83bb020a153c1e247e390da035c06a8cfa878b44b421b90970a0a05dc95a926106c6040c1d48447078a1f8c8a844378a3e149424142bd8a8613a20ccc43703320af41d69264886f06641b08105050e153c35286a7090245f41dd85d502ee0eb41d493cb02a20d841e28157056e10dc95c82aa9f4301dc2004f9f9f3e155a69dc5e30b1910de0c28d3a8333066414384df0a9e3e8435192c30eca0d6433f86a50d460ea40819307211e0aac21b920b0882480423283db256e05fc0c282bea417458c9858dcd091a393221bc43708760f3c1eb83d5016a008495b5163896212bc36e908b80960f827d0cfa1260e040c1439097096212bc36e804b07c2110484592b529a5422e143819f833e3a527d0c1050a9e05dc3ad930706c60ea40cc828709020fcc30086ad255210eca6784630122480c38b83490512543a760c4fb17993ade95a84009a770d0c1469454857b04148424199a11604160cc86a5020a499408284df0a9e0af269ccd39080e34ea3ffceb708123b0220fc10322c50ade2c681fd28b50666143810509be153c0cc82b70902544c1c3909109ae141215ec3ad2a250ade143854b1f4a0664082854f09be53e43b283ad070e0d84905419fa5e636ea0ccc2870a963e9490d810506c2137c2a782f909061204292844708920fcc15b875b070e0eb47bb819908461ab40cf919b051a1b5416041998a9e137c14381050a963e9424084830a4a111c22482b7070e0eb41b08f7721221d6c1f9921b083e1a9c0cf843b27ca0f5c0144105850e137c2a78fa1057a066435192c30ce619fc2a5876506b20e1c1d690910a0a135c32f847f077a14942248f772412080c08282ab0ffe1b7495b47ff8a4245420ccc16f050e0af47d084df0a9e1d9496186a7090206643ff5151a9e612ca3ffc50509ae0fec1fe90910ffe07a20ccc54b0906112424086db03310af6143854b1f42454426f854f0eca0eb49c186a50cfe4da432f8dcd05794da69b481e8a707153c26f82870a963e848a88765070e0eb41ac8fa524150af615e81eaa417152c90d9091090612042908525089201dc15e8f7727ca00a408284af21da0afc1ef86d505122ba480a5151a5861b6c32586a3090614848a890ec9f430a1c26f854f1f4143b629084b09f43152c15b83590eb60e1c1d6920b27061a9433f86770ce63e8423f8435077a149422483d51eee080c8764fa18ce619dc33f86a52122152c1dd846f259e3e8436a84a909364adc1a2817f057d4e0e90d8fa50906120429084470892108c1f9841d289e1ab408294eca417152c1c39091075a1d6c1ac920b0906107c22386a7299d482e352867f0cee19cc21d8439086e0f541f78fa10daa403495b90331fa6009480a4fa1a95207a42c6904f23fd107e2a5921b0d5a0be424184810bf6107c2908525088e12b43f1cf7727050ade2a5876525861b6c35184830902148408184b1083a12ca0ccc3650a963e9490d81991f42098c1c8920b0686073403c887f058d06669b481e5056e06643f15379a6f2225293cd2790aad46068c0882ea87314cc8cc541d889211fa9e8c33d066a0b029b4c1b3201631b296bc53306ea0d3c7fd51618a660dd47fd48f98ab211de39583a2803f007c00880b4850f11dc351867f0cee19cc14388f925ae422c8b081a125960a343a051ff851a1ef247cc54f09be11dc35188f8a2fb05fca884287a2fa11dc33986770cfe1a8c26f92c3012a11cc2a7876506b20ea40b792d7050e11941ed91fea5af1b7436a92caa3ff0aac965517d88ee1a8c26f854f258653f245bc3750d6911de8ff854f08ee53e426f8765116e0e140fc826106c245f435681d1045122de23b91ff116e45f63539264916f11dc1b0917d23fe512c03992930a9e53e426f876507520d8498388b728ee)) (q (ReplayFast.packedGroup 6 0xb6c62c4839981e31dc2048c748b930eec1a2834105fe100c30085c90f86321c67c880185a224ba3e1c7110e2615843b045c998e6316464f883919550b3e1a2834105fe0b3c6098c59026e328a167c51f0a460eec27882cf18a631dc63d8c8509720b4c49342cf8776072c1678c6718c2443c62e42cf859e24ba1f5c51f0a460eec278834506820bfc389892112c225cc3758cab190a0b3c63341cb8396306c6658409196d072e0e58c15081a32c20e5c4050826305a031c7150e2650ea02fc71506821c4c1a281cf03b2017c0e585c905fe018ca4b83ea8d9b1f0c66a43eb87d60d141a082ff0a3e1c4c29184e90e050fae3b886cd189e129c1f58c9f13ce31721f5c7710d9a129c25284cd0bb20d141a082ff0e261c0c7aa83eb191a31140988c5687d74934388871310021fe442485eb0d221d841f54801985a20046298131188130b66398ca720223fa2400c0651002315c7f48c648d9b0d141a082ff0d9a101c62d8c75193a0b3c6478c75068e1c541a0871310ca098465e8c27847a2b3a563c4a918911b36926834506820bfc64f8c9118ee317465890650b2a1fe442485eb0e2a1a5c6699049199d018e2e481cb00be100c0ec81cf00c61b34384804306760d142db83e1094a129c16191b30349279e0988c4a8d9b147c29184f1068a0d0417f86cd1996327c63b8c5d19a20b3c92447c3882232ca3a4c23d1591172602185c900bd1c26664840719651b362058cd48b93100c80c44cd8b26337a1f5c69719ed072e02f81cb08061b320e5c1dd039e31f40ec8ca518c60b3c1a083470086017c2018063199a0d1417f8801224a097c64a8c350476147c0b689e70f8a202c2e780651fd9018e036805f0806437202fc1d9039e07741a08345099a1fe402f8ca518fa32540318c6307d633340e58771084a33bc1808ac724350fae02f81dd099a073c8228c7c8397017c0ee84cd0ff2076465281cf18fa32540318c630e2a1c4c0e58c350476017438781ad207e16ec165870919dd072e0ee81cf03b2017c64a8c7f077613343fc8ca518fa1c5c292851f02fe11e467585c9047a06bc0e582d108c233ba0e5c5230f85018e0308801059e3fa466681ad19ca33aa02fc4cd20361fe40ec8c9300be018c2e18e550396317c03091031fd230b46538ca3213611e464f41cb9caa170c0e58c59184e0fac63382d1109e06bc62e823d08f231921f5c7710e9231720e5c5c32206425465587710e92327a031c1cf00be133480d8c530396493463b806307d1072e02f81cf18a607646398043039601b42128088839704e463d405f80be170c0e5405f899a324c3fc87150e26017c0e58e550362444411982cb18720fac2ef870989ca1c221f5d01b0ff23fa488882cb036208cc72a85250e2a147c389852307d61c242ec8867186d0fae25b83eb10ce30c261cc2cb03b230e44338c2c987313343fc903f10ce30ea0e5c1cf18f1017e0e781d9099a324c0e5884b1f121fe438b85250e2a147c389817f0002017c71d83bb0bbe13942308c4f0e1216d41658c3918ea42a46414c399caa06bc119885b185e42a461c4e3b839e3f82676c4d90dfd017e0e781d9099a324c80d87f91c7633b480e8c7700be30a280ece5500ca30c2676d01119da08cc80e8065035e0b44668501d868a0d041808c7702c604a425b901c99db0d141a08ceca023327c0328c729fc331e40328cc89c77073c2668c930ff238ec63c8e55186538ee1a28341039e07641808347246a219a676c30110cd133664988490ffa07640e781dd0396329463e84cd199a43540ee81cf03b221240e58c7d0ffa1334666880d03ba33bc2668ccd039e31f438a8713047a33ac72382cb10c9313e38b871502fe0ee42db858c899b07740e781d90e2e149428f852302fe0eec63f84cd19de11843b887c38b6a12b2266c1dd039e076463f8cb907620eec63e8ca50e2e1c541a0834502fe1b842e682d106022b1c2c6858f0b6216d46748ced1fae1adc62784cd19d61f0c672c23b08f230d23e1cc7d05a2173403681af0f8620ac37784b71c9a497c2128c6302723392266c23d0c0e1332563cc7d05a20d1c1a085db04c233ac11e8ac707ea10945648ce5097a04fc631925f189d31fe1dd8c7d194a1c5c1a385250e2a147c1a0834502fe16dc21084610b1a33bc18085db05a20984675823d158d072e38b871502fe41e41dd81cb0b6e16342ed951c83970eec38b871502fe072c2c685bb0bb640ac7f08cbc839716c42da81cb0b8631fc64186991c75072e0e5901119e541e6a8e951f20f208cc63c880d199141e69269079194149362e085c318ed41e638b8713039641e42ec868f0d22394465d924d198d41e683c8ce105a2544c2ca8e47196141e663b907918e9547e38b871502fe0ee42db858d0b76176463c951f194233848878cc8aa3f404466a84a519bd54767f08cdcaa3716542c98cbeaa33173c387883d24a50636105818c9aeb082c6ba55178c523e5a83cc595080e41e2a89c5c30bdd544603184bf07d9543e1b9834d05020e6c9b287eea71b0d0c9c6550d8e564d52a7ec6690d6953de05f926aa9eb0d5c3158f96a4d714d4295926aa9e714d47cb41918b4606426fbc0412031358e6fb8d63027e34426fbc141027637da81cc1391a3d211609e8ddc8793173c81c4037889e00dc1e48844a9df0a8c6ec4897912e) (q (ReplayFast.packedGroup 6 0x1d349f74c8d8c96469a642c52b0a522632641c16f1376007401381251182239c497810d04f63832640c37d1fd531de9cb83ae916722cc4974c638952055a4f3c75b23b60dac63b8157095217b41dd83b913ce25b23ffcc630ffe350263fc12509e131f6189839e91570ef41dc864f115531ee32692b098ef005401193830eb602d463ac64d234d31ce1dc83bf095d319e1b5815698cb0c548594c639a72103c20a8eb098c30ee41df86db0965317e3b4818a98bb0d448c64c5ba4e644da62cc35127d1315e05b815c985b0dd493d48ab816611aa426c84d115614fc61686a50ac5213629f85630a7e2134629c7111ed521364268c4f82ea1d8a49dc5410e9e158a455c3bb077210c42f688ab02ea24ea455c5ed07760ef429f8c2d08fe199405b8171109a22ac4b98373283d31364dd8629130d312e62589810c6a2382625c6290c56235a624c53d09d1311627d89ac8b3b0e14654418d8b3a0632620c38f27d517b600a8403003a02242f64c3b8412364261cc885111130d60b781249167043408888b28bdb17b461a4191807a064261bc3bb077e433a61acd5107760ee477284091de530c629a83791f3d30bea868558985b14fc91c4c258afe15dc30145ed8bda0eec1dc8c24984f1054a154c259a8a10146a445ed882617b260ec36103264f8c7b64c1b85120d848ca4c1584fa0e8a609c01d002a0222607c37d29ed2b1e2b0855d19c63daa4f3c601086126763aa8e2c92c30a04a6d473d8afe162439e86fe924f1584778487b86ea0e7a43bc4f71339213638985411ed5203638992608be313dc4b045ed87760ee42068ede85d300fc99c42e785d20b9a2f0c5710af619720d7c2d1047a06ba2e4c5970bd915961ab862b0a561c82266d12f02ed0fae2f884ae8793182ca3a865885d715841e442e58a4a147c92b42d38a4a3d4a0cec7150e261784176870080bf004400682eb0255016660c840f199100c602f803103a2067402c85e3189e32cc66c84151831016602c8cc8833b01646648c9302fe00c4172819d0b6a16c403c85c9099a249c0e681d107d60b4c65043eb99b2337c66d83eb0d3231342b28f811fad172665984cd80b200c40bf85b705ca33221f5c3bb0a4603a401484ad068e149426b9061018a4172172c7170e2a0eec69d405980be306402c803103a2336202cc0310e2e1c542078059077216dc81988772a3a324a02cc031039a01641728c9c80b3016481683eb197e050409d8ac7196d0fae20785c100b242c215cc7150e26178437f41cb90963e244264031806231e202ac7150e26525a018c927039600c402a840f00ae429a02ac0310ff221240e585c300aa1c5438882b90b92313c266880c85730fac15c480d992633242ed8e4f19b90ae6a8d82b9082a32ca15cc0571926332443d80d705723372018c057039600c42078749992639547f485ef99ba332415cc479186500c602a87150e2217240e582b9006217bc3a4805703960ae401888491fd2395465e8c2f08f24114658474983960ae401885ef10963e24a8d90ee8bdf546c2e185ed04ea394a018c5c3191e16542f7859500610fae38a87110b910ae664980571fd233740e58c4f00aa1c5438885d901b233843a483eb244a0ae4406900126ee3092406c7150e224ddc67942b98b6e1c5c38882b9032633cc61284630cc11d260e580571a42313c2ed8cc88b930ae49bb43eb8d32490a1e4c3ad0e0d072e02a81db19b1015602a805f03d1015649383eb00aa0cec28f8341068a148c0bf85ab1242072c2fb85d30bf2174418083c90b92139c3e183af16ca0c445c645c98b921c4c5b28bcd17761bac67c45c98e221c4c3b0876302e604a21e4c34506820c040bf85ab12420f242e48cd08793103467187c319a9072e0bf85ab1242249c1f5805500be1c5c38a8c4f0b1a33240e5840907921d241a2834106022004406860112d9203638989e7139e147c29186eb101a26724f3c3450682279a406c4e70f86321a3a4cc97190a25b4300880d219633d21e4c1cb08121c5438986ff0e0212dc26c82cb0e9239141e441cb8e2a1c4c63a85cf181e330437f8701096e136416581cb109e43449154c0f98ea0d041a286e105a2279e180892e924f017c60c49218e2e1c541dd941890ef103c02c8d20909b165420a90ee88c30eec2304749828231ea1f5c05f0e92327462783eb193e20e62ea81e887d71d2464e8c4f00be304c1f183eb194a17dc2e985d1191a32ac61687c51016213465187c3195d1d263a48c9f1072329402f82e5182520e602f8c130e92327c2048c73191a20e42e8887690733234639883910ef432c6534839901a1a94657480d8e2e1c4c347823310191d2638b871502fe0eec1f58ca50b5650621f5c05f0bce07a2169c13518bd0b3e80d90d680ab0d141a082ff00be147c29181e900c60b3c2dd85f70ba217542788055183a32ac6428c6719a221dc67387c319f1015602a8341068a0bfc1f582d30b930d1c1a08261192231dc66782d1184d0b4e1a3834104c21c4c2e48c5319020b4c25f8acf16f219a45ba45c9a07e0b443e2880b2a223194567823d18ad0fae1a3834104c20d1417f8c8d18e6316464f8ca705b612fc3a442cf82fe0d141a082ff00be07a42d580630e2e1c54627858d03d20b3c1dd834506820bfc2e483eb1072248460e8cd108123302490c92f05a2) (ReplayFast.packedGroup 6 0x3df21ddcc95139e005414a89ad13ce05bc2f88c951166155c4178f431e8e0eec0fc8385236a23021ddc0270b0a15fc2bb83bb0b124b2c240473d935a311443b89cf1182420c4b645f1802a0a544d688ab190917b629985568b231e4c2a944e38ea21d1a1dfc31522290ef631594f287730e0494043a5875a07aa01bc0bf2441008e0a6870d07024b0200ec77b0ac90056473802707760ee400a907f0c32120405b83bd08fa1524890801d2892008c14a89ad13764e0c4df84f3006e231c29583572496156201bc4f3006e267c4d1852b23d500de08784f329d614ac4e44035816e47ca011c0150d2200d41dc83bd08ca05442c285770cb60d7ca3e87252882320a00ec96d003a008c2bf85770c06328200ec015006a007486d4035877a0ee42334023802a0ef41dc84650046304c1dd83b919421a9c4ac4023852a26b464a801527062b1c1de83b911aa25cc4b885330a560d5c2328f6b0c321c84444881b0a560eec1df855509e617c461b84e3057900561dc83a50b223ba41dd8ef7004600dc01a81d7002900d61d2859107723ba42f6802d0b46009c79183bb1dee39c4032873d1d323fa43df87b3006a32fc6c5473d87720e942c88ee907763bdc01b80148bdb0e942c883bb1dee0ee47748023006e077400acd55081200522c8c5850aee19744f38660804716142bb802318961972011c3a5006e0eec1dc8ef71dd23c64203801592ba235400a8023016a419a1d2c037004e18642c885ed0e7a229c1d2473d8eb61aa22f6c59118961cf22c8c619006e0a544d680270b221abc3ad889f0bda13cc45d4591806e30921d2c8d512ba18b44b340378b0a15dc1dd80150772008c2018c650cba0e9421a88d7005a073c05a8c9f11c216447738d89006e3a5a470c0271b1a3a6c1068cd08b23164400a8023016a0eec349898111c202946c28d7b245a35da64fc02707760ee477b8f231dd23c6473895051d31235e1dc83a5002a008c64f8ccd1dce339446b844f199d339600a8023041e333e05a8d88999b327c6328027199a333c74d4cd1804e0ee477580150046235c22780b51b19333e105869911c1333664f83bb07720e9421a8c65004e1a4c470820f041635ec65fc08d0901327e1d285850aee319432e80271e463c644dd86971d3122ee01383bb077a27244c388e7105a14bc23e43a598ca22ec1dc83bb0866077401685850aee19740138015004602d44dd83a511ce270e10782091d3122ee2c2857718ca197445d91c10b0a15dc32e8c9e9177005401180b5085e13cc2c2857718ca197445d873d1b16355406c8e989177005401180b5052a26b43a88559105e3d1c2c2857718ca197447388bb014a261a45dc027074a35ec67d89c301ae05bc92288ba993f1cf479440378b3600da632c6011897009c2c285770d621ab43ad8660958f009c1dd9292937f180499048e9806207aa44fc95d11aa18d44b8484d8ef61c822f4c031005a082c649455b868e156a013c027059f26b414acac71099009e14a80270bd23212013c8e9132a14cc14a80270cca0b3c4f3816f190a227a474c9950a6623a42ab45e9804e279c14a85e8913f4de48df889f0e6d265664a89ce931b12a415f49599de23bfc2048d5c91e73b2475984071d7923a60138665105e3d0c47448eb86b231922f4cc950cca261c4a989cf0a5222da167c67f004d0a5622680270d220eec1de83b9193e11943518ef11dfe3c8414a85c10b2a39442f4884900020b3a474c73706ea0dfc33f88f290c70dcca0d473d989626fc474862d131911ee1b883a0804f32542c2857f077a0eec431802708fe1cf42a189950d1e32fc45d89c307021994a5791be804f009c2c28577077a0ee423d846518a6196a431cccb004d1cf601385850aee1cf429f92011ed61c44665865a8e7b009c2bf85850d1e32fc39e84f30cca0ef41dc89ad10c61194665861911d609ec44dd3ad0ab1218e299937f07720ef4233809d08ca186466589591136218c13d87cb10c23136195831f042d25661de83b908ca332c30c889b119709ec34d40278e7a2b1c01348a7982632822adc0310451009e01385850aee19643b08f29189a272214ac3bb07723bc477f84071e41009e2c2857f18a614fc4d685430a5e1a3c65f873d0cca0a540bb83ad0afe162437f89ad09e6009c00e81270ab220bc7a391d3125e4014460429589e6156c38885850aee009c2c4838506be470432e81f906920a541d7455b8afe162437f855b0a52261a2adc3bb0aaa20bc7a38f43114e156c77f48a7a30246fc453455b92b2232c4d1855b097e3cca660c31f2371229e1ba88a6916714cc29a88ca900300c41a3833b04511cf639e854b0afe161465f868f0e263daa39ec84d135a16142bf83bb004e00741dc8cc1199a10cc21881d703be3294347835d070a0ebc3b08c530a8611ec39e812710ee4f1c4598e2f1c0620047094ccd8bda25b2665c3bd077202cc2334cc1909a05da65fc3bb077a152c067847e997b04ec6e44cb786a246e2658c3511fed32be2118f49243132ae1b88ffc995313dc7fb4ca789ee516a652c549077600741de8023204e11f2650c3bb077232848f184071947103c6a24ca187760ee476f8c271de9327e1de83b90d42119264ec553103220d210dc4f70436108a64bc4f7021e527264ac7130a923daa395c72b073d324626f9386991f)))) (q (q (ReplayFast.packedGroup 6 0x1cb2622c3ef08fd310e2a087290bde1c9a111c6870d02163210fc21f04460d2261fc5d30d86163261bd11b0d6e1ec443786ee986b37344384047811e011c00a4c338db6452c96145ef8bb23e2c30585ee984b182c2ed858c984749ac18f8f96982f14ec60943d387a602bc2334c1387023d1c7a192450e6e02dc332929697bf14f417d4b478a922cbe2238681090506be2e281ae8dff1c1483986fe802b00547ab4ae9802a4a32563c01527350ade00a82b694cf0054a7d49e7802a501a4e7c01527a521fe00a887e93930054a6f4429802a10a24dfc01529a126ee00a94e08c2b005430a42d9802a0b624d6c01528c1268e00a8d96933f00545744995802a4ada4c6c0152225261e00a9462930300548554973802a4dd24b6c01526b5259e00a909c91d300549b048cd802a4bea429c0152675213600a9172909300549144837802a466a411c01524b11f0e00a92088f6b005490a4749802a47f2384c0151f391b3600a90428cb700548194637802a400a22dc01508b517be00a8fee8b1b00542c64029802a00a22f5c35918ed17a6022806d0842100493083e08b2716fc2c985ea8b9314ac299884c8b83436c0ab459b82c64c0a270c58f09c10bae38a87110a461b7c2d984ae85cb41ac257406380c60b94533862914d50b9631a862b165d018e5998a6f0c5a2d1a02cc2eb00b2338c38b871500c60b943e1855b802a52a4a2842e58e221c5402c855b263a148ca5e801500621c5c38a82e48ab7005401887170e2a0cec1a2950705cb52a42c685d703c10b4e18891c682e700c40b98c6918de0a8461f417398a20a7c1518c4680c70bac0eb8ce300b20b4c2cd8347067600c417282270e2e149438a8711068a148c0318fcd0af2541c2ad406399c60b4c02c859b00c60d141a0830109a64a4a031c3470a4a147c1a087110e26018c3b086a504c2219c241406380c601a428f87110e26148c80c801100264224095817309ce261c3b1459b80d20b9429287110e26148c2b087c312ce1d943538469085a12cc0eb80e912da30d2169cce300b20b94292851f06820d1429182d3218a1f0c4b386a708d210b425981d705fe018c278806d222d0b4e02c8341068a0b4c03181d705fd0b4e16980670112010402290e685a7147c29184eb1f5e0b4a2adc015263a12b42d4842d0b1a17dc32d846885d7016401888e903c601ac17590db10450bae474803103c601ac88b419d811201040ab405999260164292851f247a0bac861805985d623346718031033a166c2ad802d19b201642e0884b10921ecc80d8837000200bc86b8c168b83336c66486990b8217222adc55b0e2e1c442d7865b0d464a4a2cdc0310bd2016c01682091845067646682eb0b3606742f4c5e919b506762cd83e3006233640168cdb1832165c0178699106e1ec43d987f9109617bc0ce85bf0bd517be02b87488b37156c01887170e2a1c442d7865b0cc244b40f2455b80620d1c19d822700b6156a175c8cd19b20bac6718031005a32cc2d185ef19ba166c018802d0bde337434b85bd19661c2420a8c1900da18dc89c90db184518de018802d0b4648ba2f7ccb3006200b438b87110e261a8c2f78c19082a1b34102857317be3f3c226823319be447c3fe8f890ff2212c72986368d9b10543518031005a00f438b87110e26491c41b844d0f621ecc1e486590ff2212c11985ad1ca6337c31bd225033917be1728031068e149419d871108ce48ca172d0db00da0b922cdc9731f710bae4668ce300620d1c19d82290b3631ac65d820b152632e417586cc8b37336c2f7859b0b7e170c0cecce1033a31e22f7c8cd19b1166e2cd852508ca00c41a3833b04521a644c08407082a00b42f48c19007a20dc3d887b50ff2214c2f7844f18460234619870f03a631e22f7c5e90c6e074c2f7870f18f12606018802d0d32166c01e820b220125ce7ae884a919b07546718717068e0d043898973119a175423c86a504be1a3a466c031068e0cec1a087110e262604130822919263374018802d18f2336c105823d0d2a296c46689878bfa24824b9cce30e221c4c94986a512e526063538973875a1d8a4b8c06d21b525b638a83410e260d1418082ff0ba633b24b3c0310e2a0cec3888345131a4c724aec2d1162d254e2b886fe925f110429f868d1fc63e6c94b847d0df21bec0668400922b0c4c6574901891a13f425648f982ae12bc258804b0b66117c1f048e78cf6310a470d06f1f6d235e97e8f491efd235613e8ffa918f0d0c19c82be90ef00542d892288e7b004484346d39e1e361c2278ee48aef1f743c182e106420e7a167c27719590056167801509e615dc369458984fa1a7a2bbc01509e615dc0818c728aef00542a785770b1221dc36f8c530a8e151439e402784fa23e200ac01512a6009c4ca48ab86ea14cc2958cb0804f009c45589c8804f0dd429980270a560d449478ff7107609c413b87831202239c62c94c5125d22ae1ba88c7115624541a6839f110b22143fb48c782063182460c34d18f922ee2a0872c916712a48ed48ab802a254c1898914852b0e3c3934015852a332c00a43bb87024a0427b91f4852b05bc45583bb002a0a544d689bb1182273c4c383811ed214a493e8900915705bc65248a784ea0dfc8b843bf87060efa44fc3151fa51d1e29991928be30dfca7e45859b563154755457f870a) (q (ReplayFast.packedGroup 6 0x1c44a7442878d6a08f41208d9e802700840a98181030605fc009857f0b0a0d6c40082270b0e15e433f8cde80270a1c0a985870af206040098183003605fc1b3917d044e02cc32c88df12aa228448881df011235cc351826304c2531405b8391123a2294a1a916d127e1b842a188f0922306040bf81e50c021a9c49b88d181063572450c013003652a467b8088850f054c143836706160c4c0c2817f267e2442143c5870af2060c0bf802106ce45f411380b30cb223442c3857900420d9c8be818302fe089c059865911be18641c58391050e263c1a889c4850f230c45688a118b214b414387f098f70e4c1a4498f8302486449587f1131e27447a689838a5a26c24a4c9b10a5a260a495cda3243123ee9228241237d23c600d802507de51242908c7e82270a0408948b986d231ea2c2c3851a810086388815306d23ddc67a815306d2161c2c08181003600940bf85851a760e9c1d48385070651bc6bb80210d1e054471d8125117236246d98e33026237ea45cc3851b1a22722c2c92b07220e340b281691c0633d42c385810d1e22e40c0858b0ed21c042c288f112923a5c47d45858302398c7068eaf0b0a0b6c4774e0382a60da4326917c9b3714a41a688d499eb366c1c48cf49b37054c1b48cab1255272e290846f09cd23c613e827511e1008600d802102d203424dbc017000524ae45c8176917b14d48a348b99c9e396467a88b9136e0e441c583931c06272c45e827d07461fbc7a393ed1255340e28092ae986b0fbc61a48b982e2009400d8cf51cc20e3c092874f29c639945c188b9021a340c6cd4e659cc21d3c8d386191cb233d41c78e0304fa0e8c3fa877f1cca199434d4e65804a006c09294e30302383474b8e989b6706047328edb1b66385c1238e99913a04344774e619cc233d274bc2710b0939861b688fd139626dc7b488bc85770aec18e4e5982ea253a728c4a50acd393e8b781529c8b150439344258026006c0448425090135de0c1817f06be089c6bb4d3b8e2234ea721cc6b017e349a71dc18502fe0d8415f4e2f8106106a665c3171995380e188892a9b2f15046cb4dfd8ea649d26ecc54123a1372637088709b471fbc7a38f431331365e3a985629b2314d48024999a48a37f48df49698a7a49ba471c52b0aa9109e12382411cc1054e4b4810302a5095e3a791da82a725a40c2817f02a60d9436d82c682a72714213830b02a625a44cc818502fe238c495827704ae0dbc3f78f4706c60b1c3648c5d0a0e14ac80289a902e222f26c2c36302ad33ce29592d099db01649304cab8e260e547bb49999aee253a4b4c153084e35dc18e41539aee253c2138317061635dc471834f04ee054c3708cab117a0dcc94c87ef1e8e25a41c7838b13963dfc47e4969917a0dcc7a38423133206040c2830912d2041c4e5815b19d633ca655c181030606141c6817119ea0c244d489c502c604842959149133232ac47e415384ee060c0c28ced13961c4c1c7834919ea05540a989c51b0a05c44d4852b07464b843f889831e9a4cd44d84d858af2162c36f8177117a0dcc94c87ef1e8e108c7aa899899db0dd494c87ef1e8650e44d4817112d33d1c45e8f7f19da23f246fc39311a306040c19236884f35dc4a788df2952489c6bb81811b0a0c444b48601084e23447478e471cc13616a5492271aee004c00d80890c02234473e48dfa952004c00d907689b3136428248d191be252413d88d09aef361418d817f1aee0cd46c28185267d36364768383070a23bc1c3801b004a0494086830f074e385a6c4c6650b0a090411e8da29b0b238c6bb838907060e141c3836d1222272c45e892b11fa1c340a68281147e1e9c7bf4d838a06438a6bbcce500b235dc0ba871302de26a429589cb117a0e0464b9083133135de6728711138935a67218e830412360a6a0c183030a0d6c1a44d3b870e0d7c7bb4d398cb245f246fc27704fa237a690c30d0745340e05f88fa99f30b5c498c151201109a629d837306260d340c081831182471c65087ef1262240c1c582689127139c27486e1020e224a67bc601244d33d6388836b1eed33ce05f88fc99df1fbc2838e5899db0e2c0c0818304d133ae37d84c899cf0e0c672c35d1eed338637b8c4690ef0e2c0fc826506ce0d24147829110ee029c056802899a319f43a54ccb836e3f4a436c86d0fc6340c06c8d68909b332c1c281f906b23ddc7b18ccf109a3342666cccd1a36384409d8dc6999b333468681351bb13336098812f1a7921361c28359075e333466781f9199633849b8884c99c3089416285ad0e4a182c3518cdf8166196266ec2651092097a668cf4103420124574484d815a2132667c1f91ed933360fc8ccb06b20e140a882b10691332e1ac834500624cfa664c26522d625b265fc54307de197a65cd24102bd32ce1e784670a0614842574cb18cae4ba2652d3db042d32861b9827125fe0f1264fc2012231325636d93412585321627a85589907030424081070cca4e8a441c26b110531f6346904c98f313dc2aa4c77816640a2639c5ef0e5131be37b86f10b1931ae29a83c498d30d448c383a098c34da4388854b090a123c22084830cbe3184612849f09b931961b5810123d9318622084830cbe30942324c5587de0af2629c375118121de0fc825f1eea21dc1134c5183f2029c06391bc989709dca534c478a8a) (ReplayFast.packedGroup 6 0x1504389894107de252c1d99261091a24f4a2a86291ded3aae13e89949ccb1d5c4a8875306a20dcc6508eab016e0d444dc88ff04fa1a341d092970fe23d347324eaba71226e274cc921096216cc9034e978a5a18a48c74e65937246e44c24c8387de320a3edc38f00350aa61db83b3021e130a0bcc54722ed039e1ac9034805f00bc3ed8179028204f409b82a901cd39862a493dc9cb3065c2fe81ea9c9f05bc5454e458baa1202707c16f175d0246983810305120d8c18b8c1f057e00c496f80911c1e10a49964e3ba65a1f0a707c289062e307c0d180289bf707e419b828f04523dd4024802892570e2c0db826112560d0c1858bfc9b2b116c25948fb9e8e3d0c47d4c9f88820dac9b48c650e22149c61f8615193e12440c287491a4a515c1ff80289a734984220854b019e498c2938c3f1a4a124430a896d202a515a2f6c52d0bd934261da83b70f2d32ae1c591ce98df18fc0c24c618da2116c30a8cd0984b0c3c1888b2095d301cc44749bfaa1626fa533d2610859060e01e818293a30e0c94e91d3036e0d0c370948b04c11af6220854b06d63eb49ce80cf0ed23e2c8ed86510d7a18547d249cf8a5217b24e5c64d002e469a25cc4bd0972383a4e4c13f1a11271619e8f7893771fdc40d89ad8a6614ac2ab49a3a82e30f24cac6291bf5263629f911c835b383c70a84b91c25017611d805d035926061518973a06e063a271c5ad0c1a0612009c01309c5228600988a0914b004c45248ad802622b24b6c0131395011e0098046929f004c630494980263092111c013044524860098c6e8bdf004c2f7401b8026006a43bc01310ed005600980149237004c57449178026248215bc013056d242e0098a66920b004c4e7487f802621fa47ac01312151186009846091bf004c4e44429802610a2466c01311e9232600989ba8c2b004c30a42d980260b62461c0131359210600989a2906f004c4824823802626523e1c01313191ed600988c88e93004c4c04709802625ca31bc01312d9168e00988cc8b1b004c41b458b8026208a2c3c0130f85160600987b48af3004c3a4445b80261c22212c013108109a60098636845f004c22d418580261632014c0130051060e86685a321c9060603090ea82ff43fc30241538c324e42010d3110a420b5a009c17f0306054c1b3822722fa0604010857900261a9c91383ad02ee32ac3b2401380263a820c0c02102ea253c0c2842502a605c41b3822f22fa18640c0858104d227422c0c01312923d7c48d4269918609a448b41858026054c0c1818502fe3d041b086190b0e0c2c2c582c70d9216041d187f11e9a40844e241818ea606022c5c15303064fe22c3c18302a63db40a88e3a884b054c2bc84248b030c6c4a745798b0e15e41b380b31a7110960a9818302fe0d9c11341818a82237c0a985870b0215e42c5817106ce4b2c8be8563030219ec21241819b2a15042c081810306162c0bf81e103ca0c74350872d09fa1bfa719d0051e923ce2701cef11e4210546ae4dfb8a5a31a26edc53529e9246e1d194a70626246a6d9c3510a5618ac7a84da39e7204349ab4d958e260e3c7bb422f8166193c1174d8d8a06158a6c4c67b276135ee0868bde99eb3d0c7a3853b19ea057a6bbc36120e535ce3d090689a83041c9634d3b87263912117c18302fe0d9c1174cf78a5631a267ad18b253d33be24684fd09d5339e29e935099cb065c9584cdf86a20b4a668c1b9019a098a643c3df299d31fe97486191f2d31ce0f4804303c50bde17b82f1069131c614791c2988749846364c3f891e12123f6c6350fd930f61b584dc9853169c2d2856698230044006812a84f30d5c13c936b0e412f7e1b9941b19de4f0a4e5c42924c5270e6ed812f1a7d26fe4e18d7a936705644d7c54f158126a61c78c10920709ac481499f8a3a272a10fc031043d263e1a68914931300ec1e64987867a4e324aac30f289d1f8e05b87e29287061461f493f89fa2f7a49bc35b260124d61c98cd0913f0e0c44f49298b4e41b245ac33f1169190e32192f4924b00c4638421386a6084a48ed30d0e0124460bd919e859b0ddc166490b8e224ee216fc33d05bd0cc61908330850b4ab414249058a86267a481c371273d0ade4ca82b691fb0d349ac48f7869a484247ac38f137d1cce2d2873291e300c493348ef86ae4af2476c5a5255123a61c189428f0f0de43c348c9871e261a45ac34711d122b62a28c6f0e5122962a288a186be0e24271489d891a1f5e27f8c5489c71d4463984e28e570dcc1674287a10633b211fc491095d08e60fc87d682e709b472140258e56155200dc74f1885004e0a98013114200841ad917d0c3222940c1817f044e02cc478801b120623b448288f506aa14b43908889103605d42f688f68037006c67388a5030205d40b7815129c605cc01289a882e708e411f8c28804b15e42c586df02e60094485417383020a1c48d8025863205ca00dc8a50302006c012817502de0494a71889d115a24d4492892906fe0a1a456c18106ee23f447788ad11920a1c45a48fd830227444c489af050f14a414348ef821a23bc2958c3091df06044d980bf274608f46ca489d920623d44778e9911ee22742968c3091e323f40c1817f06b6089c0c0816f02a2538c71d83a7075a3394643823b187922960c181850e260e241a448a18026253c13888fc8b0b))) (q (ReplayFast.packedGroup 6 0x9c64889b88e531ca43a5867b0ed5228e1db83b5029a14d48574899892a0464809480fa8be156440788328f2f14d40a683b5076e1c2c29587971062238a222c1b719e90cbe472894b088a22644a88107021e044445188d30a5604440838005065e233c4c58933012224641898027137a1c1c3b28f9311cf153422088e707a6247a467c111021e041c44888cf13822644013874d12fd27066328711004e241c4e0854d1f26247e6098484920f152c8fb48cf800a0ec41d9872f06ea1da44c2892d0c96024448988c10fea2044a2f92db12d50cbe19789c7119e0dd448988851181234e2988326919f0b544e6432f8122142c49943278aaa20ec3c183b7076a0c9c857832d064a233a193c32f064e233e448839e915f0ec41db83b5198a330c85748a38a6214a4198809d260e22bc4098907071a14a4409809d260e029445188ce915f027448f838d014a234c451d13f06ce055c07d87c290270d341898812913323944a58445000a05da409c3b7076a0094196832f215d1116088810f020e14c41d883b506ba05bc4518c8302ae111445785290662155405288311026226440b845b03f645a4228444586ba320c0ab83b10766156441a88131022116ca2f8445201222a2641c531013a0cc445780a9015e0e0c1db83b30ab220bc40f8319287e1b841818305051e06f40144813876e0ecc417881f287e1b8418c91de86630ec41da852910250b8619882e098271244384494b91ca14c41d983b709861df4419855891431524450414781e6040407d8147020e1f0a403c473100e1c2247fc7670315239600289aa9027327422947e78e9e3e5228cc3fd011100160ba800512a1110e221818488331d3c28542a99ae65452010c53d19dd00160b8800509fa0014279899b055222fa002c00502b2252a002c8bf000a14644c28d97139a14ec871875925ca304c4e3802111c9001628c89851372204c20c8c83000a020c65983b107661f9a20cc005088214fc02c852704fa13cc002849912d63edc04e84189027001467647af80b2149a3d1c7a3102514663d7851913711f9e6a88ef31fbe3b923c6c3e11201146628c878d1b2d14663f385190f1a1d6487147e78f5e26e228cc171139a271c28c853b117d1466296878d0a7e001445f83750e1a0edc1da814d0a321f9c3cb8107112a1fdc3d391bf253e529c922866504821b8405b848111fe42846368998996713e44cd496f8b5a18e4490879c922b0aec75d478d922a252a20cc08307620ecc0718419101e1e323d7c94b0f5e245627984fd0552266a3d7c94b029a245429d8cb312de0dac1b9800500b21a441cb94310f5e266c29f848d21e64aac47c87ef020623044894cb3876e0ed474b496f8d220e5c48a872f0ec60ec4778800512de020c1d98eff1fbe357248ac957138e252c4e682570e9e1b6c4898969069a24544cd4c83800a25aa4abc3b1076a255a154c53905523fc4211401b8726006a4abc3510a5a255a625c11111f926861eb920692af18a48c291b8800b00144a543d9a4ea2732060c3ef057a4f040608493092a1a94950882307b21c224a5c171117d22461888313117e244c048892c90df1b24390861920751e663b18d82800b0014281893b0f311f8e1b5801a8f33273429d8381000a1c4428190e30eba1d643cc87e3248a1eb444a873713361ebc33489b88fc702fc4cd87af870250d4940892d1372254447f8f47131e1fbc48988631012239228cc14d076e0ed428c87af02bd00160028d828f3314ec1c08757990602dc0b0916d0f5a1b8444a942707de1c768749448800b271c3ab80050a762732004c1031ea900160ba875700120012010c7ef189500260a6870b12a20084684852d06e60d440048e6519723d1c18987ef074209dc4c2891325a62392004c10f029a1c2c0108d090a5a3d341a889850012266a010c3730a061e9c3f8816102be3abc09c815107621c740108ee48e3b0ecc779402188421f8a004c3cf12021b240a8871d0c3211b2002c7570e1605341db83b5000a255c1c080090f2e22443d3929f02be4a0437081071a062502004c5030a5a24f46a3934d110238244a040058eae0014281800906e61c2c0a683b7076a1fa43cb87ef0f4e3abc010815e801314b41b98757000a140c00487ad02be4a0408380211d5e1fbc7a18ce7269a304c4d0402187620ecc09c81351bce37842108d0e80130d443ab88950fee31644e691bf139a140c3328985125a008465980b31256186404e88e5120623fa002c70b0a0605342b68009000a15ac079894b02ea39943d387a91e8e1eb47a68d090efa1fbc44a852d1a8e0d441b98c591972230409f80f705521e6443786ef233227326a3ceb5127a0f3c16b80b3096a148446986c926220d5c9c0494b8a0604cc097813112960eb4099812f0262043c08380f31d6225443858503029a0edc1da835124321fbc7a187e90a5a339c1d883b3079e0b5c7708d47092202a40578edb80da00a2758c131021e041c079870b0a0605347588d090a5a3ad41a892190fde140c7a18cb319cf26444bb8ce723313ad6659893c9d6304c4087810711221fc475789571282339c94f4eaf86a24862732d2cd02be0dcc4ab494b87620ecc75f8eb5084234fa3abc5031cca141c29c875706e61d4c4dc827d129631a422086192621252e13e8c690c5226123abc7530eae) (q (ReplayFast.packedGroup 6 0x17142cc862110ad0b360598f8280472fb401182cd129e2fdc51c89570a6a14ac1c28743127a0eb42ab882f1e8e2ddc4a8c1b712a1255e29a852b17ea53d42ab8aa9105e3d1c8028b7903f214d418c9149109a02dc59d8c2306aa18a463f8bd892a3310405b9352929f2fdc51c8c0f15e924f64748b768e87043461845ed8e860aca166c02312f22fe2011c02317d900de33f857e8047008c166803703f20e142f68a39292620bc4d645ed83f228eca49882f139e15645eb84fb016611048048bbc806f00dc29585eb0bda26b22f5c9ed0be228da166c023059a07e41c2893d1472524c2f5493d84720e140fc8a3b17ae524c41789ce859b008c166893d147117ae41785ea927b17ac2f6c82f1e8e3dfc57a45eb8bda4b945ea42cd94762bdc7bf8f47105e273c9728bd6855b064c7b681510bd5008e5f6853300462fdc55294f517e100de51d8af728622fca011c023055a24f451c8381006e253c5fb8357029a1c3457a8b771efe02fc0f782cc929f0c2c1c18bf706ae2bd44a5c381029a1c347bf80bf03de45b43708bda806f00dc52b402380460ab61c28a39239a2a945fb852b06ae2ddc086945b055a4e8ca6988810cca1804a78872080472bd449e80230252252c1d689411c09252e7068941947204345bb402386fe00dc0f7893d00460eb451c8f7f017e1eac8b68da50fa61b8442d93d70491008e1c181ef06fe1c344758c9914723dfc05f87a70f5645b46d587d30dc2216c12481a7061209fc0118a3f06ae2ce201bcaa715fe00dc4ed493d95ea09b4552493980b612d2496c58d1bf508d63d387a90f2a1f8411a4915813a319a489d3932009243e48f894e83430d6c83983150b4606849ae490d86ea09cc79e919292131d4416a41538a5617240a991808caf3ed445b446b8cae3dcc22080b3236612ac23548e58d9a46f2469c1750ec123161859384917f0a2418b8bfc916307e465848af81f60b5a454c9bb294d228e4cf90f29123124480a4727871e1bec2b445ef8bde252427346118a8a123438885671f161b5c19a88ad0c221c9a434c1cf057d204e34088ac901f0d7c48245fb8bf61aca3f4c48d15f51e5e1af87510c091ca67e884288e3b4c24246854d12963e4a367c3db07ba184e111891f1f49001600288e48adb1dac0c545698a921ca2233c547088232fc29383d3092a1c22222c53720f90f6622082d7079e124423383d306621c241f98dcc876f151c2c3816c808f123465f844105ae011c80443b5a83611143f743b387de1cdc39a86650dc21c72198c0a9015e00a2196c5a70b4a30f2192c3fd05790a1ea678466800b00144e38287000a15a419294ad130a14a446785330e1a155c1db83b5105e20ec3f48783065a0534198432589e613ec27b89c7139a25ac4cd8711119e12342a288a51226149c4a8834d06260c9445f844907620fbc0bc43b1823e161c22d89a0864b151429a83731972041c08690a10df624b213cc62b04f100162b688bf064a27340b78287064a13dc27d856d076625ac4cd8951112200144dc83d927e20fbc26f831d1d7900164a88719000a0ec434889570ed626141f383cf269a2454309456d8a6a1c2c295814d076a0edc3f48fb2864b0c94143856989ee266a228c3f10b010c9614384f309f60c92197c3f702f10c96299852b0e160edc1da8557105e20c441d87e91e9a1e0c1968325029a1c7c364848d0962040c19785330a56155c4178f43076a0edc38587e9065a372439a4331917e244c0b788c112a10cbe454890902de230449c4287865e1e5c4728287066214ac299870d076e0ed44518451215e0cb493d86e10a56155441a88110ad115ae24688d28ad30ec41d9816f28be22a42a8c48d12dd1146386852b066214cc1db83b5215e0cb493d86e108a214ac2aa8835102212341d883b328be25bc49c44518a560edc1da870d0a6642bc192855510623d3438f883b0f060cb493d856d0ad615a44098c5910d21b3a198c52b0a661c34198890f08a222c40b7881312810cc6386872f0a6615444bb9307013a0cc22a8c52b0e320ec41d984511162155441a881128be257c00283cf02de1d9445744518a56228a193d38302ed0a1e197899b0f2e2394193828702de22fca56845107620ecc841880f12b51146386852911450a1e193879711ca05bc4628451050e262a228c797029a2394299870d076e0ed429490ae864f271c3cb88e5064e2544a5683750a661c341d883b7076a24342948551105e20c43f4881708a2186461e84ab095232d2486c5591076233c3c188c112190c9e3cb88e5127a52b4193852913090c9e3cb88e50a661c344518326927b319c04e87110a660cc4930893c937b1bf413449aba4c2110438a80592622160427f83cf23dd264642f84f08f2f00143cb89aa92df13fc438493398ce452c61e48cf820630cc6334797865e1e5c46789c7139a22944a8896f137224cc4488026926725bc4dc85450e22123429388a512a2264449686fb27be26f40838932937b0dcca4e852924c226124c8c53504fa38ca4b7c74d234e25bc8ed497f8a8a12341ca8587261205b44a5c47909e124ce23784f09233123436d810311a713fc25848cf865e266a3cbc99b139a23943cb88cf12a205bc45f48cf91ca0d4445f88cf12260c4c01389b927e230bc49648cf872a233c1858311125a0e5437d9404919f) (ReplayFast.packedGroup 6 0x19fc49546078e0a187c011839b0d961d0c0b8823312e61a44303933117a9181e1ba835107421fbc7a18a9711b2276c29691bf253e31a496886070b8a1adc3178671220a20924b9c37506a20e843f88f4d0fde3d0c7a3888b12ea46e454b8a2917be49148df929f020e02dc33289618dc25002445c351108e4cc45b482d31451211e53c82d313b51d0e5ec933115511b2e1a88dd9072605c4264897504fa211c3a186f90d961fc43e58f4d23722a5c1b186ff03da266a365c6cb07411d0e1a8874307421fc47a691b9152e2da46bd8a28908f0d444b0888b0f060e8c3a2c313166d187e011839b0e8a187a415c7151fa91d16059853f0e8a3ef430a88278e2a30fa3a2d1b318a24a5c066845a8c3f1c14488839b0e8a187c3a2867f14722fe4a64835118a207e4094898b243233443f7845b292644fc2cb833d01e200a230fc351104e2f543cc861e904f09f45fa8a3705a653245c1479986ea0dcc51e461f86a20e843f88f4d0fde3d0c29691b918d24b444c98bf5146e187c31791bf253e0b4c2e286b70dde20ac413474386e61d0a3a2c39303f21c4c1b383490d1a132436193251efa1d147e546cb86e628e21cdc705004625cc1cd879915ea1b2c0b892fd0fde23bc0f792fd0fde1f44220853f04e20dc442392690cca093c05f8a38908f07bc97e87f104e20dc41a8912b260e186463480990a0e32844fd46cb9bfa1b2a3ccc39b12e61c14011891115ea1e6497e87ef0fa23d1c220853f04e2253c5518a3703de02fc1e2824f0a0e1994634926926691e664a78aa525fa1fc43e5827103de18ac423809912ee27021cdc97325ca008c4b98705072e0e6c389879900b10e6e220853f073524460b88022800b001448849c7800a3cfa3bbc0050eed002e002800a904b00144124829800a20a24d6c00521f915be002856e904f00144134775800a1dd23b9c0050ee525ce0118705135a25ca4e0c09d260e27ea4d6caf502e2253c97e89ad0fde28a47a388d7017e056c5ec810d0ea64e1c1c78b68935b14b41388c69135a2fe446b8a38935b18643a9867b0d5d262e1888b7692e71c144b9802292ef0d4405f93d892eb2f4c9988aa292e705c45f8894f06a209f41d087f11e9a25868dc8bd4929f0dcc1b889ec926b126424248ef93b6305c55448e79472305c5fc488995ea2ddc1bc92e290fb0f148028ac88f9b016442f43238c5209d443e869b06460c7c7ac478b84da07bc4774705804605d45cf46ed9a4e4912365c4410a7e1c4c29384411b2e4eac24c8fb68d7319948ce467d871e1d4c9c346318d1a165e84b84910e910ba617480b520aa395a1cdc0b311c246ca14dc0bf01be1e243c58f47102e45741e2402380462fb2109c64f01664bda04ccf4d0e1626c404c902081430d441b8839b0fe21c2c9e1862b03de3dbc04cc50d0425008e5fb802313160264050933105364e745ea429b84ee14ac96b933106a21c2c2cb8af917b20dc497e81ef25a23fec67b87ef0fe21fd428a86190c621f2c3c787e522561ae404e80e30422020414d89728b2f1c4c5ea88e71b1102862cb80a08c4b07e41c887130a9a24d433e93b306923df436182f30e09165ea078aa4814302842cb861b84e22bd22cbc3510a5645845fc4279871a06ae848818f92ee10a4292834728b902861ca8e6119221b8457a8271154a0d9c3898af5166e0dc497e87ef0fea1f743c7913f0b7e3e4c083897712c22dda04ccbf71316008c0d5852b04ee4b5c04c8bf526622f4c7d6861a813309dc29593c304f236cc2b2862b06560c4c44388890f9a1dfc40d933301321a7c2ac80a10b2e063c2de84fb1f85186e998861b15e62f4c97e87f71036156427984fb07b22ee230dc52b135a4f0a120cba5261106ae4c58bf7129e008c0d58391019e0904312861b15462aa432bc27d1151186e29581f90c36195c5fa4625a6863eb454b4241819e0e44295928904822a8c5fa81f90cad09061a8827d115221f455486651f3106ae1a8852b0dda06ac12089c10c3709f430d88a916762f64189802709f631dc5df461b84fa22a49698bd88357152c38981ab15e62a8c5e9837104e202cc8d9844119ee18645bd41ab938e06ac54b8a690626009c27984fb139906ae0d58ae7157e0c4c01384fb18ee2b8a0d5c27d0e26152c295837125a233dc30c86250c3606ac0598bff236506ae00292fd0fea1e3c1b387130e5e25d4595913f0b7e1b2c7c9810712ee2da447e81ab11ed271e4e38a5725a62b9a4e3d2fd0fee206c2ac84f309f6271c54b89cd87b22a3a4e3d2d317a927065798bf504e245824dcc37115f11bb64dc8bf0835706ac37649b98a5609f43148c69135b0dc457a437786ee25824cdd4b9108d262e4a78b9e851707e41b3839125660aaca35858b04ca332407c93710516148c71e4985a4ca4bbc18b93e68b7f02dc06580c501be116c994402f800a1a6c34e861d0c4e16fc37686b7005e0a9a4bbc429262624c6224945c87b3110449883d892d74f3c127495f84e20dc40f792bb2531256e13b92d692af0f3c28290ec8dff0aac37f494f82de008a49ec6c90c3213cc81d94d290df0d54a8b42419552295c2f88aa281bb038c12080dc8047008c0bb485786224c523a1c36f14151886437871e8b333d1ca4993ed07162d52159c00506ae0e0429585570d6a20bc4188f431e9a4a7c15987210d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c32e832d26bd0ac62ac882f1e8628e43968bb508b606e466882b10cca226a396c72d15491e767b981f90f3253148a4882b225243ec8e9479997da1d1608281b5105e3d1c51c94930f9d1cb64b9827b12ea4a7a158cf431e8e28dc4cc8bf4802700bc122838500260e6a122c02f02ea027c1cd82b1067e0e241c183a9074e04a40c591db03e632c44b584a91d12383409c8ea483e7041412281f310f90ac60a8802f02ea027c1cd80130e8a0ac481494d30ab220bc7a3872d14711d16017809f02ea0e6c00982b1048a04140da882f1e8e1cb66358af4848b28a429482448ce3534c28285bb9b0e3a541e8c0d51b750b8607d88e508b50ac65f78beb15e250c451a41f39e8e20bc0dac8af0aae14a45ec417d820a28dc4f688a71479042643f82b103f61612009c35f0a92004a04fc16f005f0e6c01782e10eb2323404f40bb8b161aba04fcb9f07360b84017916f11fa2e7c01782e1073645bc3ac91db234e18e429f85630db61d141e881710c320dac34887111b06241424d84a90cee1124633809d261602d486d802b0b761e64396834f25321fbc3f887f51e8e1f2c3c7809f23ae4ccc0be81f30f3a222492292cd27da02dc05d810909021dd463687c510ba06d43388e7291134fdc511479da7ee2efa396c8d1151d0f460b887590a7e158c8d3863923b60dac8b78dd90cf61e7447a85df09020f442548c6685f3110429f871104ae126c49d42e197e20e6c0178b9f05c20be48d3861902e20dac00d8d830f3209f451c8bf9177614ec0418e3310c222f49428b770cca1d1459b80b707460d343f78cb91e86041c4b0929e85f31cb40b8827d0a7e22245dd8503117a1d141d187ef1e863d1c51c938b259a4fb48df929f016e041c5bb86650dc23d9c17c848303861124223845b04d243b245eca390a7638cc45f8b76911305c413e8403010622243a283a3266e1fbc3fa80b71e8e3d0c3c793f7013a28e46338bb5259a4fb48df929f08b6041c5bb86650dc2222e0e18f6691134b0c36d93070206158449c472d86d6006c5fc42e185c22fc230fc0bf0c0d0b8601788d9073600bc5cf888b17f222f429f82d5129e0dac3ed8a3915ea02fc5bb888913160b843d58f470dc21f4c3f7861f0e59222e44588d991b250c457a48d982e228e2445c39b0e9e2fe230dc60d090500be5f6839b005e1af430d8b9f111622bc1ba883b0f06236447ec277154923666568aa48c370e6c017888b173e05dc30d88af939e2f5230dd40f0c9a0dd441a883b0f1e1e0c457809d0c36230459b80e300fa272a457c37511824f2c59b488b805e0e6c2f58bf88f9f40145bc46bd8c9644ac057824102ed184e1348c3c8bd7502c0bb45bf815a00a2122c5eb147900be122802f18bd09062a583d8805f05dc122839b0e2200bc46c8beb00062a8459a835317360c4c1d187f10f961fd43c7877f06d609045e885998a9a0dac3888c6526d230fc3094241872a1534052862d03ea037c34d81ed016e1994120424582ee2e7c01788d9048a2fc41cd8aa50a1e1af45ea4515892222ba287c34f0a5202943168515254a144422b881d0f061f3c2874515869e20c441d87cb0f06143e0fa832b283509165cf802f11b209145f843d986d61c44487424595ea2a941b881ef069e32b43f887f70f96206c0fa855917aa13cc1ec94d28487152c64f41f5814a18b410b402f805e07d45cd827d17d507d601788bd03ea090c13e8bf5073622c45e98529139e22dc41786651e8653144ba9438848707d45d1802f117a07e41cd83690e2222c45c789cf105e166450c83910ed2469c0bf8653019e33720fac177005e4d0c45e402f82ee0e6c017948903f20e442c280cf24c606ae076812b00ea097a0c7c6530c820612017cbed02ee00bc5cf839b17e21da42858b3703560c741898e88805f2e7c1cd817717e22bd41b48371005e024459b834d031e0e82017c37127ce07d459b802f16ed07d614b899306160e8c3fa878f0efe4b0c9838619013a1a7c07185e700fa4bba0d5c36908d6222c0d58af915ce2afc2998d9a835707d41c688c10fea1e3c89f85bf035507d659d8b2b0a5217c20c7c7f50f1e44fc2df818f1f25068e18b8193051241cc46381a3285207ec0d4c0f9005100be186834d26aa1fdc40d87f50efe1e3c3f887d9004e1fcc140872f06d22bd44cb846b0b7e2f547c992a5020e143c289851511fa23dc3ca81a903ea090c122802f01c1264e64a8b3692ef28dc13d89da91cf0e2c8d648d991ce23624bacbf522ce2dd230dc61b173d25ce5fa827b155125ae4b58af304f6295a4b5c27504da2a8a497c9ed04ea28da488cf7d11df0bcc3618fca91cf09dc13d8b9c91b32a1413e8aa2917b22f456b827d15e522f61388275173922ee1ed84b491170dd44dc46cf8e26153461f86ce8a5f14bc08288478eaa4722412c52b0aae3e1c8d2478595ea2a9451c88bd17a91b2e29a878518d518be170815b0dc21eac7a388bb0fa61fbc30fc66512d50b861b98311021a056c3d587a91e8e1f4c3f087ef05c1181e1b98da287372fdc01187050736187c30389110d9618bc13b8799195a239c3f747438b2e217a317c3511552211c31788ef0fdd1b2e2a0871308821a34497852707a6165a317c375294e230413b8a69117e276a303c7050c3e008c1cd86cb0e8605c444583510c0e09f413b897513b6) (ReplayFast.packedGroup 6 0x14a4576451998aa146415e4a2389261b149ca81849433046c36682f6942b02b4a5b886c94171b1427384eb07fa3ea24fdc5fd29cd27b620b84111a89276e2e986ba939b0d8496e49cb8bbe174c21c49c187de4f024dcc921188d0b5e07e82d69337123427380772141265e1ba836f142911ee138847a93271bec182498b8b56180a4bfc5fd0d5925de1eb8430923b0fbc2a180c10b0e2386062941c9113011471b480789ba427c0c746f188de133a055c889015600a2164c71303f231ea0bcc8e1236500662a7817702f21c4c2a2848d0a4e1124223880727e219ec89f8367072a49d41649309076e161c71d801901f61bc437b892110be0c740ab891d21b63962403c54f02f205dc3898545091a149c2248447227e0e544bf83b705921bdc40380fb04621dac134893292eb1804359873b0d5925ce116822b009a1b324b5c06f1f4d2386059844111c1259e78f8f1d1bde3b9c2cf86b7130125866a98d570d2635524a7c3fd0b7d0b2616487c2926324c46128b5a927709f41388b029263309449849398246046c014493186262c5a497cacf18b22c2248dc311170d243e31482750d3523f61a192c49113222401442b18dfa1bd481e417982f24b4c15848f59d4203546c745e58dfa1792472cdf51c5a04c4769487da3c6309c6518ede8be70dd41bf92b88b6b029c43e42b18a9e05dc0bc88990a8e123489f8103119e4c1c04e80a70b0e00a415884f309fe0164293843d1c760ff419f836d21921b84197927b0ab220c440b81931e82186422b8be8865f14ac2948be685631234197916282f316d42a781770562498c1b3848d227e05e427984ff00b243cc2ac844910761e0c5d887852016032c384845b0be51e16905878482f312340bc8c5507fa0164879844908b623e2158c163227e047c08c82b091b304dc76348d19dae385c09b8d42918f0c441898b1a8f2715643c980e28b6b16d445ec0b324c240a402c48898d9a3dea2dac8890a5614a45f3913f091a153c0bb85470e22149c22484470b0e16d436b86d104d20fec0bc84f109fe12a42ec86fd063a20dc06588af81123332444d13f0a9e05dc44481190591222689f848d0a9e05dc2a3888902da0cf41a0836d0a4e112445383fd0052116c07848a7891a151c0bc84f109e61b8493d4889a27e12342a7817706ce0314065870908b6055c0788345051e217c0bc84ff21b60c74666487d815a161a3cec1f90f3921760208c6690b3063c61e47cf8c9a02b40ca822a8f3b0d9c9b34799869a53322dfc0a70b7d1e164608b4c8e8b0a3c2c245c58b8a0d44a1b89b111aa1adc42c43b389fe0eca396c8c1140116d68ed8c3d0c9a1da2199c1f9044d0b9e2c68ce5056d0b26384811f0563161c3668930848b231c8bd82c482fb064c7b6822b0e4a4d72082c2e71056027e2c5826080270e6c009802f0eb6476ca47938302ea027c1af8711288205f4980831b0562007c0da81ed020a2fb42978244856300bc009839b0eb60d7c0be83852882470432291db0e220ac4633424594722cdc5528b7717f20534802835305020de4386833283e706ec40741b5874e0c6c89e417d805e05d45f6839b005e004ca47809f27061e12082c979005d004e1cd802f020a47041af944102ea062c0098c67013e05f475081b5070a07cc396897683e702cc1108744836b07cc059896a82fb0e6c450802e820b027c017839b0ea205d45f681050752004c633835f0e2205f461e82450f3a0b2402485b5034a02cc10e81b5069220bc7a38a3918d62bd43cc9149051e1d22164c1750ea22fb41af87cf059225ac4b991cd0e5b1cb444a881b0ab2420413d8afe85930d7c3e7875102ea2fb408283ad075202cc11492b1059206d41a181f304ea20bc3608bf48f9f24bc95889768f3b05d43a88bed02fa30f408283a918ce02743ce80490b6a0694059821d036a20d43c780df016e28e47218af522921e623cec1750ea22fb40be8c3d020a0eb4633809d1472390c57a879d0ab206d427994d3015202bc28a931f00511e7641a878f01c601f40f081bb0d0a09a2164c75102ea2fb408283ad07520d7c0598229256206d41a181f315f21b044174245873600bc04f801302ea2fb4961817d8e4a18643a88c67013a04140be82c920021f3c4178f43048a25ac4b98977239a1cb2122c8350f1e04141d682451472038c03e81e1036e1e723e7c559036a13cc6d4479d905e20d47a3878f0efe40140718b7500fa1a7c2f383a48593319c3a883ad0e4a05f450682c5059216c448d896b0c320274122417d8ea204143928619075a0ea4633817506be02cc3298641044206d44178f470f3a05f40f98c6b10562be40c28381037e33d23cec5850f3a0a3c3cc4671825e3772122c17d1c862bd2009c02f048a0e141cd835f0026476c8e085ad0e225104158c0eb069207fc6304013805e0eb4009824502a2027c1cd82b10e4a3e0c9028671036e07840f191a91f82474a338c2b1073600bc0ba8151048a0e141d687251f0648141af86d10dae1c440758bed0692259c0ff81bb08b6078404280670ce10ac601783ad002609141c2815102ea027c1cd835f187a4c1c07d81010f3a49dc15881b703c246a417f91d306860a4487d826085632fb461e9307020249dc30c82b109e6534c61e87110f9e19441e784ad2776123c4b381bb22e91f3e3cc81ff0c1e)) (q (ReplayFast.packedGroup 6 0x9a449981b908b517962a18a0b0d8a1b0c4a2870107f613a228fc07b003231f40668ceb03f23e8c389838506b60eb41a48fa9113a00644268ceb09920d6c389838503f20d248db8c7d019a3e8c7d4879d115d147624684d7966a21c2268c71121e5112e24684ae87eb16949b143258a8a4f7a170c16311390ac627f8438837f36b473e80d71a79026e52786cb161501ee03d809b00ce00641ad81bf205e415c0688227012e00c487941bf80f6026c00c83a91592151c0b181bf05620fd40338089032a00fc115864906490ac60df807b02c6151c04d806715920fd40448195007e08ac3538af322ca0b820dfc07b02c600642a7809b00ce0ea4564835b056206fc044844b037f065401f822704560d0c61582ff0ec206fc3298bd08563026c00c8ac900f6151c0b182b1010e0ea4225c7c3092a13fc28c42b180ce02240ca803f04561ccc15890c105c306cc86442b196f22bcc1fd888d2191026e03d801907522b241ad854f01360ac417084ff0c024e3a170c5431cb20164170832485630bdc246807b056213fc57d42b180f6219c2a782f700322b2404d854325ca1d6c3aa848d07520d6c02c82b1132213cc26b43f589fe0302192c3250dea1bf415b4325a1920c0c1fd8bb485ef05bc00c42f389f638ba0a7c5590aae13ec2998bcc813712341d4835b02de150c04d84ff15f60fbc2738c550df60bd4a1185850ec1026e2a1848d00b2053c04d899100b21bec1798760829f150c5df82f700e201bc57a8b3b029e262a17bcbbf16ee41ec2ee8b3a85c301bc0b1900f28960bdc35381e8856339649a789b70562288c36285f715ea403a158c54309d60c9482593f2813701640378163142a034450c809716ea2ceca23407b80f6026c15884ff010a021c28a80aa856333b404d421d891a21544d28088813701ec00c83a915920d6c04d82e1043a021404386011736055c22d80fb12e607ec22586a30c9220ac1138185039e0fd42f2421d8eb612341d4835b043a44fc04481bd27f60bfc4fd830506860f8415894d50c7a12cc0a8822c85c3026c03d801906b61344042808717360b82268c09b00f6123400c8ac906b6087428e913f011206f403683050df61bf42688bba8a3b123489f8518843b2b8c6fb8156813701ec00c83a9159221443aa875b013613cc27f821d227e02240368543091a05b427884d78dc2135c299937d253e53fc39a44d78ab220bc7a38bd3146a27cca2d8ad2843b0064564807b10a2026c27f806909ae406486d819504561a8c240409b8eb60ea41ad886b010a180445e851d0a3e151c10e8aa513f6078c0c9891d02a2026a48ec1570ad616fca6a91c2843b021c04294531f4e3ea48cb8157240e0d241ea821d173e078a45ec48d10d6021c042891d0a3221c41f7907b28a62ef482d904690d71d6c246913f011201a4035806d13f613b41f084af095a040c836485180f6214445e85430e22123429384ff091a253c2238195007e0114020886b045522f600c8ac9117a01ea04dc45b03f6026a428c07b00322b242a78850934b01a4036917690a30d6c1d487610a8a214445e84ff129d214601f8850929f4064044806d17712146006819510a208ac4d28abe917b123445e803f0a3201a45ec808885c30b840ab48bd87522cdc03683fb07de2d54551407b917a253c4368ae3173606f403d42f38dea1bf40c7898b09ba0bcc0fe826895c7048c5cd494f9592253c27f8beb0c022b8a5cfc1b3091a01d47d58b9f0afa3e9c36f84b097d713fc5ecc3ef166d2f4e6359471268e293a4a7c01910da2b245e98e5917b20f843ad848d0a9e2fac0a884b30a8626dca6a906d2386253c8644beb80322b245e98bd91cb20f842a7886d1cb201644db81510eb612341d4835b095e12cc26b94d528b20d2410e83a497b300340ca83a52a1207825e9c01907522b245df8bb9177e12345e9854309022cec906946497a7151498b81e9289a262a5e8c34303fa0c0c37a8184973f151c08c86cd173d09160c98244977f06cc5ba4bbd8902405c4fd882297772a3c2404bb98a8612046e690b709e12ed614882b6973f2e9436284e6973716fc0a88b7b823631c25bcc19515e639041154b779f56262a5bac83913152cde2a1848108fe43a42238b3695470ff41fd81b31546150c24184490e66180c41b81e315e6087c149802895470ff45514b5596aa436c5514b558e66182c32c87510d1d2a8e551822a931707a44c581e0967707a40f085ab1f9921ae43584b296732b0c21b8a00966f17648204b3585ca12c257fc4131f092bee2778c5495ef35446c380d91d2923d647a8dc0908b358c6a188451dad19c63388e1695eb01c403381e895e706540f14af1a93606124e4cdd51cfe05044e44ae78ae2424a571c1e915af150c1f7848d22ee413c4384ac9875a006234bc69720a51a661d483488d2f1a6478c86971e451a6634a86991e352afe8a9822a9553183495a4aa783264d747b64aa5836641442764aa3832a022206acd7f01aa341406c8d6a81ab35fc06b80d519f9112e0fe8029089628da550c15119992a5e26b83fd21b63332547d20d0d1d29e682b806f07fa13b24cfc543106e267c82c894f08fd29a611685b1044d295e75094b3147b23d49818dc094171b142a18871141601641a446c58a461b141a44a3b8a4a512402c4a37805216fc04d4a358a56) (q (ReplayFast.packedGroup 6 0x6cc7ee416d8a9e05dc17080190a9e05b406280cb067e137c00b8765011a11fe43f8c6682db0b840b683ef0a9e0cfc26f84810eca19dc351867312150cfe170816d0a9e24643b542e18a9e05dc19f82e102d90cfe0b683ef0a86153c19f8f930eca1ccc3b4433f82da0fbc2a787070a86006408c833f090211fc35186730cf611244248764867f0c741f787690ed64f9c19f832d099607842178b3689970694026804918cd0cfe18e833f0366099c0f1927718790cfe18e81e882db153c0bb86550a9e05b426f88cf0ec906ce01f885c82db1c7432a816d03661a9c19f874d0a8630f4268852108e2276c278433f8caa06cc352816d0196031438e854f0e0e150c3b283951cc224a426d93c11e6e132c490845b0b5212ca0d9c16d01961c742a181b30d8a49b4864416d8e3a19542a1854f1f2605b43b2833f10a21a943539459187a4cbc1fd826890a3153c38e8f930eca19542a181b30e67120486486a320b630f20d9c1b307fa1b1238ec867023e19542a7871d09be005c3b280891bee00fc633471d8a9e195438e8765023e0464383854300321ccc36286a50d4e120c22484471093080c1b58c3d227642b2399c1b31f5619dc240471d8a8619ec1ca89628cab153c0bb854f0ed61da42a191e527ce1c74a5080cb0ca91c762a7811f0ed24f9c8f2876b0a86195632a88cf0d8b0c742704655a89a014a2eed05f129115ae096802489c3078c86e81e8838707e40e143af89fe428217bc1210df61c72158c5d509cd07f69e581511399065e0c9926527fe078c0358ac7014e2a9a0bfc717234502c61ad819681571bd4a65407b822a4a8c1144053865a180a01bc3ef0a864ea46e68a8e803300641ad807b00a624dc1c280ab006e4a2c0fc81cd03720ccc95885bf29361632055c17f003201ec0298937070a07e41ad80b1015646cc059833300621eec3a440ab86b607e40588655070a41342ce80ab0bba0734a4d81fd030905fe02982f7019a01ec7ca8019126e0d6ca20831b0f3a0ac40bf81d901124ac4199914d02a215aa158c35b03f20e1436280cf0e220ebc2c2417f8032014c1c2835b03f20bdc067807b0f3a1d24a4d9441126e0c6c36280cd1f2a150c25b884908060fbc158857f037607340ea8733256234cc1a48cf119a605fc270865885630fbc30a85ff056121260298019070a0bdc067807b0f3a0d6ca2081f9126e0c6c3628f9500b20d241d7c85f10a105fe388817f234d0bde00c80530b3a01ec49b81d329810ab66b380d91a01014e156801900f60ebc6768052855b014c65f8cec832f0c6ca3982ac80a7014c00c835b00f6510417b819709de22720cbc1972752014a2e3c52b1819014e03d82f7032e12dc7508f2d14ae02b4424930320ae0ff46ae805300e23bfc73b85c707da434490f4849a98251e404446df89f62b92347cea11e5a38b46c78f211cee00b489c85bd047a48c20bfc17f031d0bee2fe8184832f0bec03d8019032e0ebe1ad94411159065e17d819700ce00641ad807b08f208149818089070e065402283af03be00b47788f21274a3bfa0cbc2fb00320d6c03d8473032e0ebc1a090f2832f0bec00c835b00f611e40cb82b10ba2076c2ff86df03fa1804347419785f600641ad807b2882065c0ed88af0d42212411548af832e174400c82fb06b601eca20860307ea21260a88867074f37d4716812f1ab9065e17d801906b601eca20825d08f2150c0f281970dbe21243598823074e219c10f86c32191212685a8848915b219c44e484988f2150c43288672191204e5728437144d07f60fe937a8dbf0e2440943c99fca545217dc2fb00f600641e486a12982077c0ee946c879322bc17d807b0792089435943c9915e00641ad807b28820bec33b94bb0d661634110871502a20e9c1a486bf22950bee2a188ad20be0bec2e8868f0c06111c62242fb915a42d482f801900f60d6ca20886505f60f241ad944102de150c38891a7044a21244a481e5133e373427f928709e10f2600c807b115a0d6ca2082fb216a219482f83c911ea064c36f94c1202e07640a88df51e623ccc73b8ed30542257247ac01906b601ec11481fd28ca054447a42fb8a86035485a835b2882219482f891d234e252463391db09520bea48ed05f06b60f2455f822d03b251ca456c01906b601ec1c483af115a077ca6048ad803201ec1f383890d0222b40cb88af123a405ca60491d82a20814750802d1b8239dc7908df51caa00e492748f59d4200b46e08e771e4237d47948e55117b00e441e818c915f01ec47a4877853e53ba39ac1f90caa02c40dd8af10e91070e0e18735069121ae67587608c7b16740e18876815716740dc80aa8bcb01bc7d4451f827e343203dc51f003201ec2a782f7075a21341c281f906b6314431e886b0ec2161424684ff113a21c417a85e490d70fbc2a1838503f20d6c33f9449209a15fc51d8521019a0d2439a8fa90e661b0c4c848518a860e140fc835b0d8a149c43580cd08e61d24428857e90d7150c826859d0d16409488384f08c7b31441d6884d0a860e140fc835b00b20d2431e87610cfe41342bf80cd0e6a1b14879913f08e21d24428d49b0e651cd614881c5125918f61ad838503f201641a48c510a861234879913f088e18f4066885f0e9211cc22d949b0afe1ccc50c8c708e673ea4a4684f08c7b3144826859d0d16) (ReplayFast.packedGroup 6 0x2dc7ec82fe8767026c1d9882e95df0eb47a243b3870a524c0ff835d0a6a0eb41c08f430fd223141d983fd08b62a5c0ab4ae3905e3d1c7a18adf933207ce3ad81f2957f4a9429a8abe856b19e415a4acd8a522afa564c31114212afe2ab8533149d2aee1ba8a4e954f06dc7b29148954b469c2f087cc954700c40e14a9fa34a2e1a52aca5518192a3e5a591a514d929fe22d815694c329348d289e094af287c41689d694ab469455c4a49905e3d1c8028b82946b14d49524a258a8a211a511c3151099286621e84d0942b05bc525459189f616449fb4a0b86fe1c345b9416d812a3cdc987409b81362bac505809b02da285450c89b7114a2fa250cc16f145e50c45f14a1582da026c50a897917d128560b6809b02de28544dec9bd133d285604d8a2f23ea3dfa505c09b02da05bc3658a2e93bf30e42b2409b8136277c50580a51612144629485109417277c00c8a5c93bf14a40b6809b0d96277c8e2816f1499277e00c89de93e305bc4f049df82de14a436589e093b725e458549a19612469452e491589f62a4a42eca51234a27923e1ca49234a277a39ccb0d234a2982213ca0b084e369c11e8d9e8d3318a431689e28beb18a43168a7e84df04845bd87c28137026c2fa86df13b63b041bf853302da09bc3ad835f1f16181430c85290aae49e441886e1102e1a62396c387118917d60b6826f0eb6276c38885290ab220c440b85f502de523c8d386190e5a43cc21e84570d9602944f2472d84de05b43ad91a70a5217d48ed86190ab220c440b93470dc21a6638890f3070e10f48748457095224522fac5591062205c417816d04de1d6c4ed87110a52523c8d386190bea298487980a5285d17d60b6826f0eb6469c30c948f02de14a438890f3070e10f44628457014a274a137c09b13b614a40b6826f02de3b0427985330aae20bc3f486df0be213ec512426f8bea15644ed816d1616150c00c816f070e09ba2fac09b0ab220d43c7882f02da17d400c816f070e23144f88a2513be020c052826d01c517d60b685290be200640b789a1070f1c44879844902fe0fec1fe82690e590ad62fa86b08137026c0b6875b056a13cc246889d02fe1ce440742b5813605b43ad8a188137006442e801902da0d7c38882b5013613cc246889d119e13440bf88710892080c4a28698813714a41f7809b0a66155c41788c500320e1c4d089f0918b3d0c7a3854323d24b34462929e934314a429985570a86268450a89d2934314cc2ab882f1e8e150c8f48fe7259a23162908d40870f14a404d85330aae20d43c7801906fe17c435a86650d96277c052826d01be02dc9d442b5803205b427f82b484df14a4365826e813700644ed852902da2314279809b056b1234438889d06be1c441c38119024213440bf84490406161c1a483d71342412c15a84ac918b00641f7854313b614a42ac88c5160e298450ac27b0c5a029451a889a918b276c511855900320fbc2a1852904de0df4462949c84df20d43bf8a4b13ca28541374a3784f618b40528c4c84df09bc31680a5146b19944284a2382de05b250cc4ff1e2d285613682751569282e74d8e73047636fa4fbc9f128b62b324edc8a502d926f68418a2e936f14ac5f349a5869e0d4454f499f89f62eda383c6730e0d23e63668a3683470d840d141f584f607d2023c4ff008d1cce29088f8867f0cfc399471d84e21c722eed0b50bb925fe324897e91fb0d8447e499786c2465a382c7190e09039e1c180e685e30bc4812499186e6265a4c5c019002510862108fde931307e48a449638716332a2cfc59f1311224e1bd8892861b0c34a87495d86e632e21a3c3472625086e29c821a929f0da432684dc92331c4487984490a86048448c900a92930c445b74037a75200dc2ec8c348b8b1714947493786e20dcc4f9491d86e20dd41b989f6918b041c44e48a78a560d4401241618702058243fc3ef0a86227427f806f1f4e3a6427347078cee1c1a39cc8710cee1bf443393a882c30fbc2a18f471e8605840af80b7020e4ea46e686650e7213c23e6c3650af21812396c45b12651c1e13486a3187917161a8883110763d343c189b10e3e1cb4462839e89bf2d748d28a7282db421448e84b709be00643838a35161224dc0b682cb0f9a0dd429988b729da155c7c385c48f9b2bbc9988a608e0f137c00c891d126e09c443f44df923a50cc26f8ad515be006452a87070a2320948d286350a22455226fc91d2866006449b816d0242402c26f837f091a229c44e87cc926f24742a7872702d924b61888a7c923b151c0b681212016031448cc0cb0e22123422d817f132226f449948f598b22e0a441c37104d632b2424cbab0be22ec2137c62d04dd19561a7888284df09bc34d416d803205b432a8a8b1232212447a8533104a2eba424c01902da212432a854f25f223d426f49198caa2e52428c83123ce20d232ac16d0032214432a887f11eb142c49888af863a3b4a456cab9153a273c41d87831e7229f243fc32f10fe4b5c5f49331181921fe55b88a915712146424816d0a9e4be2424c01910a21ccc424485da34e476c2d6817f0cb9214600c833f109305b4750474d956a18a455d47338e3a2b6c13d8a548e3b09d41368a888e0f29540528ad48d8b0dc497e8cad156d195613b827114b9137e5d98ae1151a47145cc433f84fa09c413b8a5a85c3)))) (q (q (ReplayFast.packedGroup 6 0xecc0b785290636213415443b3a91e14c427b855510623d346068b4d06aa1c8430c8801006700cc5c4945b045b05bc52740338a6213dc2aa882f1e8e05bc52782a922f202dc31e401782de08b400b809b0026273c4178f4322b214a41798a110136004c29482f3139e00cc4f988350efe13dc52389e104f6029431691f307661a6a00bc22d0136005c00989cf105e3d0c29482f305661c44009853307061fac0fc863d0b0a203e147912905c51fae179803313e509160a88244845b026c00989cf105e005c29482f30eb605bc0098f4306ba510415941538dd6208200bc16f002d04164e9882513e903763b08f28802f14a404d801305e613dc082816f0136004c00b85290a6613dc2aa882f1e864564179854f0ec223a450840338be2291a00bc09b002614a429984f70aaa20bc7a1915905e6005c5088a2303f20e144188f4d06ba14a45268a0106aa1c8430c8f831002029c31e8349019a37ea00bc529002613dc17985330aaa20bc7a182b306ba27cc9a386e100660c5414488eb002e0efc44f91a910d100ce27b82f313e64d1c37085330aaa20bc7a1837f0e6e293415988350f1e20c47a6835d14020d543908619063200cc04e80dd0106204c30081528067055c11680fb12e606f4019417d82fa02c20cac22d04560d0c0fd819508520c0a3a6cb8517ea329c52543018a520c0442e4739a24e20ba396ca5b234a2c122a2ce35075a3852288d50316b50c06153873885e70e0464b42b3a2b22842154ca4f16162fe4153c37d192d058618982b281570dd41b98a328137026c17982a70e5a1c441798547003205842a7851101561514180894905e6026c00c8a9d04ee498c7fa8107133e0aa45db472d85e6026c15380ab0a8a00644d2830117ce2dbc54e8be904ee14ac1b785331ff51a4e54e834f145e2dbc29a85f586e6215a2a2c16101562e52180c30105e7153c0b0817685670c44588416182de02ac517816100321514055853517c62a745f494f5114a2f9a0b0c0ab145e02ac2a289bd05660d7405585450a661cbc00c854f0ab220bc41a8f471e8623140b0872d1022491480291bf07c60ff41fd87610ae602dc3328eb71e2e3ca4224845b0d26055c1798a9706322d82159c01901562a6c4be8533013608cc2ac82b3105e1cb45f2454582de026c51280ab17d2151404d8019015617d44db91db234e18e432288cf099607ca2fac5330a8a026c0558557105e3d1c7a185f5234e18e456f8a2e8beb14cc2ab882f1e8e006434880ab013608cc2fa809b01564734517454582de026c51280ab17d202ac3ad85330a8a20bc7a380190d22026c119874d0beb28bc80285f48e9b20bc055809b15de28ba2facb7112460acc53b4545936e155a287d2130c210e664398660829f09dc28740ab8156026c0a782a78d1a033c4b2414f854e053c1cc854504ee143c604454580322ae21ccc2a70a52256c2a282a7029e0064456827d1565053e15380ab0a52026c1cc85450bea0d3c5c4831126aa1fdc40d8ff5029d17d600c8399157115e61898b4c8733151429482a712b6273c41d878310661e8441787dd06ea006404d80ab115a15e4190839924c63fd446e8107122a069ca8a82dd14e915e6496887a8a231da48ed91a70b5a19743068fc6854f02ac0b78bb10a5200642a280ab0a2205bc54585330aae20c441d87d9102e14a40b780a50e22151c24688cf0a4e24c418e843d08ae186461e86c90e1a2d6c590837b06a60a04153820b040e32243f545118032393c2bc816f1766029428845798a662094707454581560c06558809a85c70c644e8426786364c0212ac6791a6907ce1c2826903e619e42fb81e504c60984046c067011a07fc22d8c668157153c0bb82550156229413380a50a222932133c01913c209562a781770a6a14a42ab88350efe1e3c41888170156026c13382550136006405585350a52155c4178f47200a33ac53e42678a8a211c29485350aae33ac52440d586ea506a055c0ab146a2b32055c8350efe1e3c41888170a52035412a80190156278206ac0d5148e02ae2a78177105e3d1c29a9005106a1dfc3c78831102e035400c852905c602ac5248255150102ae04d801905c620c47a68301106a1dfc3c788170a5202ac55c8255814a18b413d845701be1a6c21e80b70cca4ad2055c3850a6a20c440b882f1e8e14a455a80a5063206dc10080ab0dfa099c30c825484cf30f43428579030a0cb413343b3816e19948f043018032295217fc74d104a18b460542e3905e1cb42a7882f1e8e14d480280190ec215cc1718f290bea2922171d1cd013508060db91d30602041c62b898681ab14a455f854f02ee14a441880d51e9a08043ad91c10c32205c171801913c1080600c8a60820b14cc4f0882d149903562a78177105e3d1c29a90051062205c00c8529013603543ad91c10c3208040828a8105c7029412aca1908ad04163ad91c10c7219141ae93010e220e1429a882f1e8e04141a1875b070a203c0f986790dfa0c24131810718ad08063ad91c10c722b8a06ac82f1e8e14d4802801905fe03544748af081ab006404d882f070a524c10081ff1e863d1c4cc8255248a02dc1ae93010372074c0ea845b01aa1aac171914a85ff026c4178f470a6a401400c83b315e20eb417f4af19716209454042ff870a14d44178f47036e19fc13091e10686) (q (ReplayFast.packedGroup 6 0x14c42a988311e9a20bc7a38e85192e0c7c58485292a2e1c7c4fb86c9006509461ad801707121c4c04d825103f20b243468911099109464bc8251149a14a44c584f70a62154c4188f4d148e51ec59c42518a52262c27b85310aa620bc7a38e85192e0c7c58495171605086e1e084b283430a2418b8a0c812b02540d042118712254498041fb872a1534a2693091f76236c98d8943058d068646d9308832b25e400b40c9871e3242019c38f0e260d84144834903f64e5418a942903422b1c1df80751fa5005e04d8017072e00cc017927f10761e0c064819504fe0e8c13b8ab8832b005c04d83970a9e08440ca817706c60e2c26f8963018607fc90185d90dfd065600b80330af2005c019809b072e00bc294821b24fe20ec3c180c9032a084427b8027074609dc9db8ab4832b27940ca8a048423032400b809b072e00bc93f883b0f0600cc55c88831615065618993be8193005c04d8397005e49fc41d878309ee14c40198195042209444d7828b019209e413fc311171109e61b381f907220aac145802718161e740c987111e824dc4329863719b909460fc927f10761e0c41887d909ee14a410d88c7004e09e41c883b30b0a09fc5a6834d0f322e0c45c8251129d0ece1d98b1b18b22d3a1d9c799281e2e0a13cc99111822812108c397005e49fc41d87830f0a0844185831115a64bf464a8b8a84230e8c1388b0a83fb09c479c4195802e026c1cb802f09ee14a410d80330a9e07f40ca94890421085618980268423281418994c5004e19fc52541fd802e153c0fe8091158107f600b803301360e5c0178529043649fc41d87830162281448e88c08067005c1cb8529013600cc01794ed12b61bac0fe8a7d0136005c01981fd0a5253b4370895b0422258c52e42118512273c41d87830a52256c13892fd07460c2c5068ab683fb273c29488b70cca0e5c01794ed0dd6086c10881fd042a1c4413c42a98616325213ccacf14220e443ce8f9926e218da10ac83b0f0614cc5c38acf14220a2c06441fd939e20ec3c18529072e00bca7686eb0be209c497e8b8307460c2c5c3864d03f908461cb854f032b02440bb40c986a2545c47a403583a23f4a019c017072e14a404d89cf005e53b445b883b0dd619943c18c530066005c4e7883b0f06314c294895b042229b44e7883b0f06314c04d8397005e14a4a7686eb162e19344e7883b0f06314c04d8397005e14a410d80351402032456140358c9a0da44e7883b0f06314c294809b072e00bca7686e109ee086c13883a3061628041c687cf032a09e404e80348423005c4e7883b0f06314c29488b70cca026c1cb802f29da1bac37084f712b60dd42998211025a15ac531847b061632ac5294211802e026c1cb802f04220d444e7883b0f06314c29494ed0dd62c6410d80b11405084600b89cf10761e0c629852901360e5c01784f706ea14cc012847b06160e5c01794ed0dd61b8427b821b06ea2d2c58b85c5276a2b0a019c3750a522d1458b85f128362b0ca628a6c802f005c0198bb081bb0294316827b0d3e0854a3380e280670374019809b002e00bc8fd85290a9e1da410889cf105e3d0c8ac836b23b6469c2f085ad055205dc3688905116a182c5ad8391036e5032108c4f705fd0376019809b002e47ec4e7882f1e8608441d9908501ba0e4404885110e6219949a480cf24c6480c142847e89bf0a2418b8c1f08524a7206ec0170422421404d802f09ee14a406e43b3842214a404d8017005e0bcc27b803323f6295c4e7882f1e8645644188f4d0122137a108c09b002e00bc01991fb210a08444e7882f1e8645649db8b5a84232c844e788350f1e20c43e5870d09ee14a4545894d15ba02941a9837f04da4d1c0f79181042e084407191f30b221b8c374866b0c66062403f80b9171a271c2b7860119ae1ddc1418a3e85ff2a2c4168bae8387032441586490b1a162ca0840c983f20e341b38f751002029c0e1834904be03246fd40b1a27e02c2019c09b002e153c4e7882f10623d0c7a680330ed20bfc285854f005e456429484f702ee02445ac851116ba330493d42ff802e153c019809b005e273c4178f4322b214a417f817705522d6c0fc838d0b0a0c06147913f0c6e09e217fc033002e273c4188f4d17562c84a3d8bae8553212456e40338136005c01784f70a524214019828b01bb024428885f324f500ce04d8017005e273c4178f4322b200cc5ad90850f9e02c613c816301960314384845b22fd00ce00b854f0eca273c84288311e9a503c5908529175e2b741aa837f0e421ad430c8a44802f005c0b782a9016214a404d80130066037417f874d149e14a427b85310aa620c43e58c9728b60cac18f81f515010bfe18d8c2081bb14c42a7857305fe0372154c16f0162026c0098033295613dc29485310aa620c47a6882f1e8e2174180945b22f22bc4122c0b7278902c604d8013006602c40b782450a5213dc298855310621f2c5388b49140a28dc64b42458a5213dc298855310621f2c55c8a4f181209ec31680a506a63cec64b40b18136004c01980b10a521d6c8ed91a70c7219140b784cb03e60aa20bec10f029102c629484f70a62154c4188f4d14a900ce04d8013076600cc122835d063605f405842458a9e1d84058417d848a05f2019c09b00260ecc294853109ee30245a6886f181a1c4401943b38a52) (ReplayFast.packedGroup 6 0x7cc0e181090016026c01784f702a62db45a9837502c24b0c36d8559004e20ec18587832682506c53b416182c2009a0a9c4f70a660dec37581530a1249ea0e4c4f7042904260fd81f3001600d40e1836b0e22153c3b491a704960e3413f92df0c1e2a943e6827904420d1c43a8c67021207249fd427f89ee2e54128cbe3042a2cc2125cb9503420aea0fdc1c3013600ba0e1c16f0016026c0e18bd5001613dc29981fb0a1209fc0a98a0883f70bcc00b87391411070e01a81c300162f8c27b81fb26fa1d1a0fdc00b15d647340058a2e83e7002c01a8533013607cc0fd85090a562f945eb84f704a250cc125852b0122085459941fb83e6002c01a809b073613dc00b882f10623d0c7a6915904a20a145c18b7103f62d4a142c00b002e20ec3c1882f1e8613dc5f18747050a2e5c5768c2d18a61b844b18b32850b002c00b84f710623d345f1856503f602c4541425182de07ce005809b03e614aca3883bb17ad07ce0058035038613dc1798017145a28c44188f4d03e6285c0fdc375115226c434a918083e70bcc0058017105e3d0c3a389eb146220c47a6856513b207e41b3915914120e2c299809b144627e41aa8f970c32200431e880f069100d60058be903f609440b7800b013600d400984f703e61c0c16a82fd260e53e41428b6f153a044437582771c150bf6598895516dd0b56284850716a6144454c41f384a2002c04d801303e602445988c530fee0b1e40d927e8583002c5ca425183f6026c005801304a22e5415d81a129f21a4a15dca2f131e2cc2128d4ab04a209fc4fc8955141109fea1a8b6e84a31d6c59e424b96e2054e8ac811102a507ee197803580162fa401a800b03f6092c0e184f7185a1bac0d08b6e849707ec005809b17aa005c41d878318a62cc20f9c00b03e500d60058be90496002c04d83750a660e5c2a7876517aa13dc1798017185a4604418883b0dc21bac3328f4d0f0628bc5f38b6f18a60d44a1b89b1071a2cc401286c90c320d8c144830b0d5600d4160424b83f6086e0058be883f7002c04d801305e628bc0f9c16f1729070e04d800b17a90706088810f140d068e0dd88dc829f469c31c81f323b500ce1c6836703f2070a00bc53118f1002e0fd8033002e068ca0585290136002c1cb802f09ee14c42aa882f103e0e542a4821b029e498c264868d019e041c37084c7098a0f8c24484870892111c125828518224c6c633865d01d2497c61e80291f760aec90281c084971324931811d12da168c1ef86d71b29053e0a78b02843707ec0d185290136002c1cb802f09ee14c42aa883b0f060dc4441827111823ce453681a114f907ee00b80332686068ca05809b001614a41cb802f09ee14c42aa883b0f0624ec1d1830b0162325449841a38a52026c0058397002e00bc27b85310aaa20ec3c188311e9a153c0d181fb0ed63e5419f86c5134107ee0d1800b072e005c01983950a9e15a4294809b005e13dc298855510761e0c4188f4d01fe04b49f48a8f11820dc44d088dd24c60bf454f81fa8347002c00b80330a524d0c1cb809b005e13dc298855510761e0c0d180b1125d085e0138b82829f053c52e41fd862e4fea0fdcab718b229f20d1c4f70a62155441d878303464bf40fe8b8683470dc446081a325fa2d2a0a3c09b073504161b888c08017051c00b80330a52026c082802f287a14c42ac882f1062207c40b81fb2816002c93184c9020e1b8426285171516029422b862d1755002e04d80170066051c082802f287a07eca05855910621f2c41787d1067e002c33286870d02184c30c90f90cba226c2d88a8915b602940f78793042e01f418f824b03c9002e04d80170066051c082802f287a07eca05833f0ab220c440b882f103e14c429493090dc2086c052859123e61e4c05b808100fe3e4c08384c50a2e122c22b84530c5a18cc878894715b61ff405c800a8437051c0828a8a83f714c417f419584f62a2a0a3c251020a14a44c584f70a62154c00b8033072a026c13f82d5032a1a1c340873b028e230c48591ff031d051e41987a11062205c4988269028e30f46338619031e0274247821b08a906569a1898b09ee14a4298855310661e8441787dd2612065413c934306d20e5464a92c3020638ec18588f1020e05240fd807d13090656370819484ff02c40194279801e0034056847e84a304144c58033002e026c2a782510ed608c43329343175e2b7429484f70a62154c41a877f121e2eaa128c529131613dc2988553105e1f741ca854f06ce189407f85690dc202c40cacadd13162d6c590811106ed04160b780338a9e05dc00b88a1032a14a404d839b09ee14c42a988311e9a205c417881f0066005c2a482510f861a6413c81050d1a132437082c713c6029413d827e858f14c441289e084f31a642a4852909ee14c42a988350efe20c440b882f103e0e2413a869b0cca1d2c370827913c6029413fc45710a2145c1f184c084f347144f042518a5213dc298855310623d343e5882f1e8e3a1464b832b063e09447ca835d075a09e40fa9517156d09e64178f4704222922128c72d03ea545c52f4033802e228400b8251006642f4426403384a2005c4bc8033149a005c4bc8251006614a44c584f70a62154c41a877f10623d3452386290e3609e413a89f284f31b2444d869f0cca179c8d883ad032d00ce294898b09ee))) (q (ReplayFast.packedGroup 6 0x1134005456f8136004a2b5c10326990fe61ac83f88137011c04d4517813a40a2285c52b003907ce9c181f285572b0c011803b004a0aac9c189f306b22c24295850b14ba262c3279305290a0bcc585450ba7062c2429583570a162b3c14483150a2e22042f6451787061b044ed450b8a563644a2d87a709e6145c36f43f986365212155c025055627cc5818b090a6a53d49698a5c855736bc38883590a9e1b6c961850b26d2233c98381030c7e0ea485c84630152279c15584b5030a14141fc85f9010a10d201dd085004705bc01d802315b9155e2be93448a1f05bc592403b8076008c0b78b20898b19c409d81351b950c0e0f18c7324ed090668f8d4302623442111c521044500ee0b7803a8447255c259403b8482156c012854f060602442a684410e26149c6d78363072a088c06280cb0075088e2a683951f264ab4077901528ae1a0434382030dfe0aac2b4936904450c0e38984c48483008c0b783030a9e0904012430382de155c287839b287a00940a9856b06fe4d1c8c086e10a2219941c682892932058c18b83028ad714ac0488b5c8aaf05bc5d844c186c24472023d26100b2011c44e424186ca09021b0c6770882209c411858107b6119207fc34f04d6528a011c02301fe2b0a120c6db0a1652c43b440ff8482008c1cb854f161214ac1a884c1072a03fc2b4876b160624ec11886650d0e3d443158a5d00320d844c586ff0a62155c418883b1e9a1e0c0c9943707461b24185935c8983008c58483510a562c2c299837511aa2c0c26084cba5ca0092260c3751612297413b933119e633dc455850f127a2baa011c02309821c441b88397004a241c2358b4514da506c3fb881b046e49fc2658b28898309c401183710982262c7ff8b4a8983008c1cb866308f61fdc40d87f11e9a29b45478b4b166214ac2608237002e2d34594802f0e26119a011c023048300946d782408a531d9476e40238a5209c41b8850f0a9e008c298856b0a560d44654456b8a9e008c0488c0d123603fc27b8027180d156e96980248a5300942a7850f004609c404885130a560d4497e88ab0fe213cca6985179e9a1882289c153170d143e04d88991b5e026c2208709197e016487944cb88ce00ba263d1b30f423d82262d261004913064dd8882847703e44cb423789f6156211ac14d021a08d40ad823b046e1f7a236c6f90de6110e2c0844288d30a041a987f108d21f64a6344698e161fbc3f887e51e9a1f02221c46d08d20f6c221409981321fc223fc4571aa111de19b900688af27b412844539aa647e42058d48887f013c1f0407780ee049a1e3c7c703cd0cae1e38bec83930cac34086870e7607220f8c1850ab607c215bc2b71046418a1bbc3811e8e3d0c92292cd016e041c8f093cd06ed0f1e27c8bc0877f46bc83a42d9a6d21c44341868905b22414134848f0e7e137422e84b2876718147c585ad0f690dee3f7851328110dde1c58aa6868f0dac8d584ca865f0d0c1468cdc83930da40e48806865715241c783690e96237c26e942d03910c06246850e85ff0da43088641120907de21f86670c3a07dc30442fd8392137216ac27b06ae3d3a160c05b1ca10aee5748482850b168c94d427f8c0a3e2c2d6865d0c16186a13cc501277909467738f0d0826354a110c3690441092e2378fc48443194c672421783f20e2c3a241c38a0e38020dac713064a1bec451416186ce0b220a7c9890f3a1d22064d17f005100ce17a8852804b00d401280950066002c04d854f005e13dc2f580c9172a0c440138be281932d4c4a480c8812b0584012c025006600d4005809b0a9e008c27b824b16de088404a8b970622009c07f8be4812b002c019854f0136008c1258b6f0a56005c41d878318b22e5201dc9e7012a080a012c0250136004c27b8033006a002c2a7803b0386502c13f40c9842e2d4a01dc0130e2624243a88797025203248d38e310a0a12a4252840318ce372c70e900100760f1c6ff88030ef2053c14e8e16829f469c80085ad06d63e14102801f036a42e4307814f0cb90096005824b0136004c0198931172a2cc427b853116de0d341b789b70049092e0b782218136004c019800b09ee28bc5b789b728b507ee3cc920f0ff5070e0058033013624c40e18b31172a263c51741c396d228a45958b8f021a14d41a6895c821316844c040c98222043c50440338192024404d8109006600bc27b81c30016094408482c0828f0c0416440338212032401a800b0136153c0178b95006649fc41d87832512051a019cb9503f62e5427b853100662f9c5988a9d11c60c4c10dc27708ed07ee27b8531028e1fdc40d88e317cd051e5f392fd15d504260b780c9a10a04240d0800b145e03240058035028e49fc4178f4725020df48bc80b710623d34389821a8193042406480348213042484241c98da21b5c46641c3991e00d2084c10902c3228401a4109806a002c04d810904420e6c0fd809b001600d4084839b0442005c4178f47038605844fc81c9142d058600b882f1e8e00d4005854f25120582110c39b136e005c4188f4d105e3d1c3898a2f054e45e405b821a84230c64108421b97ce2f8c57585650c7a2a72084c00b013607cc5ea810903f714aca389433131e2cca084c017105e3d1c08441f392f200d20e1ca2d08462e4a0b0c423054e2b52084cb95084628ba01ac21b006a) (q (ReplayFast.packedGroup 6 0x1d1c1638894830f15bc1dd81870653006458542ab8882168a0c3cc6b1e8e20bc012927f0b89006600c82ab030e008a152c4c90d1a154a0c3cfad004902562958531069a009418984f7002e46cc05988a7106203cc19487d91e9a0a94390818729b1006600c80250b320aaa00cc09b055602541aa852b003200bc00b88311e9a1c8430c802508821b3c2324095804a0ef4526843700322ebc1a6831306e20e7c3fb881b077a293404a80250e2608dc2338bca812b009404a84379f5a2c2204ac019175e2fdc27b8025004e301c389847b0fee206c6428bcb088202521dec019175e0d342a78535131e17d45fb8727170d0aae00c9084812b0f4c22b8d8880330064155809484230d6c264868d0afe0ae41644095812a006497680bb04220ef421b8a6d1bb6280221bc21112f202ec5a243bd81762d2a108c211012b00647d6809484230064976821100320aae1558094842308441cd880d012908461de835d003214c427b8559105e3d1c21b94f513c236441088a7c886f13dc2ac882f1e8e2934298835d003236441088b86877b00644bc83bd0736291c29a84c919d61b844898b82877b025400c8979077a005c11b852b178e40a4346855b015e165a1dec979148e14c41ae8019105e13d47a3821085570d6c1c48c7d0d1a15fc3218734803322840b7801882e7011c1cd401980320aac01d8b4b0a561b2c500401982e600641cd8531012a1c4c1de8355236602cc7cb86190ac90ef600c839b09ee15644178f47149a31ac5844173812a25e43898173077a15ac07e89de877b14ac04a8b03148e10dc930908082e700ec04a8979180e293455b8b090a6a05cc13d8c81013a020c81483bc8b4743cc009456b93c2303c52e45658a922ffa2a9c2b9138913d64178f4725b22e0a0bec4f702f90f2633f93a882bb13dc1e4853109ea154a06fc0df1a320572297c069024d0f661ec8bb08a3b0c4c1b888a6876730f42558c6683930da40e483b2828f0d9c0a343d9896e144215cc2b907b104262a5810888af152c48f429789e6115a137c38d04dd00ee14b803a8a37123443f45138bde3e2a139c4ff0a39028613980a087b30d0c477410998ca0f6201cc0390211142e4df802c863714c418d43bd944e2ca45e28bcb06a60ef227dc4fb1afa08346ba44fb9cb630ec75142b3949e0acc51c44df943653d450f412d817604b45358a6f0a562352262c047005d12f6525856514a11146332892a8723425c2ee8dcc86b312f4703432f8a961104413836108a211f2193ce071d2a12ec747431f9d96082c73e431b89ea142a18acba10aca2e7216fc8b50c2d0b5e248855a858709b44a542658c2a1d2413242678662055a111c6e105bd07fe33f944883e301bc8ab41c79d7a12fc76840bb817600920b3c54f064d02ee16180bb01fb13dc2e240bb817614ac14b803b02ce14d42aa88311e9a03f414483150e824a7436481070e3e0c7ca4e40fd817614ac0b385350aaa20c47a6882f1e8e099c14b803b01fa153c9838103008e004c0948c9722f24cb418f80b706621c8438f86190d92088c9888505096212d424783db0b16071a0b3cdaf0176099c14b803b070a0d6407e816705120c54699930702061d0405490a525921b2436a929d03e224e40ee852f100a18640ff416784ce0a5c01d838501fa059c6488a4e82cf03f439785a3008e28e205dc267270602ec27b831b0ad6004a05dc26705ae02ec18a829700760a246d78385260e1d040548963253a1b5437081071272059c00980b729d614247f940bb852e00ec07e854f065e1d544238a250a36004c09484f7021e38c428283cf0176040c94a432fa706144c2e2431b89f62f2a16bc267270603f452642c381fa421215acf4910c5099e1338024851b124416b42678a9e03f40bb82970076099c2a780fd052e00ec0bb838506b204ac1d6828d0ec24c1c0548daf0a921a34242849119a200a2146d307015236bc08192c30db64da44678a0d0c7e118c25a8ac7051a0cbc28281ab15e9071e8ad8263038e22d2120cf171c5a12ec77f41ff8a561dec80f4183898a09020b3c25506c6059c12f82650cea196c36e884081770ad42c085fb017503f607e802482cf0d0c9b688b481fb03f414b939d007503f614b803b019e009414b803b24c603f414b803b0ade12dc69284df0a9e059c0818daf052e060c28280591a721b7445d418388060f3c0c184851122197a0c1c9250306331a0d5c5f90bfe061207ec025052e00ec2a780fd1f5a1da207ec2970076498c0b180fc82571c4c388876081fb0a5c01d926306360a5c01d83590ade12dc1c8854f03fe06ac7d6936d07221d8438187110db60d2416187bd01fa497c45a812b0bc206ec59d934883ff0c6c1ac828925e606dc8a4826303fe403439445e1837617e40f441ab868606aa2e2c0470025099e1ac82668b6307fc7bd40e7997a347201dc56f00760aac01180e68ab71c4c2a4848487f3283c2b289d481cf0fe407345138a2630321fcc4f706fa47d494040e7804a4b4c2d880250ab612dc1fc831505120d6498381030e8202a4852803101ce423c85c82030af6438444f81d10d5916c62ad89790b45156e2d8855b0a9e06843b088ea8b63156c2d1ca1102a6293a2adc5a30ab614ac00b88311e9a291c2b289e08b4751a452645a18cf612022c8ce4704911616a8084228017) (ReplayFast.packedGroup 6 0x6401a85c5004e05bc01d81530a66009c00b80bb003200d40058b1f161e025453294f504862c8a04ac0b1004d00ee01380170176006428740278046006401a85c50176005c1dd8a008047005c05d8019169900762209108802f002c00c8035004e4e7400c8035008e005c18980130a6213dc00e8375114e00ec0118c068077006401a800b0486009e4d78016803b13dc29880170626006400e802318160254471821b1569008e27b8215002d007600b8313003a13dc01d8019004e292a00ec9b3002f002c00c8035015e04240118145002e00744aa816f1421008e00580af003200d40118172828b051400b852b001602bc00c803505e604220a2c00b015e006401a8023028a007405781f3002e004c4aa815d02e7007400580af003200d405d867f088205bc11c835d070a0c640db91e119a20984063834308b64a740ab873d0b2e46ec1009254828b00740578019006a005c15381f3001625548e68b868213004c011c67f004502be05784f70add02be00c80350b8a04240058019006a00740578355002e172430c82cd0a6614ac2aa88311e9a20bc7a38955077205bc1fc4109815e0d5400b800b003200d400e85c90c320b34299852b0aaa20bc1ae8019006a002c08482f3028a004a084c9f129ea05bc52340af803200d407e8017003200d4057817302122e0a0b9c00b003a05bc0578017239a291a0aec16f142502be0578019006a011c00e816f002e004c1dd8955142102be00c8035008e02ba0a2cf431e8e491496691bf253e02dc08386650dc23494445845b16f6099a057c01d02de005c00983bb149a002c00b801d0ab220bc7a18019006a05bc00980bb03b60eec4f0827b068e31940c3401d803a002c00c81450069007600e8719003200d405784f702e502be00c801d0e320d5400b852b0a6600d400585550b9220c430c8f4d02fa02bc023815c815f005c299801d0e32002c00c803506aa172430c852b0aaa05f4417881f12aa0bcc0e2844125b60164067854b24c634942428827020e122426183e3090e18541ed93a1015e25b45a88b59063629ca0e2c4df13ad05f61b381f925cd057618a8a84828b4e74842410982a6171200ecbaf003200d400582432109005e084801d046e005c3828019135600d200bc3550a56005c41788311e863d3438f87210c320574132801710661e8427b8019006a0514a2d808325b62d9a0aec017105e3d1c005801902de293c1229178828b13dc087814502f900760848019006a00740ae822d06aa14ac00c8531002e20c47a6871f0e4218640e294f509ea28520e2c00b003200d4166816f0389057600e8109003200d411683550a561c6400c8035001614c427b801703b620c44198f4d0f421c7c390861902de0714a7a84bd021e4b6c0ae8bc8838b005c41987a109ee006401a89e5021e4b6c54a815d810605740a2c2a1028900760848019006a2eb40e28b5f061e08b42958019006a14c427b80170222007441984c71519071600c8109006a0714116c0470e09071600c8bad0a56153c29884f7003a07145464109821208b400c81f318190a9e4d58012845b006408480351766153c35e4109846e042400c80350b8a13dc2ac822d09ee15644178f4304cb006425b816f056508b64178f47003236445c44109803230342b780191812006411684f70ab212dc05d800b003200d4458834704ca09ec08442658016006401a88b1157108de00c8bb084030c640db81e103c610bc67c41db87160d9c0fc882b236602cc1138a69006201343dd8264838b02c40bb41878a66002c1718319036e07840f184f700d23a542178088821320d43bf882f1e8e002c1c2853500320c640db81e30402179c7e089a2820b0c649e3409b86ce3144012c67f03f20e2c4158f7d038a2a8c2c682288047150c86980cd030d002e00580250a96006401a8361104e0a9a005c019006a11040058237004a152c08280230a9e05bc04d802f12aa13dc0848767058e0cfc64d8ea5126a127424d8e8d1bae3ab42cf82a105461ff47448e3f0ff207340ed81d91cc63a9c7298d36858f00940b7809b005e041401180b1158a02545684237804a041400c8b070046006401a816f15c20c4c01384f7008e2be2082c02502de006401a8105008e49fc0174105803200d4012854b020a0dfc2998023105e20ec7a187830e6e314c3328827046e0a9e7d2911d02ce16041f8805908ae02bc1ee8fb682cf41fc96d83dd02cd08de3a38baa830f44742208a3b20b20fec29383310926110a0b3c05908ad0416012816f004a008c0828719003200d4023839b0a6213dc28e8bb0820b00940b78187003200d4012802302ce2ecc08287f7103608dc5e783cf065e41fa0c3c019006a13140128023003213dc0848bb3042a302a0b3c019006a241c0124109804a00ee00c810900690096012816713e5009601285c5054e061c0b383bd0076132c29580250a6613dc4f08a010aaa09b41a988350b921e3c30c912b25b602749fb8a26854f061c0b38025210a4e0c526416782ce0a9c2b7832905e614ac58442a78ade0b1c0b38c6b08ce50d47a3882f190a1ea43be87ab0fa602fc1be853509ee0a9c08785090a56130c21b8ab688cf00642e382a6886f09b40f78590858f132c0c34167804a059c0c3c2c7030e291a163c56f030e0ef416389f2877b061c00c8a4e858f))))) (q (q (q (ReplayFast.packedGroup 6 0x37643f38bc51d562f2a155cb6504e2187a141c423055503d6085828301ea122c3b643df875a3a021dbc3ad1cf90a8629d8e32813f36940b18e04804f110c01381770472502c01d800309ea008c381831d1da10236052816f067d009e2958239076e0f2c22194ab011a009c9c1835f291e470430286190c8a027c1fc842f07f60a5c7bf81ef04da02941a98ca4813f0b1c29d90050f521f843d3810d07021cbc140830f275e027a046d4ab291e0d1c8d38639070a4e0c1af89050cf209540dd85f704c202340f2402792f20e74001802705410ede0ac817704721d6c22143b186f205343f281ed22810d5e1d6818a84a70d0c129433786324a72064c085010e116c21480c885f730248b38b8285ef15d44a942e598124a7c52342bd86aa1c84296843684df0914315823883e70d541ab8a6c832b065471c4095888202520d1c5d523b9060e3c68901009e3d520b6c1e503d60bb493640018b9a00020b2c5f705f50486188831307f5047e1b38ea882330264171403b807613441c38449023e048408c8101076e479438384808233046401d893302fe09a40b7854703e6068c2654119807624cc63384d1089224641b5871102fe000c0b6811902ca16d489d90f682db00ec4998121023e24641c3848d0a8e13c482d8480824305bc001803b12320c742688449070e05fc24684f50a8e032c0b1845b057a22742788c671266129486d82690ba61ffc100411f80761344224838712320dac388817f008e000c2a3818b23b631d448286d10dae19dc41b80cb019e05b40b4845b0692319c00f913a807712340b780030762154c224803b07fa11c4237845b2016047c4b2831d21221d940c183350b8100ee0b7848d01fa0ec42a9844902fe000c2a3811f09e200ec3b2812120161bd437e80cb08e6061422d932704de0f7c7c841218eca13d4457403b891a047c2a384f124c605bc07e83b10aa611240bf804709ea000c17982f70cf624847c98487063a032c22d803b0e12470c19b815712fe415201dd13f07be3654364892911e600ea08fc16f091a0ec42a9844902fe000c090811f063a116c2c38555072a15a449084d905ca321a2aac4f50eca3b4a2a9c5470f5d0ec62a383ef113a23841d842278e1a1c2c11343718ca231ba04cc37103de026432a454f862e306a2a5c37327aa4a0229ace1111b234f2229c45323f2105c2068ef4897312e476145338a060452298c5b309b914461ba8896846b08d418643d98a220f645d141278a02049a1bdc53b07024d2c0af430d821a34841bd830c8a5705bc194451d838a149a1dfc37d017e0efc74240e78a3a039c0a0813f1a0d147668b8e13027a3712287ca47149a18a4517450d821e044450742dd875a1aca15fc34500620afa013c02703c714ec10d4027861e043480289130f521b843d080272a2a008c246896f0401009e4898023050204341bc830f200a1ea43f082dd034e1e9c1ae81e30316009c7c586050c8a027e1bc814d0502086c12286d10e1a0d4c5058795021207b41c2809e83c713cc140810d06f20c3c80287a90fc20b740d3871107520eb43ad850f1b9e03cc286834703c60784533844a8a1f01f40f083470a1b086c11c94210a1350c4084425184ea09b412844f784ea320227ac2f30626137e00182c6899f16a42d786b286570e5473042d1866e5112000c2d10d6e30dc377800110f244cc81f400b80160caa265c00b18bd131e0059130898b002c3b7418b8016062a261c00b0e4512f60058aae8913002ca40448780164caa23fc00b1f1d11ee0058a5888d3002c4f744678016269a221c00b180110de0058bdc885f002c56543fb80162c4a1fcc00b16d50ef60058b568777002c5be43b580162dfa1cec00b17010cfe0058a2a865f002c4fe43298016290218dc00b17510c560058b9085e7002c5d342e380162cb2166c00b16390b1e0058b3e854f002c5a042a180162d0a14bc00b14f5099e00589dc84cb002c543425180162aaa122c00b1559090e0058ad88473002c5fd42378016290a116c00b17c1089e0058c048437002c601421580162c02100c00b178107f6188810d06e609c405f862e824f14ec3ab4025804a531404d8367040100964c4808f06ce0094a6e838b06ce07e43ce8989011e085410d876303fa10a40378127051e338c1a441fd836e0e2c0fe821b042a0e6ca628665044e05c41168237069a0c4c4c7844514662944a5f8a4a846f262405b823717662eb45108b9928f61e948bc4237a9922872116cb21169a0dd4a6489ff14063aac4fc4227801623fa10dc8d311d108564c480cd173508364698762840307e4a728f7483e71bdc9e441c58e2a1c5c0c2419b80da10020cacd69041608346b84187988604520bec471099d02be0578195175500ee0058a91164e2f0c01d8b6282e711fc14b940304a1057600591f082a748fc32a414586ce1b342df8226825b002c9b7410980162bf2013c00b004d03f6005856c817719fc668403b84ee00ea057c27d04ee2aca04ac53f0a4d00ee1aa839d18ba1434234403586ea0ed2013cc750315000e00580028047002c0cd40198a72328200bc6eb1421002e00c80350016009c9ce8019006a03f401d8023004e006401a800b012a090c1ba8533002e04b444282ce812b00ec0118027002e02ec00c80350016262c458815301622c5432b8b188077) (ReplayFast.packedGroup 6 0x45146944035861617fc1f184f301e6179c07380350f46052a072c1df0b5217fc74584171d2a34bc6498587107e381c0978dd308ea16a40ef85ff082e3a54745858703aa324c2b68463084e098c0848aeb000f17fc22685ab0b5216942d3802d0452001c3df87b324a60814285930b083d001e2ff81df03aa08a402c85ab005a14fc1e185a50b4e15c40738d2f1aaa10446ac8d2919f606343db879b0ad20a8c07b800701ca3fa468d8d5704963e8220fc901111d08a62d5802d0bfe0f0c0ea81df0b4a17f42c18587045206343d887f901ce3524694914502ea1c72114c5ff03be07542d5802d040a494c3d887f90b4a16a42d38367045205d420f85870b22200429f831d120202c41658013080a16046a48ef30afe11cca11849d1c3e04bc6f245918b22352469490df1aad164619d8565243e39a22c3cd2f06763a3a2c1cef7067635522c0c33b109e34a22bfcdb71d1e0174734456f8ee23c9a2b6c5a50b5241fa1f6c3ed0b9e34a419d8e6680e301c40f0456b9d6634f42048ec88acb0cec77c435392620c741a943e988460d441f445599f2a2b722aaca9d196e2ada1f4cf4707d1151e5d58a8b0c5a2e5229acefb1ab20cec7764515805a4afc01e8d4489f33c3c77b921b1c4d130e78b8ef10816357225dc4171d290d4e0948e16845b469c27c8177032b042425d91a7032a0ca43a88207a39a086a0cad1a70ea208e40018347075a0b1c194814d0986091413d8353005a115c6458e83032a18b4107820702a2374414c87e50f2a1e243d3928100261454023822c8a2b4b3409780e289f31d6c0bb44bb82ee042461e836b0d0a1c441c281870d7e339430a92a7030912e601d8328877b160c8a19394861f357419d8efe859b140c1e78515086205cc0368087066200a480480970b61048609083bd061e0b32077c0ef28a511ee0a8807888c705f4574443f88c61a9c0b944259dde3bf419d8d5a883b09ec13e826488372a2c8b78baa85a300fc02182d0848724ec56e8275175504b6096823904ea090a128c23904a209ec23d4419880a004a206d297081a438a20bcd2f08163a2a20ac5cf0aa9104ea3f8c48835b06b42098ebf097e3b52209c4bb097110462278d54881f2fa4606863515710fa63f794d6836308cc0d887c510160fa2206c5a91f99100e2ec842487d3100c1f44035883600d2205c4130069102620a8034880f104401a43c3878600d2202c4f900690f962078034877f103401a437b881600d219dc40900690b96203803485a7101401a42bf87ca00d2136c417006908d613683be845f0cec15f41fd8b5210fa089c02f045e0e6a041d27703c900265d58083180e044c1a8870b062231642fa8caf0fde1fc42838bf10fba3d349f086c900122d1411a878726e62c0a004c0090471044e5d58083180e0d44169408382b2020c0898c0927da1eb444a82e5119e459a089c083083208e2041cbab168a0d340fe808318123e54581893b0619020e5a2837917564fb47a387ef136a0c440898bf1047214f41a681fd015e0da4041856283fb08e43a782d281070c4411c810d09e61584280803501060dec604801b03fa2c0a169c2d3181101be03791d8830f07e41ad83850691039e041803480f3039c2a340518062061c20e81cd0b6e178c2f4807903a2159402885350ab206fa29ac0510062061c20e81cd0b6e178c2f4853480a315940188187083a16dc2f185e900a2067c09f81410ad30544686405180a215960188187083a07342db85e30bd221b489a84f088a7114c73e44f1939213c4229c4531a7913c627880d91ad913c6686813f15ed039e27880e680a301e4028808f005200c40c3841d039a16dc2f185e902a213c407380ef10bd15660b19057271e42fa2aac0652439138e2b091db234e30a42ae87110936140c25286d10c1a00d427185d50ba212040b2865d227e44944ac4553808a122a2a3c0e7138604cc09b8d0a8a6304dc57f8e188877388c21d8133027a346a21dcded1b8e04dc686417382e610ec01a452989223b6c6e643918722185484b44f1826204e409a8d0e89b32d141898baa89a3380c01a44cd9f9a3914301448b9c6e14c41f0445d808e0b8a22bc3bb061e0b1a229c0d91b0110e60118528886b10e4229803487f7117471b40398d6e00e21d5c43510fa00d208bc64b0e321a4401383ab023a045c198912a87571c643488027071a4244632871108ad0dde1b193e5028908d6140837306260d3411a434f88b61332155c3a907560d22100c4410a7e1a34264898d0906033494841f5891a515206ac62d119500d610081f501aa2f141a78bcd06ee2e341008035182e4b943f7872b15250356100853f069e2f341bb8b8d00b20aac5138035182e1fbc0bc80d515250dde0ba8200869f0aac1a78a27040205d401a8b8c869f08040ba8b8d0882080451385410e2605e4549872b0fde3d1c21185a2855705c410041f582e2289a01ac03505562eda01acbb704020dcc02c8377178a3aac5e5836b0fb62f34a188ae5006a532454940358a7609f41b9834f0c5a218c01a8f4b10c21fc405b86650f96344c0f681f486ef08041bb867d17990dde5db82010a760fec5e5916f15260d3c3958ca10fde0ddc57243fba662235c54994c915c90aae1008b6505562b941fd827d04ee2f145498dd922de2f3466f8bca87f708041b982a1179a)) (q (ReplayFast.packedGroup 6 0x11c0a941818eba1d6c0b78181032a08e40018751065202fc0b78275075a05546d241818eba14ac0af86530ea21d740c6816f00061d6c11c81550322060405f818883230eb46d241898ea21d74388818883031d743ad823902be194ca188180831b1d743ad823904ea06020c4c21518a241340c3859d02da0a4c30a41818eba0d74084838518a241342ce81f90c2a526c0b6c79d037200a20afc75d0eb608e40af816784f609120afc75d00061d6c11c875102de05761db815588ae086c19491cd0a11054e3ae852b0eba1d443ad814b8472004c10d943528620eec8e68108828f1d642b1412da046491208ec0e72509046678e8eed080e3c4a089c0011119036e1b982b502bd034e1e0807d0bce05ca067c37924e1032e005810f1a39032619f803307f1030e2348033085d02c676c8ebb05ca3b12003cc67186624c418e8e7b000e397a048c73b208e2192047c871186a125424980ef0e9229e44648c670ec500f629f8e95080a087400940358a02438a019c16f006a06dc46e803d006a06dc0a38091071a03f41a3808f0162033c7c9842903660dac9848f9305de00cc19681ea8163030c99e408f807a1a3401ac11309ea00d401e8f9306560bbc058867b023a02442a68713071a16845a38483292a023c2248ba5019205540694035807a044ca05810901b60c6c0658315238a00d2065c113007a0cac06582d7066211b206dc03d0226024408c86190296081406d812c8233044c27a8109016e04640a5c0b1048904661388691012200f44af81530cca02740528231261211b408c847e825b032c062845b02ae0ce401e832b0de619ec99781650d59036e27a815d07461fd43c780b7065619ec04e80db00fa039c30086ad200205b2089c2f3022602dc06580c508b604b427a80fd022f319c04e8790822700f42a680fd06d6044c30c8b2f05f9044e01e812d047202c417984f507461fd43bf809101fa0d1c7c9869b0b1219942f39071261100f60b7803c81ff35e40a88dd080ff09d4084403d84360bcc00182c7069a119c27a82cb02260424138803b016200bc1228537007a110c83e80992662199430c843702ce526201ec1ef06ea09c44da87f1005e03d429b87f50f1e1f2c3f787d1069a13d42658117086e02940a980ff0c66188c0c4907d0a2219b437189ad10521efc03f80b9007901fe12480db00fe4442089d3b7099502f686d819c811f080c9878e5680cb00047e640638a06129c24c84a522a101764bd8452807b02f43ba403581620992003c08f0b9e01940d880d0800300040038ed30b56001c00085a728ee16a477885a51e5217f483f8567005a00d410780632146363a01ac5fd0b4e16942d58007000200d42d4907f007a159c62d893109b209d4012827d157900f62b393d128da3ca4a3b8062806b3a84000c0010ac208a400085a70b4a001c2d585a90bfe00b401a8205007a3b1c7728f13053e12d40c881510da500f64808405022500d683f802d1202044c07384051e1e3b946a8820f0dca361a000c2290bfe016400385a90b4a169c2fe8239000200d401e8751299e119425e90f300163c3a01ec4f5083a39f201ac0010b52169c01e84b4800308a400385a50bfa000427a8ecb1cfa08e434a812d0d1a3b32000c5ab005a17f411c8229000e16a42d285a7000200d40eb805d1d9e3bb474e8e75031a1a543d88f2b0ff21cec797903f03020194714883f1df5017600082290ea216ac01685fd0472001c2d385ff00ba0b1443b82a70c521174282405d8b5216942fe907f097a00f60a883f4806b08a42d580070b5217fc01a814b03c20e242a4805918da1354378874a806b16a42ff85a7006a356429a883f026a38a201ac5ab005a0a7c00082290ea217f411c85490bfe016400385a90b4a110c314805d11da0b8c96a8484800316ac01684f3000e16a42d285a70bfe15c47658ee91e4a00f488d87b1203600046aa833b026a13e2000c1d71ce2442c01a80010ade3bda114c2290bfa0cb462742298b4a169c2fe87610ed20d7c26e420f889e083c54e420b861e3bc20c6c03d24a60c7c88d8e9d04163c920a5ceb31d7a0cec69e40e5866a457a02ec5fd04de110a02bc73d203100d6032923a800f03940ea81df0b5616a42d285a70bfe00b428a805d006a052c29a824b031a1ec43fc901b000e35147338edf1bbe015c42782cb07da12dc98d80390849052e02e803503be16a441f80071a8a377c0978e18800f001c2ff80e6800f017401a85ab03be00b407285a50b4e35546ac8d0d04160a8c0c8800709bd01762d581df0b52145401680e503aa16942fe85ff0aea163c0a5805d1aaa06343dc8fbf079a001c11c84c304fa0eb4179405d829603dc2058e6f1e1e06343d887f9243e3c4423c8dbb00ba1c3c16585cd1e2a4124261414b81ee3b947748d451cce063410587b10ff2487c77584791b6a1c3c2e68eef09a614c207bc0f71dca35141df8ede81ef03dc205833b1de503de6a482d31aa100d62d581df0b52145401680e503aa16942fe85ff006a092c0c687b10ff2052c11c80e704ea03da0a5c0350b5600b407281df0b5214542ff85a5049606343d887f900b207541148d451cce3b7c90f8843029636d429f8473093908a62d5802d01ca077c2d485150bfe1694125818d0f723efc2c782290799092e2c18ee88297159477540f79a92) (q (ReplayFast.packedGroup 6 0x1c64978939d0cc10176300854d27ce19ec23e852121da12cc21583c6809b054402e845a809311c4230401d8f4a0f12002c01d07960074179801d000a03f200ac0e701c5001600284df000600740468071047230543fa877f0f1e1fc43e580330006007418e804d06d608e413e80150092004c1dd8111189623dc9a186e1034e091498480dd05b210da038c01d02ed001600e81770066000c00e80150472023460a84df000a01c4045831d090e0d343f8827d23660d1c016804d02124f9c6e88c8b1912027c72f8299274d01c600284df000600740468239002a01240098111018601c403f8177014200cc8d9829680e301240098111020e000c00e808d02ee08e460a87ef1e8609f400a8049002601c47c980b7022d001611c8003003a023460a87f50f1e1fc47a687ef1e8600540248013000a041c08880c3019232dc03f8c6702ee027403885b9290d01fe03f8236800b10dc00e8005006605da002c003003a023426f8109003a03f411c8c150fde07dc3f88049002603d43fa877f0f1e09f400a8c67013a1e4407180b901020eec62588f70dce091c00286270d350236090831300660cba00ac01d02ee00540268f9301f6040438440718066056411c839d282a498c0614015809200cc60892ad002a041c001801d024203cc0a8831d011a01c40a1408d80060074019812104721e843f98c1505e5022e00e80fc80ff00cc1da401d803a14aa024c049097101360c5876900c21d82024c15902ee0076024818b075a08e4001803100c205bc095876100fe115c1dd810d01160234026824504f634b47d880ef28a6007400f404d809a0582046c07f0006115c1dd810d0116000c22b806103161d841d6868d1c220d740b781f11f4e055a045c18b075a08e40848275017e3ec44338da480ff0124030818b0ec20eb411c8031064a199403f810904ea02fc0458993034e09343ea878101c1022e1be80bf047209d4083928302b501fe030886b031501360bf803106ba05bc63e85e5019a146c05e8d16809308e4001806102de0e6c0878049025201340a584571f6209d41088108809b04a41cd810f0472000c22b81671f6101260c583ad00620184024804d00fe041419b91d304a60a4487d88e6809b01841cd8539047201d4084803109ed0126024816f0e7a01a4044852f051e062c1d683a90472000c018806106ba04ac3b082ab009a01fc0db8d331352527c0d583030d2d01fe1cd853904a23204084404d82de01248d48061073608e4018835d00ea042413a932901150126030839b0472000c018808d0092115c03a804d10b6042413a80bf19fd0136087823900fe3452024c08d00c2062c1d68003006201340248456809b0e6c08782511a2a216c67f80bf021101261ae81b7009a07a40f091cb0092055a046c0610736043c0c583ad000600c40b78d1702521cf404681b700ea4752046c23900fe34b2045c0bf20463a1203ac1db004900c60ba803100c20e6c0b78075021e0ca203ac16f0062028c063808d02ea01f418c8003011644bc83080750099022e063817500060c64046803100fa05bc0a880d7037e04ec04540d78e7a216c82a81b7088246ec0f040a3818e0c6405140c782ea05bc018808d018e04a426280d7133a059c11c40d78e06008c71540c782de05d401880030252131422b8fb0811b05d401880e702de023418c84c50252031c1ab807d0c02079470380d91ade089416e40c7806205bc18c812902ea13140ea80c71c0e035c6cc83ad04ba1ac2063c17506ad02360ba80030062039c03e806102de0234109860103d203fc085813b08ae009405180c710b6022a085c1eb037e114c57a8225100a415a07fc07d026a13140df8453004a06f482b408d80fa023408381351542114a046c03102de023409480a2811b0184018807d011a04ec05180c7011646cc012885a818f03ec0a8912910d9028e703807d01b22a846b7408d82ea018411c803100fa06fc22980b3004a042442d82751c0900c601884ff01cd00c60ba800301ce0234063807d02de0c6401880ff014601340db8ad6809b07840f4804d2395028e18c807d0146048c278905720aa06dca0940ff818e0234073817500060184139816f07060d740a8848d113a21c4a1182f50dfa29a40e28348806323a407f803124c103fe18c83a503c200042eb81c524c1031e046817501ce000c030816f018e028ca52849509ad031e073816f12d62272051c07d0875023603e886d033e054409e808b9b26035c6e9407180fa05ac06b82ac80c301840ba835d0e3251040c58691004d0186388816f0eba06040308233070a08b4392815f0ca6061c0fc80cd018e01c42df829310b218540dd826080e305bc1a740618eba1d6c11c816f0ea2000c0308725032a09d40ae406186ba1374046806102de1d743a880030eb608e40aa83ad03020d74045815720ae4004038408b82a2114a030c16f0eba1d44001875b047205540c0846b269e52dc388806701a2415c0a2808b012e319c0ee81cf21e6168c079912900fe0eb407f83df1cbe38140bd80610b86131c087810b22220cfc3df80a30ee502360b78181269e52dc3ae875b0472000c3a8871104a20eb40a9912500ce034482b8097205243cc2d1912902aa38146bc810f011a099a0a9c3ad02de0604a5b875d0eb608e4001875102a641540aa845282a7) (ReplayFast.packedGroup 6 0x1360018007007601340b881b7025206e401383670b7e0174037831d08f501be0db81290376073c958858d092e0a4c0a880f080bb01740dd858d25620744672858b0d59017624b82930d8e12a4078404d80063764337404987de10c201dc003000e06e40db879d004e0d9c0fc817112620c7401d804d00921484291834904b223e424a805c8093000c0b880270076001c0db81bb03721e74024870309fa000c003803b036e05c4013879d037206ec024948d0e0614f435d806f09d2411c092406f800600ec00381b70e0614f401384e50ac601bc3b1404980060c744988079025214f403884e700920144210909903d501261f7804880f3000c02e853d09d6140404480590046149c0f584410a6615aa026c0030076001c0db8027063a24c40dd81b906ce07e40b8833d068a0bc402687bb18a205b2026c00306ce05c40ab85bf05261c04010805c80930224011856a8077000c00381b706ce05c4389839305924eec17884c905721a3469d8f990ac2022a003c03b004e0c740408049000e07e40f480790c0201fc422804d041901fe001803b004e0c7402481e900f21804000808106ce05c40a88f7500fe023c2b1853d025101fe01380070102054401d83670ec63d6c16483bd01d619641e7828680f300ec013831d009207a4498800706ce07e403c8ed3167609847ad86a700fd01e60018171007602040248027063a01e40f091b3022a211459d8263047e5292047d42511a2050481c408d891a022e001885f1891020601d8027063a24c40308ed280ff05447ba40618ac2000a024c0030092140c3ce80490076009c0fc912501124064131825f00da018418e80030ac22392030c0070076009c2538931063a02ec3458f5b004602c2024c003000e00ec0b8879d00920184a29806901d209cc044406180921e742468518809307e43ce804900660d04030874304c50186001853f0f3a07e4019834118a211e423785290a4d012601d802703f2013418e8048809b0e4c9fa40498006009c01d817112620132003c003009205c401d836700c207e4388802700e201bca2980ed0692088404080e503ba30f407481b300d2022403a810722de081404783ef0dc2416c1318697000e01fc20d4081a8a603a403880750e4a24ca03fc27d170607ec5a24075a1c6000a038c4fd000501be0308003070e530a030c003004e0c744988367003645bc0b8805d805e1c0c094805d1c2a3a1c0e0827d0a19017609483d905f6497413e8e048093000c01d8027063a22c402484e303d1012600180490076009c18e893106ce006c0b8804d086a014c49f85d30e021aec82394a5037d014ea618002809b00bc094870303590126001803b004e0c748b78049213207a2024c03b004e0c7441c8003009200ec013831d06ce006c0b8804d0f3a314487183f304f200a4094870308f63dd40c78725259d013600185030093000c01d8027063a24c4458916f00920134029856a809b012418e89310baa15aa024c367227e122a01dc075042e053a019d25104c100c600185610869009e0ba800280470004301400b911e00347fc4005833605ca001c0270076008c18c803300620424221803b070600144bc800b000607cc12282c3043500c6013803b004600144bc8206804f0124194402380920ca41dd80050d22009c38c8049007625e4011839b0a86000c163835508ae00c41ae8281009a043403886e10f3e050c0a480f309e6123443884af09621ccc1758fda8067018401d400b800a00ec4bc805d00660ca402e80050076018404d810925ca02fc04084df0016180410d908d11f6199444086ad0c320af4221400b800a00ec02e8319006623a404d92e5001652dc8928e5907c2086c02e8033000a00ec04d934f296e4494045854300b2042405f803106b642348b686650dc201fc246817d00de41ea03fd34f00fe05cc27886a7133625ca045c03b0062004c89485050195002e040800500ba026c08480bf04364234332823d0902022c636850500163682045c05d00664ad4240844907fa2e6c1a7408180060b1c02e8033000a00ec030809b0212122418c808125ca089c10d8355017e053401d805d00620e0c1ad8f7f025a45b43d3809d0dc23d345ed94830579020601d8061088501fe0a88a79033e343409f81be80bb00ec002897900060124163805d065200ec0028691004e000c02482c725ca0eec14086e10046004c1aa803108ae0434038879f0286052407984f3227e123425884af10e2460a038c10d0e1600ec9b28109070a0ec202ec3bb009b0ca40f189128047000c22b803b096e131409480230e061512024c16f007705dc27a80050d2200cc013871900060c7401d84390092002c28280e71a7e36c44bd9117008a12d42ab8fbb0655012600284f50d2200cc013871900060c7401d843900920cac3488033004e1c644a2931b20da01340b08070809b25140b18c110c020e542a693e7009a06940f3867b0b42120c92f877121d901363008975043e4592024c00509ea1a4401980270e32000c18e803b08723e4c0628005000600cc18e84f50d22009c38c803b08720cac002860109ea1a4401980270e32000c18e803b08720134024836712ea055c312900122c9012600180050d2200cc013871900764c6c83688db063a13d421c854d00e2012402e407180664c6c46d8691004e)))) (q (q (ReplayFast.packedGroup 6 0x11dc1a9404180760f8c05c865f00ce4494022815280770f8c0ac803b07c6053c07b403b808200ec2d4908b0026017e1f1840500ea001409d4041807616a48458061296900ee1f184350756129c06b84990076354c66c8095022a04bc0f581e500c2053402f804080770f8c21a83ab09320f9460c803b012a045201dc435075612940ae84a701ae1a4401681eb03ca485c3d9884b0b2600ec6ae82ed01461c0a0c0c415109d05ee74a83591d3d02ae0518be902f6028c04780ab11821fbc517817d9e8e0ee43f4801282f702045ca40f7886603da0bbc1ff10cd05d62ea8022818f01c40634109821235820b8c0b90a4d05be042843482db49744a0409f8146027c075416b943a08d456e416986262e520b3c3731575005e29b80170a21057e22c8a3080cb019415b415d9e3a3bec1f28d58828309540a04159817213020a6c14d1a35055622080b9057603ba026c06d1c9a01340654153a1b63eda079c06101e505360a68e1e827f34f428f8d5081af37bc06b8de481e703cc09f8f20829f0184105414d87ca38920a5cf211dfe0f946ae413f85ca3bfa09ec06d0de23932005cd5500163bdc1df8f0e824304846aa83bf027a3c3a090cef70017002c090813d80c23ca2090cf0f08163552005c13d027e002c220907f02963c648798ae90241052e09c907e801704f4005813f99d232ec2d4891680173ba409e813f21e6002c78c4149907a485a09fc471027a3c647fc804b10d904f66aa8ee9027e01c4636813d022a129c25284991be204bc13683e319b639c40168f2509f2217c90b85db1b7a1ec479187f921b104fe1368f0e827b336c09cc4990129046608481191e09047e08f81091e29047e0308f3282330184785403b80763bf2084c109083213cc063410982123c7c1368d5a821304642798109023e436c04480451f6d047e279840500d201b427680128213042408c81df00da445c768813f1be504660738d5a82133c540848119077e356a08ccd4d027a102c6f481fd1dc5042621681df02120b4c7618139027e38846fb8de882133ae409c813f1c3637dc6f140d787ca343205ecbb10772287203cc49121e9019600286b080b717440114041899e0f82006c07d074d0016002807902920194030800d01ee453c353802315ce1c940cc400d800a05242d286a700f2448c32e865906d2133403380bc800b0034002807900c20872006c00d0296018402c817300b6127c015c85f10d9001620c800d0e4a052c03c806100b200143518041005601b420081a301ae155a015c173093e00aa06bc88901ae128c84b811f2249035e2938855095e11240d44041891a0874015ce9502e6016c42f83d11b0d0016030800d0e4a16b40a5807900b2196430685270b5a19643068ae71fb61234002400d8296018400685710b5e05cc03680d70801004691186610c1a3ada006c14b00c200ac036801121ba0032008c10918d90036030814b001a1a8c01588890212018403680b10102100418381a30022425c25640118082436c00840418b364c0c04490db05a205a488b84e10612307418e402b82e604540848c6d03c9004619983351ef900360a5807900c200ac0b9914f1c6e04248768011001a39342419129087500ae02c802b060e0b8426d86590b962aa2015c14b00c201b40a786590cba0da42a98089023200ac02180410299053e036857b0c1a182c20092b5224a445c210802b008604640a6c02d029a3c5401c8dec829b259c2038eef0072377a0a5c5d50d4e008a0a4c06102562224018413b80c204ec369814b00620534369413b8292053c03081dd0275053e0a480610256053602291250b7504ee27d813a8293018407b81150291052e216806101ce35420a4c50b027708ac54e40c7818e0872095c13b025503b689280ec828f01d403c80652239050e7488e6b1d7e39246f38f011e0a0a7441e81ae828306142c582de827704ec77382d31de904ee095837b080e3b7a096c0c703e9044e063802302260ac2028c1e900a207aa095cee51de60b947864003828e000a01ec03d000500d601a800280c7018c00141278826000a092c2cd000504862068002822f0804001411185f2000a085c4e3000504260c18002820b40c40014095812a000a080c127000503fe3f1800281fb09e400140f58fce000a079c927000503c63ed80028037006c00140218042000a077c98d000503b66ce800281d7363400140e992d2000a06ecd830005036612b800281af240400140cd9eaa000a065d297000503268b78002818f14f400140c38a06000a05dc501000502e629f800281631d6400140a38ea6000a04fc5410005026e3a78002811f05c400140818ebe000a03fc563000501e62af800280df000c14a860b050901762ae8002809b449401f84211f6d00ee1f28d5a800f000c003836703f206dc01d8dd900ba523438a86c30692096c12c804d24b61202026c003000e06e40db81710076013402e8dd9291a01bc7d3849303761aec3ce8c4900f20514028890080f3000c00381b7007601746ec948d03761aec823406f86ce07e40ab85bf2176526c272825b04b2120202ec003009a00ec00381b9036e05c4040805d00de06ec1b382e680df0d9c0ab85bf092a1c5487988710e650176001853d1f4e4282026c0030076001c0db802706ce05c4026833303a207340e789310215) (q (ReplayFast.packedGroup 6 0x4484485e510ce05dc4b588050052149413980cd0c3201940c983770d923d8c185836d00aa01ec1a88f71204101ee02a800f000201b400881770a4a012c058808f12d609cc2f288670c02201401480651ec60db4844807303260ddc1858d85013a154437083c10c3210f4083804700f2019c509807b0a0e057c40a8577103901ee05c808f009602c4007806d00220004300805500f2019c509908910ce2014014806500e625ac139819306ee0c2c2a886e107de123403085110642224a03cc04b0162000404f8c0c80ab003c000806d002205dc292804b010202c4047896b04e617944338601100a00a40328f6306da03343648d85013a0f0430c843d020e011c05b809f00f2015450f806717650156296805480f300040258081011e011c04f8a1700ce2e6202ac04b01021c6c44088871e8e20640ad8459142d004605c848d001e01b40258061000200441d780550115003e036800f00f6012c03080010c0201fc01480e90cee01e203fc06d001e0314039804b00c200040688163018101ee03980010a42025c06881630fad003e000800f092a046c3eb400f836e01b40398749009601840008601001e021c7e4817280f302e400083d5091a1472039c04b00c2000430083f702dd01b6039806c80ef333c003407387920002036c08f00960184000860107de4e3c06b802901d230d4339810512ee100c22480c912720242032c0b90b5e012c0588001079e12341cc405780021804932944303260512025c0b901d60002024c06109a100fe03887e8807b01c4096403981360bfa018c071060100b630090c6805710c4095402981760122011c0c3051900460388052801709ac04c4003807a12ea000c00b00060184000807b007e042c16084d08003000c038800100c2039c04780110046015c6a740118016000c03880610022486c0114011805215f42b885f70bb60ffc03280110d5100a657484790d61002e05c800300e201841b081550d61000e00581590172002c073807f0006004c202802b07ba31b4210812700524c1c895864f010500a605c80e70006004c202807f001600ac21083dd07b60164013808f21ea117c05980a9087e01e4247802900ee01cc68e8141021e27a4698402b805611047db8971005900ae0a3812a801702e40018013080a000403f80a301ce00140058521005600b4018812b02761a940ee81d703be054477084b51f82050a018c0b900fe0014047819b1f5e01b440285db01ca0222016c0b90002352c0b986a5057500ae05c800b000601fc0028013080a028c07384a1093e00c408a8001211615c417b802b033600b46f3811900723c0a015cd231a1e357c01c8108801702e4001807f000a004c20280e70056002c05c807f000a004c2028031827610846a8402b817201fc257810302a21b4c0558b3080070164063848d0006112c07b81510055000e676848d0006002e0a8804b07d5000e05c8ced018e01fc24687af0006039c983812f00620ff4224845b14fe2cd41a5836709d602e403f8005100a04fc05c810700fe001400580a30006009c047830b0172103c08f80ed0a764aac4ae87c9175e2b743c58b9481db03b450e411f823e2782097c0b9260e031c676848d00b2000c0fe8b350056433a093c6a502a9048e1898b4a823f2a2c55b88d714b9040608380bb001903ce0b48b3081df32bc4f080ed949a4cc451740c187de030409340e981720fbc4e093a920f6048c43340e5a96e120a06bc0bb043103260438085005101ae061844b07aa01a62a8817f1241019e1c0810080bf1c5424b80948087043c06d403b80c23a82011c0dd001b008c006803b03ba075c021911700ce01b477f8ef1005a3a8473b8dc12a3208240a88d8e8087003401d81df11c900ee006802300b238b401d806d0112445c86d804300be3c5c472813d03a61a3a02fc1331be9008e011800d008a1084044912500d603240ef805f00d2035a02fc00d008a10842d9805f07c1035e06b8e4b1bd639b46dc8f091e0e039474940d781ae37046fa8e771e6200b475080e58292395206bcf351b8639e472e8df91d4e485c2e7910c81932394034c00d0842031c25382410025017e076800c8047003408a8045084203b2006c02300ea3574204800d1de1008e71680e71aca008c2eb85d50ba634ac6a78f33097e0b6c0c0402381ce3594011805f1a9e03a457494c080bf03a4000400d894e003202ec0bf0ab101460b980510869016e02d80ee808300bc02c803b094e126402e80610296015c02283fb1dfe052c044806b224a0afc7168df51b8239dc79481311da63a840ec870f117a00b201fc8b318cd00ee079812a8003004c1f1805f0172010401d803f224601a400085f70d420594240848f00ce449488b84b304d244fc330407b8192476c1b586e518c501a6020803f000a017c03a83e301e500fe020808f007e01a401d86af0cfe28f2034c3e3080a04ea01fc03b07c6017c02090db00ce373424085a10cee00fc8708151096500fe0a883e321b6019c6e6806900d61b9401f802707d6018435981df139a0c1449881c71c21017e020803b07c6011408a8889224a02241f085a100d601a42d982f7004e017c37289fb06ce01ec072834306120c74081949080bf00ec020804507c2009c047808900d20f8c89285a105ee047c25f806b260e017c253815700c2) (ReplayFast.packedGroup 6 0x25bc22389cb030a1bd40054005802a0e5c03a8045001a00242468171004a009c21083ef08de00144b04025872e01d402281710892433c00582ef007e24e2005c449088e422400583d500d2007401a88cf000e009405a83b2808b1c4c388801c801b011400680e700fa0054004827d072e04d409b83a30fde1fc47a18f4d009a00bc0b6810f145e32dc526836b01e2030c1eb8a4f087650540a880fb13e61d24991404d801a04dc073807d017610ec66a8151011a4c8a025c01506e6002413e8be706a22f7c1d08a9d0fde00a47a38aeb017e056a022c015001209f4703400d801a018400a800904fa0e5c022842100a60c9c0174049945e0054004827d072e007452680ed0e2626544f08029126d01160068061002a002413e82ae801b01d4006842b1ab901061b580f0807f013c022813e806b13bc01a403d817201ba000c001072100de000850e806b000401b40338172327a018c0b9104d00b605c849a804f000484c40258002197200ec0010ec500260008015148e0e5c0048b83003a3024389838f01fe301c1a8802500522c0c00c802d005d0096000801d18120e5c0048b83071e03fc60383510e260dcc0578ab307424cc43f78be31e8e0a0a00ec00106e6005c3f7801d059e2aca00ec01d002f0e5c7a3801708464b340308101005d0076000839700122e0c1b987ef11824ff45a24015800200540138baa802b009c00a8a1c802f3d1c3f483b9005d005600080b9004e00fc5ca8015002e02bc5458547014a007407a8f950d1a2ebc2b9806105aa1fb46c58f0f0bce0ba4203401d95ba00c405f837d0385005e0008027002a005c0e4809b01ea2d6c02e8243021a033c71687ab02521e3c01a8032802f0004013803f172a00545d7852d0c5200740738017004a090c56e80bf09ee0c8c07085390cca1e2401783251e8e033c5ad402586ce055c7ca82c9000e001447e4017804e2e54389809d015a029c01883930d1a001c0fc801713cd0076013803f172a2ebc314852d06ce0054389801d013a0544056802500620e4c164800726e21d2415240318002090c14d8adc804b01ac00a401d804e00fc5ca8baf0c520d9c00a801d000202ec25b8025006201a401e831d12620f549cc8d8a803b009c5ca802f0a724c1c590800728f6007456e403f8172005438981790002009c05780150ab600fc08b80e715ba02fc69793031b4d00fe00a80c305ae40a41e78331010a4c6200ac001004e2ec41c0853b28622b7400a8b95007e02bc023802f021e4e8c33280cb016e110406f92eb023900fe0598076802b00040138bb128622b7422680150a8e18a40208bae802b00042268027176250c456e80150ec600fc06e8059001a00a48449019025200f4090403f8002009c00a8763089a15cc7944015817200042268027176250c456e836b008202bc54580a50dda02dc00a806704fe00bc03083b90f4e1eac40b878f0efe115407180d30d3d00560008027151602940578bb1002a1e247a380bd007e00ba020c711004e001c0148b5b286a233c017403997d250c4575403381ce0382018c7130b4601c4081806b0e6500b61f38061036900a64048006804b000406e81b50ec5008e04d83e6803f02e41b4848d00e2026c01c80310afa144c670401783f206e41304013888241fc05c8fdb18790046000817500e20134024400f8002016c020400b800212340389019022610d2000c011001e004c000809f0016005c04780230052007c13b81670b0a293a011c08f002e00440128351001e004c000809f061632bc527401f802e000404f8ab8802f005c011801f0206002a011c04b00c200043008050803f002c00b801f045e0d8c0ab8029011e004401283510096003c00980b1000202140648331012603bc1888023232229f49988b6e804702e40258527091e018400086010dba208c174401f86c6055c01480010046007a014c0010c02064c9328087010a08ec0a24017811e002c008802506a2003c009830b062e32bc00b400b802200941a8804b001e004c0148081011e002c18989311402235c0878ac308a24e8a005c08f002200941a8800f002600a41ba80010c0232bc222839f140219943f88f4d005a28bc9728125079e27844f9800b0c3241fa016c0250022000430094f1130500a6008802506a2003c0098001013e00a4657808f149d00a60088001013e15e2012c0250022012c007801301622d2c4c7808f1499009603c80110096003c009806101620004300808f149a05f4a1a87ef170e1cac18b8ab724ca153c04280f900ad004601280110096003c00980b101020004300809f17622ebc0148b950a5a023c05e8a1d0f4e02fca1a8f4d211a2d6c33286ad0c321c8438d83550d922c8418b81968053004402580810002027c5d8837f001e004c29b8025005a199439b88950f5a0152012c0b9002208cc025800f002602c4040800115162ebc8e28b950882023c35c816a8023012c0408add0022012c03080b1010200043008a8b03f200a45ad838b036e009401983cf086100a602580810002027c5d8800f002650d44aa8a1d05162c82008c04b001e004c05880810002027c0088029172a2ebc8d288811e8e015604780bc805302e40008601100a19fc8d08441223a191c31d83f1030a017c1e987488023012c0408adc801f01cc02580b100021804036800f011e))) (q (ReplayFast.packedGroup 5 0x24755800b04fa001c5c3891b156e181c1508f39016e02fc60687ef1612132434687dd04460582003c015002e0dcc006800b001209f41b5800714fa181c15080bf1572006c52e4007800e233c00b8015001209f41cb802f0552152a003c015002e0024005827d072e24c4003854b004e00bc00f8b0b17120c345a6401780160054004827d072e2b2400b831d1cf9005e00a800904fa002c5088a2f1e721fd43bf87ef1e860dbc7558a4d001a278400b88cf0565005e00a800904fa036404d86d91f1a1864320869b0cca26e40b681291c59002e00a800904fa0e5c0058289002e28bc00c8a4d01da26544f0893702c2059a00cc1a10015005e00a8373002e00340048eab001606849fe8ab6802f00541b9800b001209f41cb801917ce0d44a6b87ef1e8e1f44211802f06c6005c5f48ceb064a41cc575866503da02fc1274019801600241b280f117d222fc01c400b8046001c0128015001209f40058b31069a535c3f78f4706e60e5c01c8aeb017e00640ad802f020e1bec010400b802a00941b98023001209f41cb8eab00162d2c00280071612263c18980bf005200ba005c02303920024012801504fa0e5c0028007001600bc0138b4d16160c4c05f8029a66e01f407e80e6804f00541b9800928622b0c46080170fdd00960118015001209f41cb8a2f14020d340128a4d0392059c52783a1000a001c3f787f513e63d0c3bf94150cd200bc34e869b0bce18648d38061070e00aa012c015001209f44ca8007126d008e00a8023145e2784998800d149a0db407f81668047009454e8b31002a0dcc004941b0fde3d1c1cb84230626005c0178be9004633ac5f380a115d5009600a8373001209f4755800d14da2adc1a683a10fde00940208ab8804b005c00a400d8012005413e941b0c5a02943f887f5102e1e3c3bf845501c603542c48595081216f40e5918880170dac0788711021e06840124005800a1c440134005802a0e5c002802f001209f40058a2f07d22f9a005c015072e002c03a800d000a04a4017800904fa00a45268037132a3ca40b385af007900a613e83730a963aac18580630245002e0068005025200541cb802f020e002413e80450016009c02483730a96108c29c8eab0616048c3d380db05123d342aa91370956153a013c009001600340028129002a0e5c017810707820dac07881a102ce00945008a4f069a230429b890d0fe227cc40b800713c218b40528454804b002400a898f0a722d3406d943114da00a4561400b801a00140948015072e00bc083800904fa28bc025854b034203ca002c071001a00541cb800500fa039c246938f0b520fbc03a804502e2) (q (ReplayFast.packedGroup 3 0x1c0308047006200cc00985a326d2000442d837102f6177c19340078e2211048ed802d00e9001600a8397000a0074001807500e2037402c800f02720042002c003002a002413e8397008e00bc0038a4d001600ec002400b80061c4c04a844107a6002c4f08631001218ac001801513e6145c481400b98ee000a003c015072e000c023802f0e260254004827d0a72001c7198043131e152c5c38ab716960c2c6bb854f0326128c9ae4007802a002413e83e8800b09f42028e9480070054004827d072e002c00b800716de00143038e33054202dc05f853917d22bac0178f950d1a01849d48002800f005400b8373001a) (ReplayFast.packedGroup 0 0x47800506d61c440018015001209f422080950222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38110 : (runProg 6 (evenMask 217) (s38110,get4 s38110 0) p38110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h64 h72 h76 h78 h80 h84 h88 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,(R (R Z5866 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u84 Z2673 84),Z7323,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z3873,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u29 Z1255 29),Z5453,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6436,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2827 103),(R Z7637 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R (R Z4412 u60 60) u124 124),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1408,Z5580,Z1408,Z1408⟩,⟨Z2273,Z6737,Z2273,Z2273⟩,⟨(R Z3047 u124 124),Z7778,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4608,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5701,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R (R Z6984 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1131,Z5267,Z1131,Z1131⟩,⟨Z1848,Z6059,Z1848,Z1848⟩,⟨Z2743,Z7368,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z259 8),Z4206,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1323,Z5494,Z1323,Z1323⟩,⟨(R u106 Z2171 106),(R (R Z6504 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2867,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z557,Z4476,Z557,Z557⟩,⟨(R u29 Z1469 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R (R Z6798 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7807 u40 40) u64 64) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z927,Z4691,Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),Z5741,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z7100,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R (R Z5304 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6184,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,(R (R Z7514 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4244 u60 60) u124 124),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨Z2210,Z6564,Z2210,Z2210⟩,⟨(R u113 Z2933 113),Z7699,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z585 12),Z4531,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1492 93),Z5645,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6833,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3254⟩,⟨⟨(R u84 Z972 84),Z4719,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1712,(R (R Z5780 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1196 u88 88),Z5430,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1960,Z6268,Z1960,Z1960⟩,⟨Z2785,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4356,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1383,Z5541,Z1383,Z1383⟩,⟨Z2233,(R (R Z6624 u40 40) u104 104),Z2233,Z2233⟩,⟨Z2999,Z7734,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4568,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z5663,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),Z6867,(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5219 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1761,Z5810,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z7250,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,Z5249,Z1107,Z1107⟩,⟨Z1822,(R (R Z5870 u60 60) u124 124),Z1822,Z1822⟩,⟨Z2705,(R Z7337 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3878,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5460,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R Z6449 u88 88),Z2083,Z2083⟩,⟨Z2831,(R (R Z7642 u64 64) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z513 12),Z4431,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1412,(R (R Z5584 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6752 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,(R Z7795 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z900,Z4614,Z900,Z900⟩,⟨(R u93 Z1583 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),Z5279,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1858,Z6120,Z1858,Z1858⟩,⟨Z2748,(R (R Z7374 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z282 78),Z4215,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1330,Z5498,Z1330,Z1330⟩,⟨(R u106 Z2178 106),Z6524,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2887 u104 104),(R (R Z7681 u64 64) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z561 u76 76),Z4494,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R (R Z6810 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u110 110),(R (R (R Z7811 u40 40) u64 64) u104 104),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z953,(R (R Z4698 u60 60) u124 124),Z953,Z953⟩,⟨(R u80 Z1642 80),Z5745,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2551 113),(R Z7112 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1169,Z5308,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6196,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,Z7532,Z2773,Z2773⟩⟩,⟨⟨Z343,Z4250,Z343,Z343⟩,⟨Z1359,Z5526,Z1359,Z1359⟩,⟨Z2217,(R (R Z6572 u40 40) u104 104),Z2217,Z2217⟩,⟨Z2946,(R (R Z7706 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4538,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5649,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6848 u40 40) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3261⟩,⟨⟨Z982,(R (R Z4724 u60 60) u124 124),Z982,Z982⟩,⟨Z1735,Z5785,Z1735,Z1735⟩,⟨(R u49 Z2588 49),Z7181,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,Z5437,Z1200,Z1200⟩,⟨(R (R Z1974 u104 104) u110 110),Z6360,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2796,(R (R Z7597 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z4364,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5554,Z1391,Z1391⟩,⟨Z2237,Z6656,Z2237,Z2237⟩,⟨Z3016,(R (R Z7743 u40 40) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4578 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1535 93),Z5674,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),(R (R Z6893 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5224,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1788 u39 39),(R (R Z5815 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2649 u60 60),Z7263,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,(R (R Z5255 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1832,(R Z5981 u88 88),Z1832,Z1832⟩,⟨(R u113 Z2719 113),(R (R Z7345 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5468,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6460 u88 88),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2840,(R Z7653 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4458 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1419 12),Z5589,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2303 45),(R Z6763 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7799 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,Z4619,Z908,Z908⟩,⟨(R u93 Z1593 93),Z5720,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z7017,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1147 u88 88),Z5283,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1865 u104 104),Z6136,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2752,(R Z7382 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z292,Z4231,Z292,Z292⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,⟨(R (R u106 Z2185 106) u110 110),Z6536,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7688,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z568 12),Z4506,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z6822 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3232 u64 64),(R (R (R Z7816 u40 40) u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4704,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5751 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z7126,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1173,Z5312,Z1173,Z1173⟩,⟨(R Z1945 u40 40),Z6224,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2777,(R (R Z7541 u40 40) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z347 u72 72),Z4326,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1369,Z5530,Z1369,Z1369⟩,⟨Z2221,Z6596,Z2221,Z2221⟩,⟨(R u106 Z2978 106),(R (R Z7710 u40 40) u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4543 u60 60) u124 124),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1504 29),Z5653,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6856 u40 40) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3294⟩,⟨⟨(R u84 Z1019 84),Z4730,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1750,Z5802,Z1750,Z1750⟩,⟨(R u113 Z2602 113),(R Z7227 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),Z5442,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2016 103),(R Z6400 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2810 u39 39),(R (R Z7607 u40 40) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z455 u77 77),Z4378,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1400,Z5572,Z1400,Z1400⟩,⟨Z2241,(R Z6672 u64 64),Z2241,Z2241⟩,⟨Z3037,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4584,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1555 29),Z5678,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6948,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3319⟩,⟨⟨(R u29 Z1050 29),Z5231,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1797 103),(R (R Z5857 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7267 u40 40) u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1120,Z5262,Z1120,Z1120⟩,⟨(R Z1840 u40 40),(R (R Z6000 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2734,(R (R Z7354 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z4195,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,Z5476,Z1315,Z1315⟩,⟨(R u106 Z2164 106),(R (R Z6489 u64 64) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2853,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z551,Z4463,Z551,Z551⟩,⟨(R u84 Z1444 84),Z5596,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2312 45),Z6770,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,(R (R Z7803 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4682 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1617,Z5724,Z1617,Z1617⟩,⟨(R u49 Z2527 49),(R (R Z7060 u40 40) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1153,(R (R Z5300 u60 60) u124 124),Z1153,Z1153⟩,⟨(R Z1869 u104 104),Z6160,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2762,(R Z7501 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z303 8),Z4238,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1348,(R (R Z5507 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2197,Z6548,Z2197,Z2197⟩,⟨(R u49 Z2902 49),Z7695,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z575 12),Z4515,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1486 93),Z5641,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6829,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3237⟩,⟨⟨(R u84 Z968 84),(R (R Z4711 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R Z7144 u64 64),Z2574,Z2574⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1191,Z5426,Z1191,Z1191⟩,⟨Z1949,Z6252,Z1949,Z1949⟩,⟨Z2781,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z365 8),Z4345,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1376,Z5537,Z1376,Z1376⟩,⟨Z2225,(R (R Z6608 u40 40) u104 104),Z2225,Z2225⟩,⟨Z2990,(R Z7722 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5659,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6860 u40 40) u104 104),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3304⟩,⟨⟨(R u84 Z1029 84),Z5213,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1754,Z5806,Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R (R Z7240 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3857,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,Z5448,Z1216,Z1216⟩,⟨(R u103 Z2022 103),(R (R Z6420 u40 40) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2820,(R Z7622 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u78 Z491 78),Z4404,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1404,Z5576,Z1404,Z1404⟩,⟨(R u12 Z2251 12),(R Z6712 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,(R (R Z7772 u40 40) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4602,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5697,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6971 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3328⟩,⟨⟨(R u93 Z1070 93),Z5238,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1801,(R (R Z5861 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u84 Z2664 84),(R Z7282 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1091,Z5245,Z1091,Z1091⟩,⟨Z1818,(R (R Z5867 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2675 u124 124),Z7325,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3874,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u29 Z1260 29),Z5455,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6440,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2828,(R Z7638 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4414,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1409,(R (R Z5581 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u106 Z2279 106),(R (R Z6740 u40 40) u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3048 u124 124),Z7779,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4610 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z6987,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z5271,Z1139,Z1139⟩,⟨Z1852,(R (R Z6072 u40 40) u104 104),Z1852,Z1852⟩,⟨Z2744,(R (R Z7370 u40 40) u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u8 Z260 8),Z4207,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1327,Z5495,Z1327,Z1327⟩,⟨(R u106 Z2172 106),Z6508,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2868,(R Z7668 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z558,Z4477,Z558,Z558⟩,⟨(R u29 Z1470 29),Z5606,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6799,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,(R (R Z7808 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z929,Z4692,Z929,Z929⟩,⟨(R (R Z1631 u16 16) u64 64),Z5742,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7106 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z5305,Z1160,Z1160⟩,⟨(R u109 Z1905 109),(R Z6185 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z7517,Z2770,Z2770⟩⟩,⟨⟨Z340,Z4246,Z340,Z340⟩,⟨Z1356,(R (R Z5518 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2211,(R Z6565 u64 64),Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z7703,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4534,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5646,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6838 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3255⟩,⟨⟨Z979,Z4720,Z979,Z979⟩,⟨Z1725,Z5781,Z1725,Z1725⟩,⟨(R u49 Z2579 49),(R Z7162 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),Z5431,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z6272,Z1969,Z1969⟩,⟨Z2786,(R (R Z7577 u64 64) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z4358 u60 60) u124 124),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1384,Z5545,Z1384,Z1384⟩,⟨Z2234,(R (R (R Z6628 u40 40) u64 64) u104 104),Z2234,Z2234⟩,⟨Z3011,Z7739,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z755 80),Z4569,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5667,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z6868 u64 64),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,(R Z3312 u124 124)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5220,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1765,(R (R Z5811 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z7255,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5252,Z1108,Z1108⟩,⟨Z1826,Z5871,Z1826,Z1826⟩,⟨(R u113 Z2708 113),(R Z7341 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨(R u93 Z1286 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2096 45),(R Z6451 u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2832 103),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z516 12),Z4434,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1413,(R (R Z5585 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6753,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7796 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z905 u20 20),Z4615,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),Z5707,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3393⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨(R Z1144 u88 88),Z5280,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,(R Z6124 u88 88),Z1859,Z1859⟩,⟨Z2749,(R (R Z7375 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨Z283,Z4216,Z283,Z283⟩,⟨Z1335,Z5499,Z1335,Z1335⟩,⟨(R u106 Z2182 106),Z6528,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2888 u88 88),(R (R Z7684 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4502 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5619,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R Z6817 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u110 110),(R (R Z7812 u40 40) u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z954,(R (R Z4699 u60 60) u124 124),Z954,Z954⟩,⟨(R u80 Z1648 80),(R (R Z5747 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2552 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1170,Z5309,Z1170,Z1170⟩,⟨(R u109 Z1917 109),Z6200,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2774,(R Z7538 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u103 Z344 103),Z4252,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,Z5527,Z1360,Z1360⟩,⟨Z2218,Z6576,Z2218,Z2218⟩,⟨Z2953,(R (R Z7707 u40 40) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4539,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1500,(R (R Z5650 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6849,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3263⟩,⟨⟨Z988,(R (R Z4726 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1736 u42 42),(R (R Z5786 u60 60) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2589 49),(R Z7187 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z5439,Z1203,Z1203⟩,⟨(R Z1975 u110 110),Z6364,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2802,Z7598,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z440 65),Z4368,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5556 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2238,Z6660,Z2238,Z2238⟩,⟨Z3018,(R (R Z7744 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4579 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5675,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2497 49),(R Z6900 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3316 u124 124)⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5226,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1789,Z5853,Z1789,Z1789⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7264 u64 64),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,Z5256,Z1117,Z1117⟩,⟨Z1833,Z5988,Z1833,Z1833⟩,⟨(R u113 Z2720 113),Z7346,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R (R Z7659 u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z531,(R (R Z4459 u60 60) u124 124),Z531,Z531⟩,⟨(R u12 Z1425 12),Z5593,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2304 45),Z6766,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7800 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z920 84),Z4677,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1594 93),Z5721,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R (R Z7045 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z5284,Z1148,Z1148⟩,⟨(R Z1866 u104 104),(R (R Z6140 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2753,(R Z7394 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z293 78),Z4232,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1342,(R (R Z5503 u60 60) u124 124),Z1342,Z1342⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6540 u40 40) u104 104),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7689 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z569 12),Z4507,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1483 29),Z5623,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),(R Z6825 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3233 u64 64),(R (R (R Z7817 u40 40) u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4706,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5752,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7127 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z1186,Z5418,Z1186,Z1186⟩,⟨(R Z1946 u40 40),Z6244,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2778,(R (R Z7542 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z354 8),Z4327,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1370,Z5531,Z1370,Z1370⟩,⟨Z2222,(R Z6600 u64 64),Z2222,Z2222⟩,⟨Z2979,(R (R (R Z7711 u40 40) u64 64) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4544 u60 60) u124 124),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1505 29),Z5654,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6857 u40 40) u104 104),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3298⟩,⟨⟨(R u84 Z1023 84),Z5208,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1751,Z5803,Z1751,Z1751⟩,⟨(R u113 Z2603 113),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3853,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1210,Z5443,Z1210,Z1210⟩,⟨(R u103 Z2019 103),Z6408,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2816 103),(R (R Z7608 u40 40) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨Z1401,Z5573,Z1401,Z1401⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,⟨Z3038,(R (R Z7769 u40 40) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z813 80),Z4588,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),Z5693,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3320⟩,⟨⟨(R u29 Z1051 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1798 103),Z5858,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7270 u40 40) u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,Z5264,Z1121,Z1121⟩,⟨(R Z1843 u40 40),Z6004,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2736,Z7360,Z2736,Z2736⟩⟩,⟨⟨(R Z244 u77 77),Z4196,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1316,Z5477,Z1316,Z1316⟩,⟨(R u106 Z2165 106),(R (R Z6492 u64 64) u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z7663 u40 40) u88 88) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z554,Z4466,Z554,Z554⟩,⟨(R u84 Z1450 84),Z5597,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),(R (R Z6771 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),(R (R Z7804 u40 40) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4683 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1627 u16 16),Z5738,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),(R Z7067 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,Z5301,Z1154,Z1154⟩,⟨(R Z1870 u104 104),Z6164,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2763,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z305 8),Z4240,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1349,Z5508,Z1349,Z1349⟩,⟨Z2198,Z6552,Z2198,Z2198⟩,⟨(R u113 Z2921 113),(R Z7696 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4516,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1488 93),Z5642,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z6830,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3242⟩,⟨⟨(R u84 Z969 84),(R (R Z4712 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5776 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R (R Z7145 u40 40) u104 104),Z2575,Z2575⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1192,Z5427,Z1192,Z1192⟩,⟨(R Z1950 u40 40),Z6256,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2782,Z7547,Z2782,Z2782⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4350,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1380,Z5538,Z1380,Z1380⟩,⟨Z2229,(R (R Z6612 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u106 Z2991 106),(R Z7729 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z745 u16 16),Z4555,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6861 u40 40) u104 104),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3305⟩,⟨⟨(R u84 Z1030 84),Z5216,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u106 Z1755 106),Z5807,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2613 113),Z7241,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3566⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨(R u8 Z1217 8),Z5449,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2023 103),Z6424,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2821 103),(R Z7634 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4406,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1405,Z5577,Z1405,Z1405⟩,⟨(R u12 Z2260 12),(R (R Z6723 u40 40) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3044,(R (R Z7773 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5698,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3331⟩,⟨⟨(R u93 Z1076 93),Z5241,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),(R (R Z5863 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,(R Z7289 u64 64),Z2666,Z2666⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,Z5246,Z1095,Z1095⟩,⟨Z1820,Z5868,Z1820,Z1820⟩,⟨Z2681,(R Z7332 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z177 84),Z3875,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1266 29),Z5458,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6444,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2829 103),(R Z7639 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u106 Z505 106),Z4418,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1410,Z5582,Z1410,Z1410⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6747 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),Z7780,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4611 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5704,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z5273,Z1140,Z1140⟩,⟨Z1853,Z6092,Z1853,Z1853⟩,⟨Z2745,(R (R Z7371 u40 40) u104 104),Z2745,Z2745⟩⟩,⟨⟨(R u8 Z263 8),Z4210,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1328,(R (R Z5496 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u106 Z2176 106),Z6512,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2871,(R (R Z7672 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z559 u76 76),Z4478,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),Z5607,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R Z6806 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R (R Z7809 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z934,Z4696,Z934,Z934⟩,⟨(R (R Z1632 u16 16) u64 64),Z5743,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7107 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,Z5306,Z1161,Z1161⟩,⟨(R u109 Z1906 109),(R Z6188 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,(R (R Z7523 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z341 103),Z4247,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1357,Z5521,Z1357,Z1357⟩,⟨Z2212,(R Z6567 u64 64),Z2212,Z2212⟩,⟨(R u113 Z2939 113),(R Z7704 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4536,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R (R Z6840 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3258⟩,⟨⟨Z980,(R (R Z4722 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1733 u42 42),(R (R Z5783 u60 60) u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2586 49),Z7177,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z5432,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6280,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2787,(R Z7587 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4359 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R (R Z5548 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2235,Z6632,Z2235,Z2235⟩,⟨Z3012,(R (R Z7741 u40 40) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z756 80),Z4571,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),(R Z6873 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5221,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1773,Z5812,Z1773,Z1773⟩,⟨Z2626,(R (R Z7257 u40 40) u104 104),Z2626,Z2626⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,Z5253,Z1111,Z1111⟩,⟨Z1827,(R (R Z5872 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2713 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z5463,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6452 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2833 103),(R (R Z7651 u64 64) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4435,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1414,Z5586,Z1414,Z1414⟩,⟨(R u45 Z2301 45),(R (R Z6756 u40 40) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7797 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z906 u20 20),Z4616,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R (R Z7012 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1145 u88 88),Z5281,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,Z6128,Z1860,Z1860⟩,⟨Z2750,(R (R (R Z7376 u40 40) u64 64) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z290 78),Z4218,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1336,(R (R Z5500 u60 60) u124 124),Z1336,Z1336⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6529 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7686 u64 64) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4503 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),Z5620,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),(R Z6818 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3209 u110 110),(R (R (R Z7814 u40 40) u64 64) u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4700 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1651 80),Z5749,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2553 113),(R (R Z7120 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1171,(R (R Z5310 u60 60) u124 124),Z1171,Z1171⟩,⟨Z1924,(R (R Z6204 u40 40) u104 104),Z1924,Z1924⟩,⟨Z2775,(R (R Z7539 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z345 103),Z4314,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1362,Z5528,Z1362,Z1362⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,⟨Z2964,(R (R Z7708 u40 40) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4541 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z6854,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3292⟩,⟨⟨(R u84 Z1017 84),(R (R Z4727 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1737 u42 42),(R (R Z5787 u60 60) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2590 49),(R (R Z7207 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1204 8),(R (R Z5440 u60 60) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6372 u40 40) u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2805,(R Z7604 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z5557,Z1395,Z1395⟩,⟨Z2239,Z6664,Z2239,Z2239⟩,⟨(R Z3020 u60 60),(R (R Z7745 u40 40) u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4580 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1553,Z5676,Z1553,Z1553⟩,⟨(R u49 Z2502 49),(R (R Z6909 u40 40) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3317⟩,⟨⟨Z1042,Z5229,Z1042,Z1042⟩,⟨(R Z1791 u39 39),(R (R Z5854 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2651 u20 20),(R (R Z7265 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,Z5257,Z1118,Z1118⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨(R u113 Z2726 113),Z7351,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5472,Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R Z6472 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2844,Z2844⟩⟩,⟨⟨Z538,(R (R Z4460 u60 60) u124 124),Z538,Z538⟩,⟨Z1440,Z5594,Z1440,Z1440⟩,⟨(R u45 Z2305 45),(R Z6767 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7801 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z921 84),Z4680,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1595 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z7055,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1149,Z5298,Z1149,Z1149⟩,⟨(R Z1867 u104 104),Z6148,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2754,(R Z7397 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),Z4234,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1343,Z5505,Z1343,Z1343⟩,⟨(R (R u106 Z2188 106) u110 110),Z6541,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z2893,Z7690,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z573 12),Z4510,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1484 93),Z5638,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),(R Z6827 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),(R Z7841 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z962,Z4708,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5756,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7129 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨(R Z1947 u40 40),(R Z6247 u88 88),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2779,(R (R Z7543 u40 40) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z356 8),Z4332,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1374,Z5533,Z1374,Z1374⟩,⟨Z2223,(R (R Z6604 u40 40) u104 104),Z2223,Z2223⟩,⟨(R u106 Z2982 106),Z7716,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4550,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1507 29),Z5657,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6858 u40 40) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3299⟩,⟨⟨(R u84 Z1024 84),Z5210,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u106 Z1752 106),(R (R Z5804 u60 60) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2604 113),(R Z7231 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1211 8),Z5444,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u103 Z2020 103),Z6412,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2817,(R (R Z7609 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z462 12),Z4386,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1402,(R (R Z5574 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2247,Z6696,Z2247,Z2247⟩,⟨Z3041,(R (R Z7770 u40 40) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4597,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1557 29),Z5694,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6952,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨(R u29 Z1056 29),Z5233,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1799,Z5859,Z1799,Z1799⟩,⟨Z2660,(R (R (R Z7271 u40 40) u64 64) u104 104),Z2660,Z2660⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,(R (R Z5265 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1846,Z6024,Z1846,Z1846⟩,⟨Z2737,(R Z7361 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z247,Z4198,Z247,Z247⟩,⟨Z1321,(R (R Z5478 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u106 Z2166 106),Z6496,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R (R Z7664 u40 40) u88 88) u104 104),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z555,Z4470,Z555,Z555⟩,⟨(R (R Z1462 u76 76) u124 124),Z5603,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z6772,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),(R (R Z7805 u40 40) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4684 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1628 u64 64),Z5739,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,Z5302,Z1155,Z1155⟩,⟨Z1871,(R Z6168 u64 64),Z1871,Z1871⟩,⟨Z2764,(R Z7505 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z4242 u60 60) u124 124),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1353,Z5510,Z1353,Z1353⟩,⟨Z2199,Z6556,Z2199,Z2199⟩,⟨(R u113 Z2927 113),(R (R Z7697 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4519,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),Z5643,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R (R Z6831 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3243⟩,⟨⟨(R u84 Z970 84),Z4715,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5777,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7147 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,(R (R Z5428 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1956,Z6260,Z1956,Z1956⟩,⟨Z2783,(R Z7556 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4352,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1381,(R (R Z5539 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2230,(R (R Z6616 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u106 Z2992 106),(R Z7732 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z746 u16 16),Z4556,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5661,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u80 Z2468 80),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3306⟩,⟨⟨(R u84 Z1031 84),Z5217,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u106 Z1756 106),(R (R Z5808 u60 60) u124 124),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2614 113),(R Z7247 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u8 Z1221 8),(R (R Z5451 u60 60) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6428,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2822,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4410 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1406,(R (R Z5578 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u106 Z2269 106),(R Z6730 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3045,(R (R Z7774 u40 40) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4605,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z6975 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3333⟩,⟨⟨(R u93 Z1077 93),Z5242,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),Z5864,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u84 Z2667 84),(R (R Z7312 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,Z5247,Z1102,Z1102⟩,⟨Z1821,(R (R Z5869 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3877,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1267 29),Z5459,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2029 103),(R Z6448 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),(R Z7641 u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z512,Z4423,Z512,Z512⟩,⟨Z1411,Z5583,Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z6748,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u124 124),(R Z7786 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z883,(R (R Z4612 u60 60) u124 124),Z883,Z883⟩,⟨(R u93 Z1582 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨Z2746,(R (R Z7372 u40 40) u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u78 Z281 78),Z4212,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1329,Z5497,Z1329,Z1329⟩,⟨(R u106 Z2177 106),Z6520,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2877,(R (R Z7677 u64 64) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z560 u76 76),Z4492,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),Z5612,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6809,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R Z3205 u110 110),(R (R Z7810 u40 40) u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z936,(R (R Z4697 u60 60) u124 124),Z936,Z936⟩,⟨(R u80 Z1638 80),(R (R Z5744 u60 60) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2550 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z5307 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6192,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,(R (R Z7531 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u103 Z342 103),Z4248,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,Z5522,Z1358,Z1358⟩,⟨Z2214,(R Z6568 u64 64),Z2214,Z2214⟩,⟨Z2942,(R (R Z7705 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4537,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1497 93),Z5648,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6841,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3260⟩,⟨⟨Z981,(R (R Z4723 u60 60) u124 124),Z981,Z981⟩,⟨(R Z1734 u42 42),Z5784,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2587 49),(R (R Z7180 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z5434,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6288,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2791,(R (R Z7589 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z429,(R (R Z4360 u60 60) u124 124),Z429,Z429⟩,⟨Z1388,Z5553,Z1388,Z1388⟩,⟨Z2236,Z6648,Z2236,Z2236⟩,⟨Z3015,(R (R Z7742 u40 40) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z757 80),Z4576,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5671,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2491 49),Z6890,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3314⟩,⟨⟨(R u84 Z1039 84),Z5223,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1786 u39 39),(R (R Z5814 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2628,Z7258,Z2628,Z2628⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5254,Z1114,Z1114⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z7344,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5467,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6456 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2835,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z519 12),Z4447,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1416 12),Z5587,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2302 45),Z6757,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7798 u40 40) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z907 u20 20),Z4618,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1592 93),Z5719,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R (R (R Z7015 u40 40) u64 64) u104 104),Z2522,Z2522⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,(R (R Z5282 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1864,Z6132,Z1864,Z1864⟩,⟨Z2751,Z7381,Z2751,Z2751⟩⟩,⟨⟨(R u78 Z291 78),Z4219,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1337,Z5501,Z1337,Z1337⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6532 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7687 u64 64) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4504 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1476 29),Z5621,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2382,Z2382⟩,⟨Z3211,(R (R Z7815 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z958 u20 20),Z4702,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1654 u88 88),(R (R Z5750 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),Z7123,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1172,(R (R Z5311 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1943,Z6212,Z1943,Z1943⟩,⟨Z2776,(R (R Z7540 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z346 103),Z4319,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,(R (R Z5529 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2220,Z6588,Z2220,Z2220⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7709 u40 40) u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4542 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),Z5652,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z6855 u64 64),Z2435,Z2435⟩,Z3293⟩,⟨⟨(R u84 Z1018 84),(R (R Z4728 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u106 Z1749 106),Z5788,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2591 49),(R Z7215 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3850,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1205,Z5441,Z1205,Z1205⟩,⟨(R u103 Z2015 103),Z6392,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2809,(R (R Z7605 u40 40) u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5558,Z1396,Z1396⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨(R Z3023 u60 60),(R (R Z7746 u40 40) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4583,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R (R Z6924 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3318⟩,⟨⟨(R u29 Z1044 29),Z5230,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z5856,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7266 u40 40) u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,Z5259,Z1119,Z1119⟩,⟨Z1838,Z5996,Z1838,Z1838⟩,⟨Z2731,(R Z7352 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5475,Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R Z6488 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z550,Z4462,Z550,Z550⟩,⟨(R u84 Z1441 84),(R (R Z5595 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2306 45),Z6768,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4681 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,Z5723,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z7057,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1151,Z5299,Z1151,Z1151⟩,⟨Z1868,Z6156,Z1868,Z1868⟩,⟨Z2757,(R (R Z7493 u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨Z1347,(R (R Z5506 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2189,Z6544,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z7691,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z574 12),Z4514,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1485 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z967 84),(R (R Z4710 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5758 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7137 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,Z5425,Z1190,Z1190⟩,⟨(R Z1948 u40 40),(R Z6248 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2780,(R (R Z7544 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z359 8),Z4336,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1375,Z5536,Z1375,Z1375⟩,⟨Z2224,(R (R Z6605 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u106 Z2989 106),(R Z7717 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4551,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1509 29),Z5658,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6859 u40 40) u104 104),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3300⟩,⟨⟨(R u84 Z1025 84),Z5211,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u106 Z1753 106),Z5805,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2605 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1215 8),Z5445,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2021 103),Z6416,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2819 103),(R (R (R Z7611 u40 40) u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4402,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1403,Z5575,Z1403,Z1403⟩,⟨(R u12 Z2249 12),(R Z6700 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,(R (R Z7771 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4599,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R Z6963 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3327⟩,⟨⟨(R u29 Z1057 29),Z5234,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1800,(R (R Z5860 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u84 Z2661 84),(R Z7277 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨Z1847,Z6057,Z1847,Z1847⟩,⟨Z2742,(R (R Z7362 u40 40) u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z250 8),Z4200,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1322,Z5479,Z1322,Z1322⟩,⟨(R u106 Z2170 106),Z6500,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R (R Z7665 u40 40) u88 88) u104 104),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z556,Z4471,Z556,Z556⟩,⟨(R u29 Z1468 29),Z5604,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z6778 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),(R (R Z7806 u40 40) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z926,Z4688,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5740 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1156,Z5303,Z1156,Z1156⟩,⟨(R u45 Z1879 45),Z6180,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2768,(R (R Z7511 u64 64) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4243 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1354,Z5515,Z1354,Z1354⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z7698,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4530,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6832,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3245⟩,⟨⟨(R u84 Z971 84),Z4716,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5778,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7148 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u88 88),Z5429,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1957,(R (R Z6264 u40 40) u104 104),Z1957,Z1957⟩,⟨Z2784,(R Z7567 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4354,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1382,Z5540,Z1382,Z1382⟩,⟨Z2231,(R (R Z6620 u40 40) u104 104),Z2231,Z2231⟩,⟨(R Z2994 u124 124),(R (R Z7733 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4567,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1530 93),Z5662,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2471 80),Z6866,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3310⟩,⟨⟨(R u84 Z1035 84),Z5218,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u106 Z1758 106),Z5809,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2615 113),(R (R Z7249 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3868,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1254,Z5452,Z1254,Z1254⟩,⟨(R (R u103 Z2025 103) u104 104),Z6432,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z7636 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4411 u60 60) u124 124),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1407,Z5579,Z1407,Z1407⟩,⟨(R u106 Z2270 106),(R Z6736 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3046 u124 124),(R (R (R Z7775 u40 40) u64 64) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4607,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5700,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3335⟩,⟨⟨(R u93 Z1082 93),Z5243,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1810 103),Z5865,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u84 Z2670 84),(R Z7319 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38110 ok38110)
