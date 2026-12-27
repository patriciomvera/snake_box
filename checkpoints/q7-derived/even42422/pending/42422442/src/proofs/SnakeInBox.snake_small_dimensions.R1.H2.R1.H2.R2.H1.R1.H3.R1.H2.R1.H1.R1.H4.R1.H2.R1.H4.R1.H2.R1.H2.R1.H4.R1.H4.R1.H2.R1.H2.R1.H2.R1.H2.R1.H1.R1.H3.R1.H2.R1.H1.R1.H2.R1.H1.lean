import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s34610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 6510092313) (lf 109961363914776) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 123152819290196) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9076861015148939018260) (lf 1925315) (lf 1925315))) (node (node (lf 1140924421) (lf 10469531676) (lf 1140924421) (lf 1140924421)) (node (lf 8707709974640019669132) (lf 8264952078723155656732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 972868789379727398) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 1153051257985663012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956875) (lf 864790095440904244) (lf 9731956875) (lf 9731956875)) (node (lf 9002839869819446395028) (lf 109964048269376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 8707493781512778776584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040507) (lf 1044953873959813188) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145159) (lf 95667175669776) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 1008901982364893230) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 738667310071709708) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457321))) (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 810742502000967812) (lf 783709903683698712) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026932878448541828) (lf 137997836746760) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 1153030366324899862) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803497552822404) (lf 13087637548) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040583343) (lf 85770229153820) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 138001863278660) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662171728) (lf 1098969576328790054) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5435957261) (lf 112155823800355) (lf 5435957261) (lf 5435957261)) (node (lf 135802505339063) (lf 117661435084876) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 1044917586049024008) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358953183) (lf 140750776565830) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 48929945346057) (lf 774698309066784784) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056347) (lf 1008905279020630068) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 140746884251660) (lf 1810525) (lf 1810525)) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 3825524745) (lf 918817895189413912) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964805) (lf 1130533258238197772) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 7969741127546529169444) (lf 15638257831) (lf 15638257831))) (node (node (lf 80999653353768227677749252) (lf 13690830915) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886311056) (lf 11543740460) (lf 12886311056) (lf 12886311056)) (node (lf 16040845455) (lf 138003205521488) (lf 16040845455) (lf 16040845455)) (node (lf 16443654372) (lf 891813886658396216) (lf 16443654372) (lf 16443654372))) (node (node (lf 1220629) (lf 139648916504660) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 139653010145376) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 8707691939896383438856) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 130857453862992) (lf 3195139) (lf 3195139))) (node (node (lf 101715094446217) (lf 819734305340571664) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 9371954895824997842998) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 1044936278149627918) (lf 8523620447) (lf 8523620447)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 1008913528579162128) (lf 4764852231) (lf 4764852231)) (node (lf 11068316684945203691532) (lf 105563585773596) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125705) (lf 1130538756467507222) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 8707755005684329529380) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 1015875) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 112162266251316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192721) (lf 138005219967094) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144050111280365782) (lf 140753059119160) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 810733705035423890) (lf 7526956208386795044880) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 466969) (lf 864785693971841068) (lf 466969) (lf 466969)) (node (lf 123709622509769) (lf 1062977064535949320) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244303) (lf 1153056759033544792) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 1008885488885170192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 918844280784126024) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942040) (lf 7305793440084505690132) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207180632080) (lf 123155503644696) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 97926681115943860034904130) (lf 1144031961552912470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 8707601875600417259542) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 4899151881) (lf 900805692213452828) (lf 4899151881) (lf 4899151881)) (node (lf 11142112669538808283150) (lf 864776895999770652) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551710789) (lf 1130533259983028262) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 7969822193439333613606) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 98966986260532) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 123158187999296) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 6789068426640514777096) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 1062977068562481220) (lf 2056427) (lf 2056427))) (node (node (lf 7896026202252887867526) (lf 109960827043856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 7527136372163099492404) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 7231952416195958210572) (lf 2056413) (lf 2056413)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8264952076524132401176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1062934733338279944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 140747555340310) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 12080144436) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 85770229383196) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 1062957274601717828) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 1071984265803972646) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956873) (lf 112161125695564) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 139651667968076) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1153003977105915912) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099734106302) (lf 1062977068696698950) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31337759285257) (lf 783705508321542160) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 98964368916532) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1071984264059142156) (lf 6510321693) (lf 6510321693)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 83570400591896) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 127553751859214) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 828752496758816804) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 1597524) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 105564793733166) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528078) (lf 127557845606488) (lf 130856783528078) (lf 130856783528078)) (node (lf 16443539636) (lf 972878680488017976) (lf 16443539636) (lf 16443539636))) (node (node (lf 46732801187861) (lf 10939760752) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 7527055302971760164908) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 7969876220142187741192) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 1099008059235991632) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 864770301614358544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 900825486912454720) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 127552878936078) (lf 17114603743) (lf 17114603743)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 1143993478645571600) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856010252) (lf 117658213859356) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 90170356006948) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 1071946878650286116) (lf 15772246187) (lf 15772246187))) (node (node (lf 6346382602072256233604) (lf 17047249022) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 12080513076) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1099008059235991579) (lf 1728595) (lf 1728595)) (node (lf 1144050110474928310) (lf 9003083065844430651448) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1237015) (lf 684626316519211024) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 1008900882047959084) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866687688) (lf 140753058725896) (lf 123159866687688) (lf 123159866687688)) (node (lf 3277079) (lf 140753327947884) (lf 3277079) (lf 3277079))) (node (node (lf 990878240020267148) (lf 85772107743256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575609) (lf 963880279742267464) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 1153029266679037972) (lf 843877) (lf 843877)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 6641602569237720039448) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 698139315229851656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 8707691947592964833302) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 963856087936163868) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567594819598) (lf 900805694897848348) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 127555698122808) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 9076626837863919976486) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 105564055928896) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 112163608428616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 7969660047360073564168) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050138345532) (lf 140753059217476) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677910037) (lf 123154966773776) (lf 1677910037) (lf 1677910037)) (node (lf 1564843) (lf 864790092018352180) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 8781478918390379118604) (lf 2056415) (lf 2056415)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 7527136356769936703512) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 828747552983023628) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 1099005862494502934) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (node (lf 11745468561) (lf 100067101294636) (lf 11745468561) (lf 11745468561)) (node (lf 1062970472097464460) (lf 1130522267014070342) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 1153051258119880742) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 112158508154947) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 1015892) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 8707601867903835865096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358772929) (lf 9076861042636729712710) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 5973155865) (lf 7527082309176361648144) (lf 5973155865) (lf 5973155865)) (node (lf 4094074909) (lf 7896125297933001785398) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 9076861010750892507148) (lf 8389369933) (lf 8389369933)) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 1008889886931681304) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 972862741596012564) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638249700) (lf 9002839860469435924516) (lf 15638249700) (lf 15638249700))) (node (node (lf 112710479093899) (lf 14362894422) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 117659421818926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 1071975468972752984) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 1044953873154506808) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 139648916504700) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543157) (lf 7084360466799689891884) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 1044943974328483848) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 1062977069904658520) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850651272) (lf 7896125277042280857616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309039) (lf 918839885421969472) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 7969669061156398088212) (lf 1843297) (lf 1843297)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 139648446742556) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 138004279885860) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 1044953871812329508) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980775231620) (lf 1008900880973979692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 109963377180726) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 140753326931995) (lf 14430134419) (lf 14430134419)) (node (lf 7852466233) (lf 8707755023276515573828) (lf 7852466233) (lf 7852466233))) (node (node (lf 84023517546404981246148614) (lf 6715317483540607893520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532881048) (lf 8264952088618760306734) (lf 105565532881048) (lf 105565532881048)) (node (lf 778333) (lf 1153052355618258952) (lf 778333) (lf 778333)) (node (lf 3244321) (lf 140753864818804) (lf 3244321) (lf 3244321))) (node (node (lf 1946361873) (lf 702645110390882328) (lf 1946361873) (lf 1946361873)) (node (lf 17248559289) (lf 1144026463994544204) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 972858889278717972) (lf 1990885) (lf 1990885)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 3557138469) (lf 774702706307989528) (lf 3557138469) (lf 3557138469)) (node (lf 1026932878649893058) (lf 828747552714588168) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 9076680872263355498518) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187435657) (lf 107212853706780) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226791) (lf 918820094212669468) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947084) (lf 1071957876786708536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 8707745999584586399782) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898505) (lf 963880277192015939) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 13422690376) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 1153002877594271752) (lf 135804250415315) (lf 135804250415315)) (node (lf 14093884496544902529086) (lf 127556637032518) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910025) (lf 6641602564839673528336) (lf 1677910025) (lf 1677910025)) (node (lf 1466523) (lf 8265060178308352278580) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1044943974596919308) (lf 1728667) (lf 1728667)) (lf 3522869))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 900803493995544600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430036103) (lf 85221547048972) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 1153051257046138902) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 13422362691) (lf 24740957921293) (lf 24740957921293)) (node (lf 12886327468) (lf 11543412780) (lf 12886327468) (lf 12886327468)) (node (lf 13624729743) (lf 1130533262130511942) (lf 13624729743) (lf 13624729743)) (node (lf 8389566549) (lf 882806687403638840) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 7516880963) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 14362312790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8707610875103090622472) (lf 1777753) (lf 1777753)) (node (lf 141304291655872) (lf 1098997064119550032) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 119307280507029) (lf 810727106085814288) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107741) (lf 8265105215404137693238) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 1153003977508569102) (lf 15101304989) (lf 15101304989)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 94568469331996) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125765) (lf 127553751924758) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638233288) (lf 1044942876695887908) (lf 15638233288) (lf 15638233288))) (node (node (lf 112709673787525) (lf 1335408) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 139649654702126) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 138004683096174) (lf 62127843418129) (lf 62127843418129)) (node (lf 140204310421687) (lf 1062977067757174840) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99516339658901) (lf 6346364587667236257808) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 810742499248603180) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 1062924286098538504) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 9003074076237361938520) (lf 3244301) (lf 3244301))) (node (node (lf 1269899) (lf 9371864802941729341456) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 8265105220901695832128) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 828743700665794580) (lf 141302345490649) (lf 141302345490649)) (lf 3490125))) (node (node (node (lf 13356032135) (lf 83568521404440) (lf 13356032135) (lf 13356032135)) (node (lf 12684992653) (lf 9371720694350722990108) (lf 12684992653) (lf 12684992653)) (node (lf 1679563) (lf 1130534359360454692) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 1099005863434027044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1215980696489771014) (lf 94568939749420) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 134702322458773) (lf 123157516910646) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 140753863868443) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862694456) (lf 127556502814788) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 100615582834823) (lf 8264843985735028801552) (lf 100615582834823) (lf 100615582834823)) (node (lf 499739) (lf 8265060175009817395246) (lf 499739) (lf 499739)) (node (lf 778323) (lf 8707502790911056789516) (lf 778323) (lf 778323)) (node (lf 3211559) (lf 1153055660864077932) (lf 3211559) (lf 3211559))) (node (node (lf 6509797393) (lf 95667712540696) (lf 6509797393) (lf 6509797393)) (node (lf 614467) (lf 1144026463994773580) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1062977065341255700) (lf 1990887) (lf 1990887)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 6510092305) (lf 112160387203096) (lf 6510092305) (lf 6510092305)) (node (lf 1728707) (lf 123153624596564) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1153051256911921172) (lf 1925283) (lf 1925283))) (node (node (lf 1677860873) (lf 13087506460) (lf 1677860873) (lf 1677860873)) (node (lf 1433647) (lf 810733703155580956) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 127554490163238) (lf 15772246155) (lf 15772246155)) (node (lf 130307833036972) (lf 1153055656032239652) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 96216999387271) (lf 98966985932852) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 112163071557696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 1044913188002447368) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007723) (lf 8707836088069808390212) (lf 1007723) (lf 1007723))) (node (node (lf 819738705199775878) (lf 98965710602256) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124558540946620442) (lf 9371954891426951331886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1044925282898968588) (lf 1827037) (lf 1827037)) (lf 3375405))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 7084360455804573614104) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 972862740790706184) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 972859988790345750) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803498022609030) (lf 11678277678) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452239) (lf 963856089681149980) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629957) (lf 1130522266879852612) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317723713616) (lf 1044953871946547238) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5435957257) (lf 112155823800387) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 8707538817509052563464) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358887647) (lf 1044953874094030918) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1677893641) (lf 9371720687753653223440) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150015983770) (lf 1008905280094470196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 8707836057283482812428) (lf 6510321749) (lf 6510321749)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 3825508361) (lf 9371864807339775852568) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 738675560569667598) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1044926384021225508) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000833945388945089052676) (lf 13691805772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 130856783528134) (lf 15570526288) (lf 130856783528134) (lf 130856783528134)) (node (lf 134706416615604) (lf 7969885253729721565240) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004497941) (lf 1144031964036055126) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 1015920) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 8781478916191355863048) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 134155988795472) (lf 3227907) (lf 3227907))) (node (node (lf 119307280490633) (lf 9371765723749927010320) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 1144014369366868022) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 8781478919489890746382) (lf 8523604055) (lf 8523604055)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 79172353941520) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 109961632350236) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 140747891458070) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 972867685371740196) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 1597564) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 12080283700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632368042000) (lf 17181769883) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1144050111280365750) (lf 9003074058645175894072) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 810731505810817156) (lf 684626313834856464) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719541) (lf 8265060173910305767468) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 1071984263790706696) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195157) (lf 1071986469256413292) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 1008885489690476560) (lf 103914386137229) (lf 103914386137229)) (node (lf 1144019871287656622) (lf 1008916274136907848) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589668572) (lf 882786896194338836) (lf 140752589668572) (lf 140752589668572)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 10201464856) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 123153624727648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1153011674626949142) (lf 1876069) (lf 1876069))) (node (node (lf 79791760533807327459983364) (lf 918841536836894748) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11142328850567594852390) (lf 7896071240443822080028) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 1071947981182058534) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574823) (lf 1044936279760240678) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11745222791) (lf 107214464319540) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 12885819456) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 7231790284410349322248) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675347548) (lf 1071984267817238596) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963870386017198214) (lf 112159850332176) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548443) (lf 864790090139303988) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 828739302619283468) (lf 1810587) (lf 1810587)) (lf 3506477))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8264961083723387158552) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 1098963530357309448) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 8781623039076013375510) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 13087703092) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 1144000075715805212) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 1130533261996294212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662547) (lf 1099005863568244774) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 112157702848579) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 14362001492) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 738665111048454152) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 1099005865715728454) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48929945329673) (lf 9371729694952907980816) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 7527136373262611120182) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1099005861823414284) (lf 6241820749) (lf 6241820749)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 1143997876692221976) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 138004279705614) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 7969822192339821985828) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 14362001443) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 109962840309806) (lf 16308936883) (lf 16308936883)) (node (lf 130856783495310) (lf 138004280311896) (lf 130856783495310) (lf 130856783495310)) (node (lf 2023543) (lf 127555697508408) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 8322416707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 783720900679024684) (lf 3825655833) (lf 3825655833)) (node (lf 48934106505241) (lf 1044942874816839688) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 1108015258624950352) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 9371810759746200797200) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 918839882737614912) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 1071984264193359886) (lf 1827031) (lf 1827031)) (lf 3342663))) (node (node (node (lf 11208302727) (lf 734172511369134104) (lf 11208302727) (lf 11208302727)) (node (lf 11611234469) (lf 123155772080156) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 137999715794980) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 1098968476817162276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 900814488306475052) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740181) (lf 12080611380) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1099008061853302892) (lf 5839167571) (lf 5839167571)) (node (lf 7986913369) (lf 1153052358839484472) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832447000599) (lf 9371630615761105649680) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532897460) (lf 1008900882853265452) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687640) (lf 9003074032256896827400) (lf 123159866687640) (lf 123159866687640)) (node (lf 3473693) (lf 1108016365787070574) (lf 3473693) (lf 3473693))) (node (node (lf 990895282651873428) (lf 6346382606463792283672) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17248559295) (lf 1008916276016054344) (lf 17248559295) (lf 17248559295)) (node (lf 106994141370981130044981282) (lf 891794095449096212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 774702704428941336) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 698140414741495816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 8781478923887937257494) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 1008895937198424092) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452199) (lf 918820091528314908) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947140) (lf 138004280049720) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 1153022670817132582) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 105564056027200) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 13422461000) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1044916486537379848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852565098911132447113276) (lf 9076861041537218084932) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13745439023113) (lf 9664593936) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 864790092823658548) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 7969876222341210996748) (lf 1826971) (lf 1826971)) (lf 3391797))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 864774696976515096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 882790748511567884) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1108013061749260310) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953444497) (lf 105564659515436) (lf 12953444497) (lf 12953444497)) (node (lf 8707854107422429315212) (lf 127556637646918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 1153055656166457382) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 112163273277516) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 17046683732) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1153011673687425032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059040) (lf 1153051260267364422) (lf 17249059040) (lf 17249059040))) (node (node (lf 48932092846089) (lf 810727103401459728) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107765) (lf 8265060179407863906358) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 1153051256375050252) (lf 6241755165) (lf 6241755165)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 1008889887736987672) (lf 15772000427) (lf 15772000427)) (node (lf 12101460473106039095364) (lf 127553751908372) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 128108541542600) (lf 1153022670682914852) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835723) (lf 15033720928) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 123156980039726) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 129757942603884) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975031351) (lf 8707836081472738623544) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516071190675) (lf 139646433460291) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332377) (lf 8707754990291166740488) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 1099005866923688024) (lf 3227913) (lf 3227913))) (node (node (lf 237595) (lf 8265060158517142978576) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 1008911876090396736) (lf 8523341879) (lf 8523341879)) (node (lf 6510338129) (lf 1153003977911222292) (lf 6510338129) (lf 6510338129)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 7895981168451274506268) (lf 12684992677) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 1062939682415673380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 1153040262869221412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582788) (lf 94568939651116) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 112162400469046) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 140754334613612) (lf 16309182611) (lf 16309182611)) (node (lf 206716105818200) (lf 9002902928456405270596) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10256777044238889312262) (lf 7084252365015470014480) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 516157) (lf 9371756733043346669614) (lf 516157) (lf 516157)) (node (lf 761939) (lf 1153055654153191432) (lf 761939) (lf 761939)) (node (lf 3277089) (lf 140753999036534) (lf 3277089) (lf 3277089))) (node (node (lf 4362313753) (lf 702645112269930520) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620231151800) (lf 9371909871923351961676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 127553281589268) (lf 1876163) (lf 1876163)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 774702707113295896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 918844288368394372) (lf 1130511267736879112) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241477) (lf 1153029266813255702) (lf 15638241477) (lf 15638241477))) (node (node (lf 684626317392527492) (lf 1144000075715338268) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419407) (lf 9371864809538799108124) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939107644646129676) (lf 1130534360702631992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946257) (lf 1044943976341749798) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957263) (lf 109958679560259) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957911) (lf 13422788680) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 6789077433839769534472) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 1062958370958999622) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825410071) (lf 7527046280379342618640) (lf 3825410071) (lf 3825410071)) (node (lf 2056371) (lf 918833287546896436) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 972854491232206860) (lf 2056395) (lf 2056395)) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 900803495874592792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 127553751842828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1153052356557783062) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 13423370312) (lf 42333143965709) (lf 42333143965709)) (node (lf 11678351504) (lf 117659287601196) (lf 11678351504) (lf 11678351504)) (node (lf 16040681615) (lf 1130534361642156102) (lf 16040681615) (lf 16040681615)) (node (lf 8389566517) (lf 7969876246530466807864) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 10939760724) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 139652339056726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1153012773199069192) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304291655872) (lf 1108004263508508752) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 101715094462601) (lf 9371756716550672252944) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 963870383332311094) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 6125057700878335901710) (lf 14832738461) (lf 14832738461)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 900799095143686160) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 138004279771158) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 8707745998485074772004) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293082253) (lf 917571) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 100067638165556) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 134155989114996) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204310323415) (lf 1071984267011932216) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516071190661) (lf 6641512492847125954576) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 819749695819005996) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 140746615816200) (lf 6510288969) (lf 6510288969)) (node (lf 3260685) (lf 9076861052532334362712) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 1008885487811330064) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 963875880890449984) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474265) (lf 7969822183543728963604) (lf 141302345474265) (lf 141302345474265)) (lf 3539277))) (node (node (node (lf 7305658333200028598407) (lf 963853888912908312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 7084333436405832597532) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 828753601303609382) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 140753058955300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448974183116652550) (lf 94566322036780) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 12214730806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 7231754255613330292744) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105588792) (lf 1062957271447371844) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 118207768879239) (lf 702640715028725776) (lf 118207768879239) (lf 118207768879239)) (node (lf 516147) (lf 918829989012013102) (lf 516147) (lf 516147)) (node (lf 778315) (lf 1044916486805815308) (lf 778315) (lf 778315)) (lf 3309863)) (node (node (lf 6510092317) (lf 98966247473176) (lf 6510092317) (lf 6510092317)) (node (lf 680003) (lf 1144026463994871884) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1099005862360285204) (lf 1892547) (lf 1892547)) (lf 3490139))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 1297071878934036496) (lf 10201235480) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 1613893) (lf 139646433460308) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1153055654958497812) (lf 1990851) (lf 1990851))) (node (node (lf 40133852274697) (lf 864780749122306076) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810471) (lf 8264961085922410414108) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 138004279902246) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 1153056755543883812) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956871) (lf 107214463991860) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424645268) (lf 12885590080) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 8707502788712033533960) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 9002983993249698086980) (lf 2089211) (lf 2089211))) (node (node (lf 963853893275631750) (lf 100065222246416) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564861) (lf 7527091336166825705524) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643)) (lf 3391789))) (node (node (node (lf 1597587) (lf 3309943) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 7379508360984463310872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027664485213765386246) (lf 127553751810056) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 127553415806998) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803498022609028) (lf 13087653934) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 96218744414351) (lf 1008892085954936860) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 127556503429188) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317723697232) (lf 1153040263003439142) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 79724190736521) (lf 112163272949836) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 13691125836) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 8781325793804024987656) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887615) (lf 9002983994349209714758) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825410069) (lf 7527055287578597376016) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 1008905280899776564) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 9002983962463372509196) (lf 6510321741) (lf 6510321741)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 1333096278577676296) (lf 963853888913047576) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 48933703852103) (lf 747682759824424974) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 8707610890496253411364) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 1335380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 122059348295822) (lf 16846225488) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443654324) (lf 1044943977549709368) (lf 16443654324) (lf 16443654324))) (node (node (lf 46731190542357) (lf 1144031961552699459) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 17046683760) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 1153022668803866632) (lf 6510288983) (lf 6510288983)) (node (lf 3416479) (lf 135255500439632) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007061) (lf 864770298930003984) (lf 119309428007061) (lf 119309428007061)) (node (lf 12684992669) (lf 8265042170506912530496) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 9002839848374808018958) (lf 15101321431) (lf 15101321431)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 107212048302096) (lf 4765048839) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 112160655638556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906181) (lf 747687708499165220) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 127554355331108) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 17046986878) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568007182266614972436) (lf 117659824472116) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396716465226405969936) (lf 17181925608) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1144050111280234678) (lf 9076861034940148318264) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 810733704834072708) (lf 8264825971336519286800) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107974297) (lf 9371864818334892130348) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1099005861554978824) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277077) (lf 1099008067020685420) (lf 3277077) (lf 3277077))) (node (node (lf 121506572181645) (lf 79173159616528) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 109959484964936) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 7969876226739257507860) (lf 140752589668568) (lf 140752589668568)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 10201563160) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 139646433460336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 6789149499130388987926) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432583) (lf 85767544659996) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328842320922066958) (lf 8265006121918684200988) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388872717) (lf 1130534359494672422) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 8707691956389057855526) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 783705509597364358) (lf 1144014371850010678) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633258023) (lf 12885917760) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106488855) (lf 7305577260705321746440) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 1099005865581510724) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963870385950048390) (lf 9664364560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 7896071253637961613364) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 1044936278015410188) (lf 1827027) (lf 1827027)) (lf 3522861))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 3691372583) (lf 819738703387082776) (lf 3691372583) (lf 3691372583)) (node (lf 14430052551) (lf 1107970729612066824) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 9076770944255903072278) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990904631520952460) (lf 1130534361507938372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 140753058971686) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 112163273179212) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418967) (lf 15033172052) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 7969732104954111623176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099197104318) (lf 1108013064970485830) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825410057) (lf 7084360451406527102992) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 8265006136212335362102) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 140753058758668) (lf 8389369941) (lf 8389369941)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 7181017131) (lf 963853890657894424) (lf 7181017131) (lf 7181017131)) (node (lf 44535120437257) (lf 1062934733740933134) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1044936279626022948) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 14362632278) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 112161863598126) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 1062968266563715099) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523800663) (lf 1062950674377605176) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840616371656237074) (lf 13087244400) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 466999) (lf 783720901484331052) (lf 466999) (lf 466999)) (node (lf 5973401625) (lf 8707745983091911983112) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 140753326932048) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850667668) (lf 900799095949033488) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592303) (lf 7896125303430559924288) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 9076861011850404134926) (lf 17114587351) (lf 17114587351)) (lf 3408201))) (node (node (node (lf 13355786375) (lf 702645109250031640) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 10469900316) (lf 11611234445) (lf 11611234445)) (node (lf 1044953874296258756) (lf 972867689868099620) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 1107975676206120996) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 918828892922937388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 139650057355316) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718215763) (lf 1108015261108060268) (lf 7718215763) (lf 7718215763)) (node (lf 7986913337) (lf 1153056756886061112) (lf 7986913337) (lf 7986913337))) (node (node (lf 10256632912558071889926) (lf 85771570872336) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717040857240) (lf 1144008871808729132) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311374549144) (lf 9076861008551869251592) (lf 119311374549144) (lf 119311374549144)) (node (lf 3490077) (lf 140753462165614) (lf 3490077) (lf 3490077))) (node (node (lf 990895282651873420) (lf 6420169582758764707864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559225) (lf 1008918473160163404) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 1044943975133790228) (lf 1892581) (lf 1892581)) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 7895981166252251250712) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 738675560167014408) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 9076626829067826954262) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 85769423708188) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452175) (lf 7896125283639350624284) (lf 11745452175) (lf 11745452175)) (node (lf 100344237589254090412032012) (lf 1062950677531951160) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 7305793449980110340134) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 918844280247222339) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104703966975552176150) (lf 117661166649416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 8707529810309797806088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 1153051260133146692) (lf 2089087) (lf 2089087))) (node (node (lf 31337759301653) (lf 9664692240) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 8265042163909842763828) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1044942875085275148) (lf 1728715) (lf 1728715)) (lf 3424565))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652258) (lf 8265006119719660945432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 1130511268005314572) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 140753058840598) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 13422362659) (lf 1155085) (lf 1155085)) (node (lf 12953428113) (lf 109962706092076) (lf 12953428113) (lf 12953428113)) (node (lf 1062970472097415308) (lf 138004280164422) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 1153056755678101542) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1144026463994478659) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 7969741112153366380552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249059008) (lf 127557845057616) (lf 17249059008) (lf 17249059008))) (node (node (lf 84122774184073) (lf 8264952072126085890064) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 9371864823832450269238) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 1153055654421626892) (lf 8389369885) (lf 8389369885)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 1143997876692451352) (lf 11745452171) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 138004279754772) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541542600) (lf 7305793448880598712356) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 11677859886) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 138004548878444) (lf 62128917192781) (lf 62128917192781)) (node (lf 113039213249465437307715638) (lf 8781623057767711047736) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 99516339626131) (lf 5756068777307456864272) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 8264952087519248678956) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 1153030365385375752) (lf 5973385289) (lf 5973385289)) (node (lf 3326217) (lf 1108013066178445400) (lf 3326217) (lf 3326217))) (node (node (lf 1286299) (lf 918813496337596432) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 105560633147456) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 6125057704176870785044) (lf 6510288977) (lf 6510288977)) (lf 3440973))) (node (node (node (lf 11208417415) (lf 900803493190197272) (lf 11208417415) (lf 11208417415)) (node (lf 11611185293) (lf 8264916049926136627228) (lf 11611185293) (lf 11611185293)) (node (lf 1044953874296258696) (lf 1130533259848810532) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792233005) (lf 1062977066414997540) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 94565516730412) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 12214501430) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771729391762) (lf 1099009161364930670) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 206716105818168) (lf 1153030369411907652) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 100615582834835) (lf 7526974222785304559632) (lf 100615582834835) (lf 100615582834835)) (node (lf 499763) (lf 8264961095818015064110) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1153056753664835592) (lf 761931) (lf 761931)) (node (lf 3178789) (lf 9076870070726705397868) (lf 3178789) (lf 3178789))) (node (node (lf 6509797401) (lf 9371648634557661675544) (lf 6509797401) (lf 6509797401)) (node (lf 565315) (lf 1008918474234003532) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 8707836061681529323540) (lf 1876131) (lf 1876131)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 9371720692151699734552) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 1130512367248523272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 891795194960723990) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379382255801213173892) (lf 11544059948) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 1008892084881096732) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114897932) (lf 1130512371275055172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657386792662171728) (lf 127554489548838) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1140957193) (lf 109959484866627) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669491) (lf 139651399532616) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 675614716265152520) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544365527102) (lf 1098987168514834502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972893719) (lf 8264916043329066860560) (lf 5972893719) (lf 5972893719)) (node (lf 1400987) (lf 918833288352202804) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 127552744718348) (lf 1663131) (lf 1663131)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 3825524773) (lf 918817892505059352) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 138004279689228) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 6789149506826970382372) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 13690830883) (lf 42334217707533) (lf 42334217707533)) (node (lf 105564794618000) (lf 123156845821996) (lf 105564794618000) (lf 105564794618000)) (node (lf 14966907023) (lf 1130537660177088582) (lf 14966907023) (lf 14966907023)) (node (lf 7852433461) (lf 1044942878038065208) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 8322187331) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 15033303136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 7969822176946659196936) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248813248) (lf 140751984590928) (lf 17248813248) (lf 17248813248))) (node (node (lf 119307280507017) (lf 7084369458605781860368) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 1008906379606097974) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 738668409583337486) (lf 1826911) (lf 1826911)) (lf 3260741))) (node (node (node (lf 1543626759) (lf 918841536031588368) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1062934734277804054) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 891802891542118436) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479126669) (lf 1597552) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 105565196386356) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 138005085749364) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310323383) (lf 1099005864776204344) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626117) (lf 6715299469142098378768) (lf 99516339626117) (lf 99516339626117)) (node (lf 532537) (lf 7527136367765052981292) (lf 532537) (lf 532537)) (node (lf 6510288921) (lf 1044953869933281288) (lf 6510288921) (lf 6510288921)) (node (lf 3326221) (lf 1153051261475323992) (lf 3326221) (lf 3326221))) (node (node (lf 1946329101) (lf 79173159387152) (lf 1946329101) (lf 1946329101)) (node (lf 12819292335) (lf 1008911877969543232) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 1044936278552281108) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178833))) (node (node (node (lf 1122313) (lf 83571205759000) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 6715425576528734748700) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 1130512369261789222) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 9003074047650059616292) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1215997189231337478) (lf 107213927448620) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9002857885867424759972) (lf 12214829110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 630578719991365640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206715971371064) (lf 1098986069003206724) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 118209782161559) (lf 9371648630159615164432) (lf 118209782161559) (lf 118209782161559)) (node (lf 516139) (lf 1008901980485746734) (lf 516139) (lf 516139)) (node (lf 778267) (lf 8707538819708075819020) (lf 778267) (lf 778267)) (lf 3326247)) (node (node (lf 4362280977) (lf 100065759117336) (lf 4362280977) (lf 4362280977)) (node (lf 1614019) (lf 1008923970718318676) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 140753058824212) (lf 1892515) (lf 1892515)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 1297089471120080912) (lf 117657945423896) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 46734412161093) (lf 9371954913417183887446) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 738672807629848598) (lf 1990819) (lf 1990819))) (node (node (lf 4899086345) (lf 864776894858919964) (lf 4899086345) (lf 4899086345)) (node (lf 61026049777679) (lf 7527136358968959959068) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 1062940781927301158) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307430383788) (lf 7231952430489609371686) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11745239183) (lf 963869282075697204) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 5534689829625983565832) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056435) (lf 1153040265016705092) (lf 2056435) (lf 2056435))) (node (node (lf 963870386017198226) (lf 105562780467216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548467) (lf 8264961099116549947444) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 8707610877302113878028) (lf 1810635) (lf 1810635)) (lf 3440941))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 7896017195049270280216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736542807803314182) (lf 138004279656456) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 1107967979624726550) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 12080930868) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 1008892086760243228) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 138004280148036) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 1062977066549215270) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956877) (lf 1008918473160097859) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 13691224140) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 9076473698983914684424) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106334) (lf 1153040265150922822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5972893717) (lf 783705507516235792) (lf 5972893717) (lf 5972893717)) (node (lf 4362575925) (lf 9371954894725486215220) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1062977064804384780) (lf 8389402717) (lf 8389402717)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 162731479318536) (lf 1008889885857841176) (lf 162731479318536) (lf 162731479318536)) (node (lf 44535120453641) (lf 828747553117241358) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1153012775078117412) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098436) (lf 688195) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282405043) (lf 100067235512366) (lf 12282405043) (lf 12282405043)) (node (lf 130855441318030) (lf 129752774836304) (lf 130855441318030) (lf 130855441318030)) (node (lf 134706416615604) (lf 8707755016679445807160) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 123152819290179) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 17046683772) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348761) (lf 882780299124572168) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 17181769808) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007049) (lf 8265006115321614434320) (lf 119309428007049) (lf 119309428007049)) (node (lf 864795044384964764) (lf 900825486107148352) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843423) (lf 1044942875219492878) (lf 1843423) (lf 1843423)) (lf 3260743))) (node (node (node (lf 9597689991) (lf 79173159247888) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 10469670940) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502109321) (lf 828752501791981604) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 1062939679261327396) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 123157382692916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716473473078722576) (lf 1071986464089030764) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1112522164304265398) (lf 1153051259327840312) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810733705035423876) (lf 684626315713904656) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106115288719513) (lf 1008900880974118956) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 1108013060809736200) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162391) (lf 1108015266275442796) (lf 3162391) (lf 3162391))) (node (node (lf 846763051944411276) (lf 1143993478646038544) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047702584) (lf 8265105225299742343240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652184) (lf 1044942875622146068) (lf 140752589652184) (lf 140752589652184)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 698134917183275016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1153012774138593302) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499207) (lf 107212853379100) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594852366) (lf 864776897878818844) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 1130512370469748792) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 9002839861568947552294) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187857) (lf 918839888039215168) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 139650862661696) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 666607517010395144) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088513050675216444) (lf 1108013064836268100) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1253401) (lf 117657408552976) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 8707691942095406694412) (lf 1827019) (lf 1827019)) (lf 3359023))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 9371765728147973521432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 747682759690207244) (lf 15503794375) (lf 15503794375)) (node (lf 7986864231) (lf 1062977065475473430) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (node (lf 12953444525) (lf 98967589650476) (lf 12953444525) (lf 12953444525)) (node (lf 1062962225558880396) (lf 138001997496390) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 9076861025044543668262) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 112161125793868) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 917588) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1044925282630533128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 140753059233862) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972893705) (lf 7379508356586416799760) (lf 5972893705) (lf 5972893705)) (node (lf 4094074925) (lf 8265042165009354391606) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 9003074034455920082956) (lf 6241820701) (lf 6241820701)) (lf 3473729))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 9371909843336049639448) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 698140415546802196) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108541542600) (lf 8707691955289546227748) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049483) (lf 14362001475) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 11677630510) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 1062968269717995608) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 1071957873766563896) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980840616371656237060) (lf 139646433361987) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825655833) (lf 9371729710346070769708) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 1153029265873731592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 140753863868496) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667656) (lf 918813494458548240) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523358271) (lf 8265060184905422045248) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 6789077440436839301140) (lf 2089183) (lf 2089183)) (lf 3424585))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (node (lf 15906218155) (lf 10469998620) (lf 15906218155) (lf 15906218155)) (node (lf 972888033719779464) (lf 127554355945508) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930637) (lf 140748494864420) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980976582794) (lf 918841537910636588) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103916265447573) (lf 105565330604086) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 1130538762238869612) (lf 16309215443) (lf 16309215443)) (node (lf 7986683961) (lf 1044943978355015748) (lf 7986683961) (lf 7986683961))) (node (node (lf 10256777027746147745798) (lf 6641530507245635469328) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105565532897432) (lf 1144008871808827436) (lf 105565532897432) (lf 105565532897432)) (node (lf 123159866572952) (lf 1153051256106614792) (lf 123159866572952) (lf 123159866572952)) (node (lf 3522845) (lf 1108019664321953908) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 7379400274593406222360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 112158508220492) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 9002902902068126203924) (lf 1925349) (lf 1925349)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 8264916047727113371672) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 747682759421771784) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 1044942875756363798) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 85770229014556) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452267) (lf 8265060165114212745244) (lf 16040452267) (lf 16040452267)) (node (lf 100344827885064449117683724) (lf 1130533261190987832) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718383) (lf 1044942876830105638) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973577) (lf 109956800512067) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 123158724870216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 9002677715489687502856) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529118) (lf 972886377069412422) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48929945346069) (lf 139647641436176) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 918833285667848244) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1153029266142167052) (lf 2056403) (lf 2056403)) (lf 3473717))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 864774699660869656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 1130512367516958732) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 9076861016248450646038) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932939) (lf 13423108168) (lf 42333143932939) (lf 42333143932939)) (node (lf 105564794618000) (lf 112161729380396) (lf 105564794618000) (lf 105564794618000)) (node (lf 16040681671) (lf 1062958374113345606) (lf 16040681671) (lf 16040681671)) (node (lf 8389566579) (lf 7305793459875714990136) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013707411) (lf 123151745450051) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 14362214486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1044926382142177288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304291655872) (lf 1062968266563715152) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 101715094462613) (lf 810727105280507920) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 1008906378532257846) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 1044917586451677198) (lf 15101305037) (lf 15101305037)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 9664225296) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 1143997876692549656) (lf 15772016811) (lf 15772016811)) (node (lf 12101460473106039078920) (lf 1062934734143586324) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638249672) (lf 882795692287361060) (lf 15638249672) (lf 15638249672))) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638464533) (lf 11677958190) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 130857454231662) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310421719) (lf 1153040264211398712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 86321931657349) (lf 83572547584016) (lf 86321931657349) (lf 86321931657349)) (node (lf 466997) (lf 810742498443296812) (lf 466997) (lf 466997)) (node (lf 48933972287513) (lf 127552476282888) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 140753059381336) (lf 3195149) (lf 3195149))) (node (node (lf 1269907) (lf 918813497142902800) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 105561438453824) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 738671708118220820) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457357))) (node (node (node (lf 13355901063) (lf 918817891968114712) (lf 13355901063) (lf 13355901063)) (node (lf 15906218149) (lf 774704906136551452) (lf 15906218149) (lf 15906218149)) (node (lf 1044953874296242312) (lf 1071946881670430756) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016382146554406048989228) (lf 1071984265669754916) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961448974183116652550) (lf 107213927350316) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 117659958689846) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 1108016360619688046) (lf 64327403610181) (lf 64327403610181)) (node (lf 1693418338862694456) (lf 972885277557784644) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118207768879251) (lf 702640712344371216) (lf 118207768879251) (lf 118207768879251)) (node (lf 499755) (lf 864786791604420654) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1044913188270882828) (lf 761883) (lf 761883)) (node (lf 3309861) (lf 9076897092324469669996) (lf 3309861) (lf 3309861))) (node (node (lf 4362313745) (lf 94568200896536) (lf 4362313745) (lf 4362313745)) (node (lf 581699) (lf 1008918475039309900) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 9002983966861419020308) (lf 1925351) (lf 1925351)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 6715398552731947221016) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 85221278613512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 1044943975268007958) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 11543273516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226767) (lf 85769423847452) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 107762542051396) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713644) (lf 1062940778772955174) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 44531361882121) (lf 1144024264971190339) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091735) (lf 13690896460) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653084887) (lf 7969669054559328321544) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358953199) (lf 1107994367903793222) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 31337759301641) (lf 774698308261478416) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 963869282075836468) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1062926485121794060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 918817894384107544) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 1062934733606715404) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 747687703466000420) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 13691543628) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886327440) (lf 11543642156) (lf 12886327440) (lf 12886327440)) (node (lf 16040648847) (lf 1130538759688732742) (lf 16040648847) (lf 16040648847)) (node (lf 68727329169461) (lf 8707746009480191049784) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 13087244372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 15033401440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 1044936277746974728) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 129757942218832) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007063) (lf 8264961079325340647440) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559197) (lf 1008906380411404342) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 1044925283033186318) (lf 6510338135) (lf 6510338135)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 79170474893328) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 100066027552796) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 1107970730551590934) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 1044943976207532068) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 1335420) (lf 112711552868493) (lf 112711552868493)) (node (lf 93089501971846011145191444) (lf 109963242962996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843385361) (lf 135255500742774) (lf 62127843385361) (lf 62127843385361)) (node (lf 140204310192311) (lf 1108013064030961720) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 702645114753925252) (lf 7084234350616960499728) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362543129) (lf 8265006130714777223212) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 1153040260990173192) (lf 5973286937) (lf 5973286937)) (node (lf 3162383) (lf 1153055659521900632) (lf 3162383) (lf 3162383))) (node (node (lf 4093878285) (lf 1143993478645710864) (lf 4093878285) (lf 4093878285)) (node (lf 17114325175) (lf 105561438683200) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095064) (lf 8707691946493453205524) (lf 123709958095064) (lf 123709958095064)) (lf 3211601))) (node (node (node (lf 1140924423) (lf 10940022812) (lf 1140924423) (lf 1140924423)) (node (lf 130303739076749) (lf 810733700471226396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 91269867634726) (lf 1925323) (lf 1925323)) (node (lf 130307833233580) (lf 9076861023945032040484) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96216999387275) (lf 819750800632234030) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 139650191573046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 1044912088490803208) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1024123) (lf 140750642348100) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 94567664025616) (lf 118209782145171) (lf 118209782145171)) (node (lf 516123) (lf 95665833803822) (lf 516123) (lf 516123)) (node (lf 680011) (lf 6125057699778824273932) (lf 680011) (lf 680011)) (lf 3424553)) (node (node (lf 6509764625) (lf 105563317338136) (lf 6509764625) (lf 6509764625)) (node (lf 1630403) (lf 117656066375764) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9003074038853966594068) (lf 1990891) (lf 1990891)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p34610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x395c1fe861b21db119420f50eb8a121b9a874c7550f4e1f2c82c50e787ee18d42858428a1cb0a7480050e384f209b41d150e1850e39a2817c22f205e1df286fc7a70f95437617a8162a1b70fc473750d98dca1b9c321849ca1af063c0e381c11cc6375c28690d5826205ba869c58f095543462ff86988a43148428d859ea19f0c9c73641e384f2078c84750cd8cfe432e2ff86c0a1930fd430984f7081d40be3d387cb20ad14d61ff845d205d14ce299858d0a69431e35486250c11431600380f8a18742ec852d0a502e143062b7842d0ad542fe31290309f1b0ff47c650bd805e00ac6c0416f87ee10a40b790a5a14a1f1a85dc6350a2210a285cc1bd216f01a4050433d8c9201b421d433b86760e3c19e50b5807a049483b50b380ba05ba858c6190ca942be4118760a15b18142fc90ab8a4a10ea854c00f0016060a853c00b0309429640a8768860b11ac0524301860a0e1c18050a38b9610b42964fcf80f23f3a850c5c70bc53f6e1f08fdaa13f42745c983b716a142761d683a707522d620c5c03d0136005407641878316005c0c3509b841e011c110509986c20d7451146c988f21312362c6c90be21b12343c01d01a23e42341c6870bde1a0a84bc6ff0b6202f42ba867504ce42564208789903e1e22849c6bb0d7a2f5a3c6c7b50f1942463148228a11f02a4074508ba116282a846c86f03fa22ba845c1fd161542261ee8334a10f04d40c24fb79f6e0e8a842c5ed210717bc34c50818b22131283fc6211f8141f67a18f350de23b2a83dc13502c541e6054810ca0ef02a407646e98d521b1a372c6e50bf21ba2253c4a7084141d650581ff167941ce2db86aaa0e329b40f88a0aa0cf160c833506f8b8e177c833c5870985179e1fe85b70841059e0b390668bcb179c2c185e490a716e435547a590a60e0c3da87a48f3b20b43ce506d8da21b34517506b8c861c7c371506987fa18942105067941207c45355065a0c6419410189fea0cb2824831c1ff03fa2c220f6c1d503d9418683081fd03ee27a2830c9ff03e2298282fc1d903aa03aa82ec21304a2009a615c71f0e75308e61586eb1845416e00c8608a0b318e482bc3f7084d10661fe841885430a843928698a0ab0ff40218420a0a70b1c1d1505186060dc2827c123023a3672826cd572097046c6815049837a4042823c6ed0dd63b42822c04d02bd410e09e851b09e941062e384c4a07f40fc4dc86b9136540fe35d86bd13b940f641b8750a07740843ee50398f82211e41a874e8fcb211c42487e4a06f13f481ac83f0fd320b43f44f878dfe3e1a819c697021a1312818c3fd08ce40be021841ea05b1acc1d1502b8c121c1c357859ea05318ec32846ad8d5a1b023bbc20b0eee086a813c3cd07cd20ae41f86f70e8f1d1c41550258b4e1c2a811c3f50819408641a87c09b9f162c2ce84ac8e1b1bfc3864c4f834606640d68dce9827019c03684c48e171bfc3854c11989e304c0c88c10989f068c0cc8c4ea03f1bfc1d9870ca03b01e426240f38e0e03ca80dc26f07451aae2e385de81e71aac2cf40ef81de003407950158e0a173436f872a8e2f1c0436687168aeb0edc33a8710893b172480a4497892e15d424e50198b46153c2eb50178b6219bc7c350158e0a1cc4809c3db0e59059e0ff81f913d105860b0800f02cd0296052800b0145404603480a2a01f013420d500d9f021ffa805c3e10e5d402630d8418a00f08441918238a00b0ce41638164a007148c21d50018422190411b42a5815e0a940864fff8c3219427fec6490d520c9c3734ffb859e0e8a7fcc2c7066d3fde02681629feb3b2c79a86ef1e893fce09a81888e5f1c143974ff187fa083c02780269fdf188425184209fdb20dc3b14feb8c52013c20e4fe98d521b9a7f3c4f914713f9609b83a281670764059429985320a4c1d14fe38b6e3f8623c84ac9fbf00740c64fdd8c9608e211dc21104751db62dc876c9f8f07547e34fdb8e0a173c34b872c9fb30844326823a8eb31eec41187589f8b07547e24fd78f7a3f5640a87649027208c4094fd38d521b023ccc5b709591d363a687989fa320dc3dc4fcf8c9a08e27e6c81310461eea3f7c8490fdd1e1641e87849f973e0c4004fc98fde212441c47f590121fd27e3c5bb1f8b0efc0f647778f7e1ff43bb4f7d8b763df27bfc5eb1efe1eda394c7050e513f0e35d83b30e1d3f0632f867e903b2074350483b8f2a20b441f46598bda1b8a32bc6570bda19623a2c83b0ce21d1440c86a4903b211c42488168e931d2440e4fa1876a3e827dfcf8110713ec61d88fb09f7b0e5c1564fbb81c607b27dcc213042a0e8a7dbc13b004d3ed623e859e9f1f1bfc7c74fb383960bac0e74fb18dfe16d435d870e9f5f3e641f34793907a1e4a7d6c4010806167a7d5c53f09d614027d4c4eb0a293e9e072821d05013e967c286a49f4719c41334fa18b6a19c43884f9f858e3e7612783c107453e6e37f83530d760f9c3868f999f061eaa7cbca6314022b7c7cac3c302b207aa7c9c1f713113e460f681e90786058a7c7c5b50e1d3e36312841e901b214c1f387b38e9a1eca39fc73f101a17aa7c5c84f0f23207c3c8428f851e205c3c7c8490f1d3e2609a80269f0f1a843888f8590323e0e41e883a9f0321244234f7f906a20327bec1d501ce1db61e281ec8e971d2c3b641eb83aa07aa7bdc47f0985) (ReplayFast.packedGroup 6 0xdc04a809908d6398c1fb8e0700c61434099863908521f0c3e38837102a1ee43b18769219239ac1228dd705ea0db41838171025e058a122c037026213e40ee814a826739747318e070a1a018c732807f06820fdc71f82110c8208e418383251cda14cc85d87c7048a1bac40a87811cd61da440f81710f2e04cc09882e51bae0bd4513503d800e03da3bec639041a0c1c193822f1cda1df486f90e69fcf36f4030911293df375c4f78fe71cc527be6eb8d8118d207744f781e90b7215ba7dbc3fd083d0a1e032812b025236046de80a7050e415c7d9c0fb215e1f123dfce490f7e195a7bfc5950b1e14b23dfc46b0dd3398c37886ef1cd639b431bc6191fa5129e3dc883700ca443a206c6ed1cd909e641a876680ff3994206827900fe18fc88a8e570c1e440473343218a4e0c9c0c342799cba016c03f810f00fa31ac634910d1c7e09047248117023a36f46c080a9064240f47369125094e381c2fd85fd1cde0fc432b82bf058209e423743218482392472e805b18d631a41908e6d224a381c0df91232221129e30586508643182c31e90eb0caa399c232860f1cad0a7e23c84c880ff01fc88e40818cb619da03fc081021e443471f820d04823924253863f222a395c03f8e6d0c6e17ac08b8dbd053e436c15f429f9cc639b41518e690ca20fd430c86171cd6399c35390c90cb63dfa03fc4a7222a395c8868e3f0482392403f807d2006398c37487bf0ffa1dec14f910a863b0c7419090e2853f436c801863f041a043c7db8283053e0a8c7348633220a08bc183836b06de1b9c88f852b1f653ede08782be894f443471f82411c9201fc087807d18d631a472e81171b7a02a42538e6d224a381c8938e6f07e2195c89082c1057e11bc2fd85fd04f309e4136829f00923eda893ce5d1cda449470381bf2222397473691251c0e31ac634912386360c7c89151258c720fdc106830f21761f243fe877b045e0a0c83c44a780fa18f425391218ca2195c30d846ea23f31ac634911e894f18f41208e4918d631a4892912107da0fc41f4907905460a542535121848239246358c6922420dac83c829f224e0b02253c3a30d621b8c25386e6a24f18f47ce86570d621594373512598d631a418e83212247438c16083ed07460a5483c5121848239241b78371058e31ac6348321223f438c160511d823a3602855c63f07fe117c855511b8536400288cc5fb0bfa009a886d0010536442e08b8dbca0070ffc31e845f2005406e3189056894f1734396440d9cca10343058779207a39b480d8e3f0482392402c860b0bd201f472e910b220217e42fd8657094e195c30584651cae184c8865117852a09bc057825aa217182c733860d1cd6442632885f90d8142f61f88734a07b182c872501b8c1643da412c17d039d203e02d90e686630cac19883a2881b103473246358342015c81e4427834218d4881440d884e185c20687798c7e1942206c42721d639b430b807d1cba016c31a91010bf617dc3208e3f0482392432b840d094f398c23790e70f921f043fe88350ef61d3c3bc90db06de063c0458029094e42f23bcce63041a0c1c117828321b60ae413e90bd222d10361208e49081a203c884440d8cae119472b90ef041a39b431a805b07ee185c6358c69060e4424412828307ba08bc3bc877d106e1e9c3dc87cb081a42ec2428e070d020c6c13d901a904b442c73746d58c6a0fdc85d85110f921b543fe8824a217063c6358c6907e20ae41b8827b04de0b1c1d1831f221543ae30b90e58c7a1942213c4270c7e439473190eb1cda194430c86eb1cd543ae88a8e570062398c8758e3f00b2090472486e90f7220dc3a89117835e022a875c63f042243ac11c51158c7e43e622d90f8a1d7398c19283331c92381c0d9805721ee186c30c8e571cd640f601890c9207a022a872c4270bd7117c32b44279cba016c2138e4921ca38fc2f590ea901f063c88845eb9cce18ec734865b0c7a39b42f685f90c7208341fb90590f8620dc40785eb0d4e44363608e6aa213016c8779106a1d7442473181af00b644548728e3f0c72445c02d910d07ee1d543d387cb220a43ac2145117835e0c1c02d91031c0e0c9c88ace6d21ce1f0441a874f221b022c0188e570c361942881c05b07ee143421487c10f8e20d440a874f0ed2440a884d109031e4434888d0db06dd4436884818f21de439471f805b221a19442f985f50bde186c30c8e57222639b473586a71c7e18e410683f71cce1034207849109f636046eb91150bd6444440751159cce31ac634865b1cd239bc02282a107e20dc416382ef067e0e8c09a80ab004d444e3dc9111906e443e3e19058a21b0c9c885c1991c0d442687790e51c7e016c883d0e9011544162f88650a1cb016c1fb82110c82401c11c8e07060e0c9473690bb0a221f043e38835102a1d3c3b490e51cc60684881c08b000605c2872c05b21de066404544279cba016c1fb82411c7e0844320823721ca0a6c1418e691b7a18c421387c10f8a20d4411874f0ec203ec00081ad0115440630b8650a1ff0c9411c4ff3836e3fca876c3fd21d943f6865867ca1f739b437590b11cd543e630d86548dd30fd4018840f219213e43748e6b05ea375a81ed03d0f711ba601890c91cd6186437450ed809a43b287bc6410ca143d63209006a1e71c7c73750f1842208e2877c0290062)) (q (ReplayFast.packedGroup 6 0x1c0b6407f887a1952029c8490f460e0a000ce6500fe00040398dbd00da34ac03b8e070c7e17ac7318651022e028a000c07f00a6399472e83f7016e0004034806b1c0e38fc31c90d70266398c28684290f8e20543b4819d02e60c1c888413388d6195a000ce6500fe02dc69580011c7e397409981e3040a01bc029800b002e068c6eb9111060e0c7c18d822f06c6058a117c639041a40bc6358c6905060afc15c90e3025908160f1806f1b7a04cc0008e3f1a5602dc0298205022e08bc3e088350e9e398c6958e5d011600c472b861b1cde0fc41b7902921c21df2117ce631cba439c15342059cba43bc87481170115078e6958e07033200047038e5d1c7e18e410680b707ee014c0f18e630a1a10a43e487fd0ef6081472e86391cc60bbc69541e38002381c72e8e3f0c72083405b83f700a61ba408781e31cda42ec18787c90ffa1dec2f441e39a561ba408e8d81021e000403d8e070266397471f8639016e0fdc029800b002e31ac63481e30a12147c28c84290f921ff43bd90d51bae057c0b181e505d6167c117836f07d2438c23c9076845f0834183831d06c608bc14182b683c718f409980b7001631ac634874103c61d4c18e810b05751d4e00c801506da0dbc37382eb07d217fc87183a3052a096a3a0cc6b18d204bc18e908f20ee16ec0f583ed07860dc2374cd2b21de000472e8e3f00a6441a206c6a90dc104ce0c78e5d1a5602dc029813300de06fc0bd8179036e36f47318dd7022e00b404587550f4e1f2c873901b1cda39a487986e4826739740008e3f0c72083469580b707ee014c70381331cc6143421487c90ffa1dec2068205821e0814736830f0bd308bc7378283084f0fc415f440d9a56397431c8e63031e0bbe881830f054f39b4102c63d224104ce703818f07ee43bc0e28dd7026243a4045811d1b0204cc736851121760c3c8524133821e07146eb8131031e18e4099812f0a1205ba097c63d025d04ce6358c6906ce0c7416040019a5602dc029807500e204cc03a8e070bd2398c0388dbd016e190472e80530032045c28681a118d631a420682050002375c213836d06de08d417582ef07b20a0c1d182a71cd218d67d9901a884f0c1c19284271cd917a603a8e07033202dc87780711b7a01d470386411cba014c00c8117081b0fdc6358c6901161d543d387cb2176406c7368e69064a0db41b7823507760f6415383a305d60b2c6eb86e70a120812099cdbd1c0e19046958e5d02664482102c02d029710340454133831e190487781170116103428485111cda0c94097d1050dcd02de3df8e5d1a5602dc3748e49026601d409741339c92090471f8e491c0e067c87783f700a6002c00b80711b7a045c04587550ea604cc3d388230f961dc485d901b02be39b473481db040a081c1f285d1185639ba099c3f700a61d443aa88370f4e1ee43e590bb1cda052c23281331cad10962f49056881b1d543d387cb05eb0fdc212414b8c8242c40a540b7816e01d471f8e49048234aa05bcd2b016e073c0298e491a56381c1208e3f00e236f4320818f003243bc045874f106a1d7c3b382f500e236f40298307218a05b217ac235050603f2099cdd70c6e39ac30984fb081d02de72480b7025f090471f40b780e2442a051c61b0c32395c31a8e6a80ff399403f8d2b025e043c051863f08c6103485880a5013e39ac0c781bb038e0704021803d1c0e398c6eb8e571b020bd47eb8244814704bc087807f1a56399472e83f70f7e1d0418280a30136398c234800f005200fc01e8e571bae360427c80b721ea04cc71f80650c7210a43e188370f72102c20784850922182c73386510f2f17dc33e40b780fe34ac732812f0f7e043c3a0809b007e375c05184691cae0c147318e07032e02da3a0ce6500fe34ac09787bf021e063c0dd81c70f2e027c23487408f2f01fc6958e65025e1efc0dd81c7031e043c0218741816e395a374c6e91c9104be03f8d2b1cca1d04097476584223f3a3a0c63f07fe118c21d8741215614ac87d8e628ec706d405047418c7e0ffc231843b0a12381c20690b1222a195472b860b0e82028401f803d1bae17ac731819713dd1d0672b83f51cd6063c0e381c11cc6375c27b81310072273420787b70f7a20d440a87670eca42cc1228dbd024a3602206ce490c7e118c32a86191cd610343788e62881b39ac724900308190bd601480432192395a143c03f0135052e6eb8e491cd60c0416d8a24825f397403f8d2b1cca1efc097818f0296381c87a8e3f0cae11ac2348e631cae0a1c04d803f034e375a143c63900ca063c1fb8095034e375c09a813308521f0c41b87b90256360401b90c921ba39aa0a5c14b08d60674731414b831e028401f81911bad04be732807f1a561efc32b846b08d2398c72b812f016e06ec04d803f1bae13e44b141338a12142c8678188816f398c03f8d2b1cba0fdc70380630a1a04cc106863908521f0c41b87b90e821d8c143809b005200fc01e8dd71b0204c427c8009029602dc205428780c6435a099ce5d1cc6381c28680631cca01fc69583f71c7e04cc10886410472070418383251bae39b409890c2825f399403f8d2b1cba1efc32b84691cae11ac731812b1b0200dc09790f51c7e18e409482871cd218ec32886191cd63f9c86442e58c3240a2097ce6500fe34ac72e87bf0cae11a472b812b1b02) (ReplayFast.packedGroup 6 0x9167a5803f00c637347b382f5048a3cc43eec06d0ec3118c04f42f58baa018c6e6811b02d214e40958db1014e0bd4798806d08c620f42e585310b0a165435584b1162e42ec2258f1285eb0174222850d0ec20bd2122c5d5023614e421190e080c7019c09480631e26440c7b340638252019c885843d0fba3b948838eaf221a026c0e381bb1eb638dc12287c31ece118c798863900c509163ee8ee500ce04a4886809b037638dc0e38f5b03823804885843d1fa23fb487f82451b6144368838eaf221610f40148041007e39fc70086151ece11ac2318f5b1e6213e4253840ea20f39247b349d1801a04323eed10d1cfe3d9c03381290082026c885843d080a11ac231861d1eb63cc47a58225044e09d41698db1095e12343ee8e01036a38dc29981210a1a27423eec037031e13e43ee87bda20e1ef2885c12900ce029404f8029008200fc01e8e7f1c0236c430a910b1fae3b94886c23d1ece39247574fd7838e31ac7ad8e3709f209147eb840ea217019c094809f008239fc0528f671c923abc11e8ee5038e3d6c2258f4aa20f3f540ee814ea207010c234809ea1ff00e427c840b081e121430a90b504ea39fa86ec06701351d660ac83c30b7607aa25ac759018912be257858709691f7601c90dc88533f8423c858309850aae1558f9080c7018c2144425806e123427287df0fba3f4481084249fef04d47fb50fb858e0bea87ac64b046d095e12b8608a1e716342ca84c8a1df164c2ce84c49f4701ac7d150ed8156096a07ec05d01f943a631d9100a1cf16ec85250e18fce264286fc0652076138a86ec4f90815436e14182ba8f7300e408d80a7091a1ee23f1c0690fc5435e1ef83a2a1ab09f415d4ffd87e20b023f1cffd01351d7627180c30eba1f8a867c5b709554336309840ea18f018403290c5814e1d82861c201162d42ee02190b38c3610722c7c58f0bc542b603580a0a15718f432a50a5877e07aa84bc0ad01d5424601e809ea0b301ac04f48b5859a04fa07cc5bb03d1002607c88b5215e00225f0c4f917c1410e2c785dea05f01ac7d0501b8c421e8a80bc34d15e13fae021806d1fd54056036883ca027186c7db501188fa02ca807c34d06ae2b6a804c48d204510962129022a00701a40c24ffd801e06127f7c64508753fae21d85ed1f6d3f9e0dd80a09fbb188420e4fd98b1a16542624fcf8192009a7e1c5b9078607b27ddc5b903d13ece35585c714493e8e1538fa1853a3e4632382369a57171c36449ef8c2e193a424c64d087520f631f843a8fcf1aac2e387e681e73eb4079416f80c605ba41bc6ff202d20b60ea8f908dd3190c3744245834e091236ac0630da9208e1db9096903f0edc7d14815807a34aa408c06713dd202631d8652900f0ff486347fb87ee42ea2bac6ff0ae91c5e2e187168e2716ec7dd421b8dfe1c4a105c20b043507860e981e088130fd4204440b87ea102a208c3f508211c6638087188e371c0438d47f98dfe3e823dac6ff1f851c3e37f870e88570fdc21547118dfe1c4238ec7010e391e863da87a08edf1ed43b7474390121d0a3ecc809100d1e9e40487d88ebb1e9c3ae47d7903e1f5a3e8c81f0fa11e0640f87808f9f20b43e74795905a1e523bfc82d0efd1f4e41e87d28cbb212432e47f790921fda3cdc8490f351dce40a87728fc3208c3f0477190461dc23abc8370ead1976408865c8b031fe42c047f78fee16023a1c7fb0b0100263a180089f3f187c8664f9d8bfe19fa7c7c061203539be03b90ac860b071c182433d87fe0cf2407c449101d39b610790909cd7100c821406580ca4162734c3fd201d399e38290129ccb0ff47f74e6387fa4022152c07105491db60ea876c827f075c09f425b8426096a393c7050e4d1cae382872a8e5b1c143964237842208da11ac2110469079e0ea81e683d307540f441ef83aa07ba114c20f0451089e10782268447083c1114225841e0892119c2110465106e1fe841a88430ff4210466b8e1219aa21dc3ff08750b4610a82d089eb100c27a4221841e088272ec3b91f1d10761fe841c8ecf01d43b3431b8b9e0c6a175c64905d5395e03a90f48bd3084c2f44e4980e2446a71fc3df2029381e03c8fd89baf0ff47f54dbd872e0e4419b4d8185360432695c12b013531ae0dd901098d314ac7fe4c2b80d6084414d8236944b161c26449ef8252026a4e6c1290219211e00e80e8906b11841ff852306791ff632f867c8fe7160c3f3c58709891f2e15f8f9d05811f261ee8f9e8f8f01ac19047c187e20dc23dfc47d09611d863e288230ec203e23dcc1dd01851e8e23c84b08a3f190c28f477d8c3e19f23bdc04308ce42e23b4c65f1ef51d9e10883331fb91d7e2ca85368eab0a0c07d432584220c9432582348ea711e42614239842208e411b831905311a1e2dd8686864308441904741907a1f9a214c3f7085103ce079859f027a13d2374d0d10dc1103e1fa840e8bd3198c88b451f8e3e1b8228cc61f1fa50e0e10883828997042401344298a1a10a2263c1bf0ad9107e28985810fe620b43fc438386463f3a190c64b21fd0c76423875e86371a5c805430f80ee42aa177c4bd0b3d0bae1ff80770a5610ea15bc4790b3d0a9e263858f099508be07d8205906a1d7a0f1c1bf06410006000843d0cae39920b9c1c3007e02820b6c61b21d902de1fe8049083d028e2e485e2800f))) (q (q (ReplayFast.packedGroup 6 0x262285bca63160207cc50050af963219bc58850398ce21fe480ad09504c540261ea8aca9fdb20ec1714fe790963e0c3da4fd78b5a1ae43874f8f8d7239727c4c6f71eef1d1c4264f758fd213f27b3c5b921493d6e369871a9e970f4c367871a9e630ebc2d580bf1e2705240f04ee58dea3abe3a3883e9cff1fd44284e578f4e210a71bc6270445380641f8dcd8e8e1bf26d8c0db03d935b62ff867c99df012c1104ced8c3a088a3e4c5b91f891f1611182210bda002c11b47b98b7207b23bcc3d706ce0fca3b9c1b5210d1dc630e875d808208923aac4632029199e022816281e716140794653808a05940ea81e50b3d12e60378f8881f704dc168405589b212e2004c4fb2199001e02a8007001235b41558eaf047e03ec73f42ab80e20aaa07dc007096a3d9a016c02d089e03ea31ac629009e0892305c047044914761f583a280ab01547b344b9894e408a02ac0091ada015475784b9047e39fa25cc007096b1874814430f80960c3a252c4a508f7012420d43198c52013c210405580aa3732053c66704b50156003829d0c8e08dc03c8f31046a00246b68cef19da11ec2f786990b9e0f7c3958f6700aa187430d8e7f1e26090c0178ee506320fc421382b9021e09748718f4b1b62123405384b5047111ee7b39029000d01560048d6d087a110c02a8652881f149422c884882db012c17c816c881718a40278fb6863f147428b859e863b01347c642ef89720bba187c61d05e2089a122c615204508e630a9008845f11ec33540fd8c7e194a03fc2c70671018e03c823880ab186c78940079eea00246b6800700523d9c07e80631b62012402380451e2639fc700823f048618547578ee50c82392472b8dcd1c6e01541228f4b0232022c03f87511e623f4420780fb09f63d6c7bb845f2161018e7b38029001600246b680631d5e08fc73f804b0c3a38043bc8f311e96068c0cb42098c7e06ce22f865480c700246b68e49200237341418055014e044431a8f3100c6022c117874e80c700246b6831d001235b472b830f1dca06cc7ad40079eea001c6d890b700c503f607e8f31001235b488a8f13089a3d2a031c0091ada08247b380631cfe08fc1218eaf1dca395c18ec1991c6d018e0048d6d19de33b430e8227044a0f0418e8e3700c63abc1208ee504d60c7a031c07500c50c7e18e8e37031e33bc67682e907460fa418f836e863b00246b6819f03263b941788e00841300246b6802b04123cc418e8dcd00aa044404587510e9e1d5c1028f67001235b408880a700aa102c73f823f1d5e01e43aa9000881700246b6802b0c3a089412e80c5090a102c789848d1e95102e22d841c863b00246b6802b1ece3d2c724811f1d5e08fc02c82411cfe022c772861d0ea2089c7e882f31eee18fc32a911508be3c4c8648f5a85eb193411b4209801235b40cb8f4a840f09ac1d141978c62016c015811f02de415a07ec0091ada111c7a5407f80aa065a003c0091ada081c73f823f1d5e3d9c7248dcd00aa090c7728e571c6e00bc7ba80070c363c4c08b819905ea0a0c7a5844d01fa0c740454007801235b47248dcd00aa395c71b86411eea045c0cc82f5050608248788307000e1d3c03f808a85eb395c71b80091ada06647248dcd022e400403c8f311b9a00246b680551e96111c0cb4245801206646b642099eea39246e680791e6200246b68e571c6e0a0c7a58119088e3e3c3e290af01f9081e7b3827500b9065e7c7816fa072022a0b6c627044d04c62c18530822b05dc09f40f780d23f9a02ec61d0449001e02e820504f2001c07b40fb89f2103a061c069013d018e320861d21e208dc11387c90449017e3148226801342dc00440338c520892004c00900c6017c7d18eae8013017c757806b001236c401e812b05ea027a004c0631b9a3d2c08a805f1d5e05b47008033014e01ac06185d51eb6118442485251c6e017409888b90011030e0b68e0103ba018c6e68f4b022a00cc053875d090a1234789804308ba106a02fc16d1c02018c6e690b7048a3d6c0b7810f02563d2c6d881a703ba1754019805f1e620bd4061875b0ee6081a061c16d1c0205bc0958db10066018c6e680a703ba3d2c08787b901863c4c24280c18086106a02fc0a700be01943e187c50eae42bc3b880c101f6082412e828307ca0ae20b7c2451eb642dc0b68e011ece05bc03491031e2600e427c819708c63d2c79880650f863f44207840b0c1618542468e7f1b620104635c2750449065e0b78069013e31ac0208ee5047a39fa0b7cf67216e05b47008e3702de3cc403684632206029404f8f130052010401e8e7f1b6218547eb90c682df05b470082451eb6065c09890b70c7214340b742459fda091287fc0410441431e11e8ee4a18b172c14f50b7887a091632b8f6682db00fc1228f5b038605b4798806d08c202820b6c2451eb6018c6e68061216e043c0958f4b1b6205b48638eaf205e43147c78f74a18f09147ad90b71e9605b40318dcd025636c408790c682db10fc7b3816d1e2542de1228f5b038642dc05250e180d6026a85bc2451eb63fb62358f66848b00fc1228e3700d206d404d80631b9a00fc1228e37036a3fb4798806100d2043c0958f4b1b62175422280a7216e4384757902f1eea3e3c3e290af01f60a0c8008f66a1c3111486f848d1e2611a47b34fed80d2028417ac4631ecd) (ReplayFast.packedGroup 6 0x3e4c58088b705662b2c34690170e221fe453183bf1175405e4208f978e921a7a45dc5a10b6207b406e8b10916f2c6c0618ab50ce20edc8618f931602030c55a8b1b1312469456f83bb076e20fc42187470e9622dc53185b5017246340f0821702820bec18082c70d6a2bc480b9124916f21043a48f931602030c15d8ab5163626248d28adf077622ec45b81db03aa469c2dd8fc70e2603447cb81eb031e020c0aa80a5004e042c32b904ca34f262458d8ab50ce2460c58851a58ce20edc10c918d14c64694420878904d202d405e8fc71621469635d901ea31b19c41db87f9017246328d1c8410f1246528d0c5a30aa2175a8cfcf93160207d40ff8a631312467606e8fc6a337020c6b451998ab21bda8cbc5510a0146561258266a32719d42d8821aa32316c42ba47db8f661f6a85bc47909553e4e7c98b1a8f0f1e543c34f939f262c5c58981fb14c642dc0c780c3156a0ea47eb8841108a1e243d9919115be3e5c0ac83c30b76079c58880b50cea0ea41348267042e0df41f3834106920bec1638af0a323030c55a83a916263f5c8c5c8450f6620fc3ca918aa31f0ea440f837d1f35463684a8268a3170ea41a882190d7e0f9c1bd82e0a3130f9c8bec37b05c53e4e0618ab5075245f42dc8a630b6e2c4405f85a1163615d4421874b03c219d47c9517da16e030c55a83a922fa2c742e485df16362c6429c85630ce22c4c58a84eb0d7216b47eb883f0fd214047c9c35d108a1ecc420878901862ad41d48f9307ce298c1be81dd04cd45f61d483cf0d56158c5898b150b861b3438d884b1f063f5c58d517b8a7e1ae437b516789d614fc28a50b7a16e2c6a863c5c50bc542de1f290b71402080458b80c3156a0ea458c835f0ce23e4c861c7110b5a2c4a7c9c3a9107e210442287950f121ecc1f3837d06f6099c05a87b91f760f0c0a08adf0d760b8a061c0c307ca3e4c85b90c7140244f4861513f8e9a20ca7c9cf93163544ee3f48500a27312048b350af846242227c9c0c3031e0eb489d913f1f26298c1e28f7d0b722c448578b131f2e07ac2d886b906a63e6c0a0837b227144fe89d80c3075a44f45318b131f1e21143d9835d204e0ac4565513b81860eb458c83e5162e1cf40fd82030b4e298c4c483c51efa036c58890af1626079c26a87110d7215440a0815922f63aa63628f5e9cef170c89f4dcb8d6a397266bc6cd079e1c6a3bec351204d0c9632f877c81872c040618a63064a45f458b432596362c0415a913b163a2c0458c82af15961a340618a63131207c450083bd0cae0c941f883eb23122bc46e58cd71cee0b1c1678adf0d760d5c76e90850d8539de19a833702fa1ba266bccd919ae3b6c7548357047a2b7c73b82c7040d372e58082af159644ec58e8b190d1a195c1f8918915e20fac0618a63131207c450083bd23160d5c56f82c7231a336466b90e3074636a415281131b9546363238fa1205e1a640bc85ff039e0ce42b1851ea3173b6c155902f1b82045c69f5189860e08b41a68e8b22923b6a192cacb0ef22bc480b86cf045a3b847b983251d5944ee0618a6316020ef41ed9189162e1cc42e482b5055e0fcc395898915960c940f88a010ef22bc432b913aa3132c040618a6322fb07e48c440c39602030c500917d0b722c5c0ff9189856a26228c3ce7f0a29432640e86a10af6432440c517d877a36c44c48f7d16222c6c58c90af0b6245f438591858d722c4a8bec4d91f49030e58d82b51efa2c4458985ab22fa030c56f86bf07661c3c420874913122c64857918389b21a928c0c68d106d030e1de836902b207440f381cd007a036c061517d9efa2c440c781db077a45f4169836902b23e5c0f385b901b62c5c58d898909ae09d413e90af05f63b341639016a2ff17047a5517d96262b7c58d86bf22fa0ad44c48adf0a723df45888b130b560ef41d9870f107e45fc3a3814103d616e458b84d7230209d413e90af00020b5c766518186821bf28bfc5390b5620fc3f4850109d62c542b18b1709ae45ea8bec2b513122b7c7be8b11162616ac1de87c903ce2c5c58d814109ae0ecc35f917b215e086a8bdc539107e210c3f487d90a0215e42eb5179878a036c0f3815102ae36c42c3808d004e41748bbc129016545d6275853f0d9a14043f2871aa2e716dc2ef5171869a08b4745516981ae45a28b7c35107cd45b61ae83e6a2d71a3438e51698196009a8b3c101016545962f285df0b921cd2243c48709f9458e3108fb6a2c33ebc387515f8e9a1fb28aec2c50d7e44e28adc5ad0dee3abc38751598cde455e1f38f990e21455672b8492a2a716e43b681eb008a033c0a88026a2a307142f0514f858a44e61d99138a29b05940e5514b846a381c34982a6a293191c11a51478b7207aa8a2c6cf0e363ddc37a513d878a44f28a1c76f0fd945063d98832a27f1b3438d513d8b7236c289dc22d1d5944e61718795226f20fc38751358e921a92899cfa50e1544c635e86f6a25f08b4189512d81b6079a895c5c50ac61782894c5850d55449e2b186aaa24b1b3c37a51238d1a2072890c43902f614ca88fc4f50ca544762f88d6ca237171c2f0511786ae1af476e511389b220da888c6bb06ae3b72887c8430fb2175a886cf4b0d72212c7c19024a21716b43da51078d721c2a881c6b90ab24336700870a903b207438e50c98fa61262863ca0103fa)) (q (ReplayFast.packedGroup 6 0x1d462c5859d0956065c0198c7300b230fc2c9905f001600f4614823f190e0c167d084c8832f00cc6398059187e16742c581d9024e0c140398197021a12ac14d905f190e00f43b0430580b230fc093803318e60c3c0338c2900e20c12187c59d0b26076408682a30985065e02c8c3f009201cc88c90f919a503162ce81d50b16076407780e9009212aa019c059187e09d4023859d03aa162c0ec80f1006612aa02ccb97189a031402c8be1190d03164e680c5185216742c580b5096210f42268dd7195101660628c2900b227345cb8c4d0482334c64a861d061e315c3a8807300de32dc62e8193032e339a3a8c9cd061e315c30e80c5185200ac08f81d703b23fc4654848d03ba068c04587511fa21d5c00480c719d6097490949cd939a334a5f0c29b00e23e8491449cd972e31344e68e49190d273663980c50ec308fc6144305847e321a062cb97189a16742c580b50962164c03389cd05460a6c0948c8709860ffc91b8ca9091a03146398cd3047a32541828ccf08961d846679237195200fc62b923917c103160eb81d901892e5e5cb859d246630a42c980f5098a48e62318cd2972f16742c580b5096248cc614859301ea131491b8ca9091a01b41ff84c903ae0e2c1cc81d92472009c01f804118ae31cc66988090c3233ac18182dd09f62e5a91cc5f51012334a91bc06d0086139422e85f5083948d60268164a46748cc07a859d0b26132407a859d0b260a7491684c4a467321c07a859d0b26334c11f8c730c3a40a42644ce7a052339a4e6c1d900ce2732918c447018548a62ce8593245a130a905c1d524520754905489388c2130a442c5b507721c42435c1d5245e22144358201112548be457886f83e621ba916c07905e948ae3c487aea45325b40fd8990a417482c4e352278be617d4013520187fe130a002c48d00091f7e0a3920089cb075c0ec83fd0086009a212c43f194903161078041004d001621f803709ca10943ef80050eae0312912d0e90985488e0ee8974a15742ac298447388e6030a910c5ff0d09487e2ce8593098548760eb81d50096057a3fdc1d703aa057a0b7c16f0ff5486e0eb8525030944660eb81d92231486621f80c2a42f17dc342521583ae0e4c1cc8185031a06fc19b4c9f88a2030a61cc59d0b260ffc2624c339872123c2458c32987330e42488c9ea413080c904521385e6088a332c7090cca167a908c3fd080212aa907c5f90bda1b1a134c43308d90996134837704c91d7e2e5875f099948362e08b0ea417261c904c1f914c1481e77c8d5708863c62902c44d1ad1480e0828439054d48062d686bf043640d48fe51ff863e13128fec4eb0a8214028fdc6ad05f547e60ac830090770ea48ca42e790760b9a8fbd1631fc147d62e58439099946ce1e191b28aeb16948878574a37f1b7c8df51f38ac6214a8f8c17b039d47be38d8f7722630d4c89851ed8d9a459a8f5c3e10e591fc63f88f831f1d47a62dc8f94a3cf16bc0a486bd0a7e13ac28087ed0e9a46da8f2c0dd03d1478e1ed8731239947863258234a3bf169c3da51dd8496208a8edc4f1027d47661ec82baa3a70ebc8e951d78b9610e436451d5807e027a8e9c21904d1474605f8db2a2a316e41df81eb07b61cc42e4915107e5473e1ab8ee4a39b0eec1b483f2a39701c411951c9849619cc8e3c0bf04cd4716344869ea3870bac4248336a3831ae4275913ba27620fa8dfc17d067146f62e485e0a377171c14f512586ae44928dcd13f0df946de1d7821906ae0b9a8dac481016546ce0ac81e6a363188c11251a58b6a19c48d251af876a3cc435f876f108a464a868c5f921a146b62d88710a3571abc27a51a98b72028a8d3d0950e2128e62a88a3881f71ac407d519f8d9a46164158e5c9f271bdc7bb871a81471cc40514b1d816a46a258dc5cf1ccd1e1e03a823285bf0ebc162834304320b7c3c3826895e3188c1114a018b6e4282061c0c31631148e2dc90a08187030c55a8b1b076e3e4c58086710a460d045008b1d233e2b7c1b18af10d9e469c3a391850de9469e426883f1e9615c4388519f8682402633883b70d761c3441f88410f2a1e248924a01a0122c5c5008adf1636148c0618ab50ce20edc2d3871110821e2441f879506821aec892519b893215ec2eb51258432098c861c38105c1280658d8f931602148c0618ab50ce20edc2d3871110821d241b48a01233e2c4426a86a4a0133e4c5808b1b0a46030c804873121862b7c1b482b31402195c4c480a52335430e7c98b01093a1a2458d80c3156a19c41db86bb202e1c32804cab50ce20edc8618acb224a20a48048b1d0ce20edc8d351a98282079a8d3c24b10821e2413183db0682086480b8adf0d120da424e8a01162e173c2ae872f0d961bea804cacb0ce20edc804868d224a212c38e8571234b405c38851258ce20edc3c28f83232a1c443fc80b50b4e298c3e48b1691771a3438c48b7858a0d1417045239f262c0445b8b1d07b62c6c0618ab50ce20edc45d88410f12148c1f983bb15be08648d282631312092c1598aca8a47030c55a8f9316022c6c45b8b1d117621043a483db0ce21cc458b869f0d4a1a2427084d513122c448cf85cf08f2280439784c30992192417581050252073c291843aa09b0efc1f948bb87b619c41db87110ff2169c5318b17077e1cc41f948b79636030c55a8671076e) (q (ReplayFast.packedGroup 6 0x33262d686710e21331e36c860898f719d463d422f84a608ba65bc6890d4132ce3c4883a98d7011c6354ca98cde136464acfa51905321e2ca84aa990719bc8d64c8188620a9a63fc397050131ee05e826698df0f0c0f54c6d8b961322633c42d0a6531961ea912280ab137c02a40f38b2a03ca631c3b9207131661e9914498af19c48c74c518b46465a624c5c12219018e32680628d0f00343434c4787aa45aa4b7c47912dd1d5e2df8756988b0f7c8df47df87661f7a381c357201108e601a82388cbb1c0c32e4be187a62f823dec5c70f7909162db87a2807300ec1224009807200223b9c0690ee530fe1db9192985b0f146d8440f80ee103a614c3ad1f351c4e0ea8712870718941c14c2388d242ea424c0791091305e0278e6c982b430c1304be18b863d6a4b7d01b0959256e1e2915292ab036c8d9480f8e7a3f6a3dec5b70bb90c367c0871d0e3215f418680528eaf14ec7d4474f875a3f5a251c4a309911b5602691628c2716ec0f644a3a0f201cc2614317893e128c2cf4315862e0dec18a4383809a1082190c61f21f909e603b82eb04f109fe03b82798a4a4852102c01b20b506ae0fd89e8834306844ad814512dd06860a4814712a9065e36f853682e310c4237402d808e09fa014c033005243ac2c991010c7e00b4344859d098500b6874886b005a185c1048c8b18a2334467b824104ee326490986eb19e9052e35386d48223012c0cb402f809e065a016c02d0c2e4422016c2f50412185c8728c23185900a6019820905ea1d5c0178623032e09dc0258047242600a4027822305a630946648c531876336c65281ab09f2184c3de802c805f0bd40178c24811701c4623402f85ea27bc045800b00e23124017810f0222315c61d402f84121d5c17a89ef07063164664808b00f232cc286844918de00bc0d080570295022e104875705ea27bc1c18c5918de00bc66481a100ae164c2cc832119be14c45f081710e9e022c21e8449109232ca0b8c50f0342015c810820504f2203c659922d0eca0a0c14d8307189240f40b84be185ea27bc0878c4718920464661438383ae164c2cc80750ece0c8c1c1852d03191d5e17a8be10eae32425f0c2f5032e1d840058c448ec31d8461243059852305460b823d1831082617a859d0b262f84182861704112f862ce858b032e09dc023804f187d0c162ce859313de2f8418285930b3a40744f74c5783aa07646314c51991608fc63b420984124892622cfa10b2616745f084c88ff701343fd49ef93de3092621c107008a04b23b0c761192130a6614824304823192614cc7b047e319a4f7cc83047e31ba430ccb308863292404c62108311d861208c828eaf30941218c6e85eb1d5c0618761042201ac272880905ea193421242f58ec240bc2ce859318560bd42664425884a330a17ac06b05e920560be81cc901319044f747618eae1d8461c865710291d5e3b08c3903ae164c2c581d90eae2054231846b0bbe315c430823d18da00042ea81b111a630a40488097061e009c4048c4290c3162c2c985df190231fc2ea81b118fe075c0ec88d31852024404b830f004e3114404c11b10c11d5e3b085930b1620241ff84610eae177c01f8095012e30a40d881a518a1311e0ec8d80901340bc90f47618ec216742c981d919222024623806702520434151865708c6130a639c1b5013520263b08c9101ea16742c984c90c2e16742c9880898c709f407448099012118c2624c5d868e261213fc62304fe08925cbc8b3110607ec46b486b8c82440240acc6f047a320a3b0c8150376071c2c9859910d61d8430b846321561d523b0c76110d60ffc40a81c719922e5c6528cc903ae164c2c581d90bbe31740618097004e234c2ea8cc298bb112c6614b978ec220540e385930b16139422e85df0186156c469486b8ec243bc094830e902b2054435859d0b26019c036806918b243a426648158b3a164c40a8b9718af16742c989cd82521312212c4251965205643589cd18b2205490d8cc918ae028406180431986112c6524c57987633242ce85930b16117425685df1986329424685d516450bd6817859d0b260bd414d84c8939b075c1c983990c2e43944e681850ca2315c320833e98af0dbc1f88c62987301040cb49cd8cae164c2cc846308d614b2435c86b139a17fc2f7865f187131368308956987316742c98c4d007e01041c585930b160e6461c85e307e21b048284c4d814a04a426449cd90d6273401e80430b3a162c61fc4ad0d0530e6005803f0b3a164c04a8c29187211845cbc30f09892736435803f0b26162c5cb80a5139a0fc42f18c29032230e42358c52939b00f401f8041008616741c581d5073241849058799139930e60ce819118a130a60ea816712ad2e5e435803d008616742c582b5095a21ac01f804107160e644e6c67d0c3e4142435c811139a028440a809b172e07640eb80a10b1630e4013859321de11844354c1383ae0764913486b8bbe21aa5cbc59d0b260ad43418dcf08ba13124e6c06d102243ba3b0c59d0b26304a3a8c4410185065e13b91b0806700cc66340598886030a019c59d0b26065c262803300b230fc3a8804907fa075c0ec806d08ba009c2fa8fb6806730a4019819721dd1d5e0eb81d9042201e40134751832e43bc02c8c3f0ea204ac6148033832e00cc639859d0b2608fc64380790609) (ReplayFast.packedGroup 6 0x4c8455e430d967e2af43c18b3d264a2a1418683d9239a2b9a186c3b706192a169928b3d0ce2043c16982bb07b20fcc1df8219263a46341a18a84a64b1e0c1eb91cd15ce4c8e3818b3ca55b42541324783967a2af459f83b70f064c8c57c8a0906824ab2991c36326431c0c5734783876e059c1df83f307ae0f64186caf915a61a34380867104960c343c18817232a04843504cc7878a331a976c3b319510a16976828510714c7e10c8b68a3b347641f9531d9dce2bc472952f98ce24be298dc67118514c66319869ea62f038c0f44f4b887201ea2bec3ad0e210a161d98f81050a15f47a5502b8c9240aa98ac6cb0ded4c4e275840709f94c460a391fca5f31aec3864fc19f82197c97c52cda07a2fdc5b58673181540f6966866f20794b369668b68a61f188c33e530d803e0064086530b8da214fc37b53098d7a300a983c6b917414c162e786090d5e1a4c39742cf859e0cda512c58314494c0e00e800f01d54c0600e80ea850b0b1414252ff885a11d2979c3b319050e061c082c325e54bf601e80eaa5f719bc86452f98bda1a6297bc2cd06710a1638086cf05094bd623c829d099148ce1ef9232a523052435e82e2970718fc3044b7589d613fa154d29116ea0f4c5c140a78552029a979c33704560a2a16ac38105aa0982978c61d044d4bbe1498dbca5db3ec457342918d1a3baa146c29106fa0a32394c6190e514bae7df8e76a5d3186432885f90d854b9e3a486a29b7f090c6df52e5a3c24524397405f809e017a971d2e3170e0d445d652e386860d1c5c74c07801e005c04d4bc1808e011417d4bb9980e2ee45e04c078d9e1b4460352e18752099a96fc00b02bd4b7600a800b01d94b6e010801301d1416601e9058a5b30f0c96a52d7a576010417d52d582b2182c8d952cfa59e3f5a956d2ad1659125e24b8e57232114a634b8528a213186488452d38bf21942942d28505594b46036809ea59f156435c8e00a59b19d45fa45158ae61452808c25501a24042965c61d0c320c02964c4df0d494b1e33892a8a58b187c33f47a18f4220ca961c64b0dcd46d612a91b4a5830edc338881f257f425438652bd8b9a1cba95dc2fb2556089234ac6230cfd1a4634886950c114ae630b8651256f17dc33f4e6d8e0e39b295ac045008e0c02053c0af014d144e73f8512a56713c42cf52b18b861b4c5f0854109d605ac8c352af9f7e391a305d2ab0c160bea94fd191212a4a7a956c6cf22b54aae17d862705fd4aa61db8267254f425410d5199987e4662952c2fd0746085c1248262a5470bf43119050a5430edc7eb529f817a19d4132529d8b5a1c2a94dc557080e4a6627e857f09254a5e01f815ea52b188c7e0430d87aa1e3c186428587a23e043cd828500a531ee024908e987f0edc61f909518f54a4e91682a6a5230f441ea8bc0a51f0f545a0528da4de43d419c528b8f120982944c5790e82140292ec63b24b94a1e3eb87e9093215fc28050c989b20f5434690c8a50b1d94266528384ea0bea857c179215d4a061ae8361146949fe36786f691770f4445d527d802600940af527b869a0d8451552798c8e1a62396c5cf0e5a1cac34786aea20b18f488286e2a4ef10bc1535275a0721822939c47924b549c634b82ac97731b345dc526f858e0cd2936c4d9093149ae1e0815d01c2079a934c8391f022f82933c03d0135499681a870aa4ab0f0492a526388f21332930c0690305497e814865124bb18f4397525b885a49662e584c2a4af185c30c8d80a4ab087c30c82fca4a7192c03882368e531944814863d0e51274603389d1013d48a63449228a4a3137c351524f89ea167a926c6891635391e1ea8e7685db0bb41d14d3b9d2634ec1218e46a4970f0410e815d05f506260348188a4930f6c1f95247a2924784394524580d643d2921c7a710612de65bc822d176549062e18c469f5315047d4523da29248f23afc0750ebd48fe2dd87a2a47b381c8e582a686231b3c38c428985120e04188523b859204d417d4b8197022efa91cc3ad0e1d48ce36f872e91771b3c45d4285850a1c6263fc3c118fe0bea914c6cb0e5d11fe23f868f0cd5489e216846ea44b1bd490fc6cb06352e061168b80a43710b41534435886a14ca0a7c4d3029b101c24b4003829e000c0a65215842a4072909c4911d71482e384825307450c36186828aa403019c04f51bf8ce2092c1314cc781ce331a8d6c5cf0e590a161c08285062546663ac8bce8997042c26551978aca073a8c9c73d0e4d463e10e815b0601456e35c855922b5452e8e5914aa2d71e243b551539fa60bf28a2d079001641da891c6c105f9446603a82369f9b1b0417f46779f9a19da886c15502ba009a294c1d50b9e11e42dd8529098543f61e68ad2a1f31184262439d86922be212bc39707120e7412b50bb872e0e2417e50ab82a6009a82dc5ad0e21414617e82ff0096089281ec67116c540e623f866aa03b0b24013501b8d724662663c5bb03dd1abe36e8cc68a531c14805859f0c921abc29486e69f3707ac7cd81ec84af3ee412b83a2a0130f2c57c4327864e1cba7f8c047211d3e6e02280ec9eb707b40f5804520ed39b616583a29b6317c42f686e69b0331fc1814cf787463ee4129860899eb10049004ceb813611c2103c3c105d2081a673c6af0c11336e2e7872699a701ac1194cd187020a2a667c0af04b5))))) (q (q (q (ReplayFast.packedGroup 6 0x340e6818dc0a36b0884111800b0bda43c2343c1d50d0d41660959058821304248da4c15875e30528ffc5cb23fd45d62e19174a24b0ebc89251c380ee470a8f7c3cf23dd4f662f98654a7af0ff41ff8470a7ab220c0fa8872a7a714949dc53d185fa0c7417d5367876e1c3a5ffc4c9090203c25f4caef17c22c3a5f2d367115d036606c8fb68a87150c5f4853b17c9150e2a1854f17fd4f3e10e9354a79b005400580f0a7971544533411582a604529e4c8b303f6220a9e3ca7107522032447c88f0d7222629e2c5c10b7e2cea9e1c5c1132d4f0603a9086a77f16442cd84c8a77b172c29753bb870642ea9dcc07708754ede00a800b01d14ed659c853b166149d610a9274a7674b740f65275872e0b2c93a53b18ece14b2335c23f1d39096612c866aa75f013c20d53ada72635729d5c5ed08754ea61c7838505f94e9e0ac81d0a74b007400780eca74704e40af53a18b22166c261539f8b9633d29cecdf303ba36729cdc34d1d950be61e0827505f14e662058275095d0396072804f095d4e5e833921085f30be40f35395a21a07aa9c9cf0108863c8a9c8c6250d5904562788114a71f13cc7e650cb9bae1064734862506011a1630f90cb0d094e3630c861d05f905760ae841a9b030c6417e404f809e36029c5c5d102ce255c9c4c1f512d94e1e2a2855116554e163a386faa70716942d18924a703255c2a9898c82bb0f0c0ae804903cd493e164924ea44317c4910524f87360b2c927537fa1f606329bec3c3242a0bfc17e820f22194dee2dd84aaa6f302ec52c537781b2009a9bac2c707be0cd29b9c6230eb904561648114a42f17b490b5371a64607ec2a28a68a6df169c2d485a51531452e038914aa6db169c2d289d6a6c701c49b191caa6d70034005810c99ef0f0467b536982ea07229b3c1fb10fd4d962d385a90b462a82909d2131d99452e2e7914b26c743d49b0c3df0e5d30ce6198032a6bf2c0c0fd8a64a6bb0e0c17e41ab835627fc0fa8a60835708040d5522fa45e21fa9adc3c123f542ae01f90ab01414d6601f8302a6670d74999535787be1b64167535582b6014253bc3ab07520eb453b53538aba29129a8c9c50d72272286bc06d0082027a751c0bd01722992522c5451489390e02092009a6f1c1416390d69a5f34bc721823d048634da721ce8b047e34fa697ce4d1c8609046974e719ce2357411f8ea2a69f18943604d81878201240268d80a69b10ec2fc84f4a697054c0ad84caa6930b240a9813ea68f01bc038926ea68b48244c381fb12d94d0e2d39238a03b3ee480e83a2a6830e3c397533f8bf217b43605123841e0854891533d8aba1544502533b8d5a47e299cc5511661184e06e8612a247181c2fa9122a66f1ae433a92a8a66b10ec2615333869a2bba998c8c311424644471512f87a244ba994c5a70b4a168c5f753258aaa2caa991c545160d4c362a88b1ea613174483289570402261a983c2ff0d523f32522c55114893f369558fcc9f930edc8ad47579f921d5a923c017001605928d2c4d10d4920361e7880d1ced1b1e30285f30d8d43561e78b409bbb36340ee8ddc9f2f2af43818b3e8a2b14543da47298e522b9a631cf97109d1ca607d8729056a2642394cb3d18c60efc394919d0fbe435410c8abc8e5303ec39450d5a59a1a0c740428b84960a2a631cc6315cd420e34683b523493a8631a8af1213612ba631cb79056a2cf46318aa70e0629d2631cb79056a0acc59e8abd15a62cfc10c824b18c52e0633980bf04c92de607d89908e53278c4da870313390c4e814863b21050a166238fbf190503ee07d8285021e3f6c15f40fb86260a141df83db01f60fcc59f8363165a1ae45c082af248e2de475987291d592e06992828496f32be41168ad28fbf426c67781e686570cac14c479f8ce21f7a07dc28507b63f6c3cf92470e0a0c4c1df85cf0e56043c15d8f7d01f61b1459e924d16f22e045fb84d91d412de67598f790cde2de207dc1d521aa09bc0f380fb07451e7e14285cf0626399c3448fdb021e0aec3cf83671efa2b9c83a8b3f16460ecc889524da49a4c245d2524d8d764c1a60bc3ad19511e7e1428313077e4922102d30d040a1822114cc170452188c255478181c2055c0f3432d865a4ca2189c2a926460a141ed83bd07e60abc1a08ad302ce1de48e68af915ce0b141e8822d249a1e043cf83130d961b4439585cd16691e063c08791048e045c146524da49a0a120c4cc0703114cbe020809a9b7f007400b810c99cf3eb4673859e840b0814010810c9a0736fc681532d897e11b2995c2f5050147ae2e691eaa65304ec9935323a6460aa2993c6b105a14c8e0b3828507b647345738b3f26462af2992c10f1fb60aea142c28516813c4e1d885af1e253346116834d19a244ba990c23319a601d40e4430d83a629aa142cb3f167a0a1418682a91efa4c841d68ca916454c861428b08a63b0d5c5c75317880e3bfa186c285061946362dd8157262d0c3608782c085532c240fb8a6a85233e648134285967e0a4418682af167a463415482851efa2b4c591868d09b216c433790c922261a840898377051d0a161a0816715a62be41b48ae7050a29aa8c6c36706c62b4c0b3868d1efa2c8c88983b315cd2a167bb86fa85230c3459e83bd07e60f5c1578ad315f20d3411682910f074524749430d967a1e0c1868369167e) (ReplayFast.packedGroup 6 0xfca65dc34907cd32e62d786bd1f5532d620083fd0b7603742564caf8da23a420f7c5bb01ba07ba656d1410df930de1dd8c36994702642384ca18b76479264ec6b918f9323e1a6822d1d2131f61d6916098e70ecc7d7910a989702640e849058d72241261bc2c706c60bfa60ec2c706c60f5c19a4bef916607cc439485d89c2217249fc5670185241635d8904924b0c0c0e282fc924302649d3490b8e3623de80685d691df3e0c998416f82de204e2fd85f30ca11f8608981171a011f1e682811d1af11eee0ea85b904191dc63b8892d0cea23da3b8c66f0ce223ba0b7c44107fe0ff40b746a78b8a14ba220c6a70882138c3b844418d4e112c220843d0bf617cc1ff86551e311dc61ff83fd0eb73bbc2228ef88d6f4f5446b46a7887a17ec2f983ff0d4e195479146a7887a17ec2f9865507fa3cd421f8f008cef4e4c224844f1ddd10462208d4a807700ec208465b927e1af448546338be61814360462f8b6e4842313c5c719e913de2e3859e89c710f42fd93d8896b16d48aa8884894f1ae49f144098bb617647d642f38d722492106c7050b923eb20b7c46d0185015e02b816e823f0edc33885a70e21031e2a49324810319244034037806e4fd418c4037810200dc91680790c5d00de1068081280200dc33b875b194e3214018860f0916408c3dd87e1018e0904649870509c6174467283f10e71031e0409401006e19dc0638119023e312c9fc8c3c841b0204a0084b48103129c65a8037094e327401886770eb618746508cb90c1e122c81187bb1026083412e8081205232ea040c69b010108362538c9d0cee328465c848b006e00c43ad860f20461edc30e83f50e121c1c1078ced00ba004c3048641041a31f465e824105e6323a01bc409094e500460e877104ba327430e8677018e1d6c384859b0b221c141078ca318d632e461b860f091600dc3dd881309ee1a6c9fb8cba89ef1c243838081197618ec49686088813129c65a8409096b031c6518cd488130ffc33b80c70eb61c24383820f0812309c6538cd909161914304862719ba12d466584f7199616442c485df0baa2fb2317cfa10c5b0a6c9df44b588c2030a204cc27008219dc34d865b0eb6329c307848b08120894635825d096a30f2204c06d00820ffc1cf839b0b2e083c313840908c242e486b8027025644e2204ccdd0cee329c245860f07ea196c063875b199613dc20489210f6e18b439f86330c5e1bc46428ce10f8e324a316c4f70d6e2fba106c62d0c7618f43208cbb197e31f432d86a7041a1cfa61ac06918e519de2538caf2802331225ac677006d129e84084b5210230d40638ca319aa183c3ad8c1b190a3f549fc8c3d094e00da650c0c7194530d60638709194e187461a867d195530d66538ca108461c242cd85910e0a30d434d8cad27ef18ec34c930f8546131261acc352103108c9d04c35994e187465080c70e121c1c107863b0c12420461a848f12594206653861d18d53f56211859b2101328e384930e806f00dc9fb4c21980e058a60dc7090e0a0a7493c4b85846e0cda3adc43d19461d6c6eb8b851836111c2218ca09837308421f8c1a970b328c21e875b1bae2e1460e8c9d089a32ba3adc43d0816031e2cd8589095a00b42554003823a07740d180c700063f543ad51778e0a1cca660c16727162642651cca300ce16445c2859b0989328e0208b85087a028466083fd0be617ec113843d071a0e6c6519403216242fe65a8ca7087e3312660c43d008202841c6839b22ee330485f805ea2ef10f4020809f280a00740508b85071a0e6c1078ca302e6071c8bb91690c1608828bbc041087a166c1cf809f22ee5016020843d0736165c10780272172330621e8b850cae332c6628cb1888a32d2651cca3280a32c421f8cc0a80b112c2208cae994732746508445194542e685c8173027d42fe85f9402a7eb166c2c4802f1bb212c25c2d401170a4fd4653540382e6071c17f53ff8226262a5c2d40127fe309c02094030c46189c66e8cd5087a01b405084050b360e341ca858907363314255844b0916332c85c8173038e20d462d833918aa4aac6498ce106160b6c5c25403a8024ffc613843d00da010486b83ff073e166c1cd8597041e0894662844b199642e40b9813f004e45a48bb5401841e18745c153ff889a33129fec7070e0a4fee32586e097071c2438383ff17054fe6023827520ef049c83b502b87fe40aa9fbc49120454fd621e840aa7e74d1415489908c1b06ac5048b0903e629aa204c60d09ee122c20449e5a7e6279433a89d4a7e719cc33889d6a0430efc0f344118c2a10423b1c069007e1d8a69dc39907260cd2699cd3b048208f46994e0585ae0b647024dd984ea18d2215d02108550b7616e8dd8a7e303ec4f153ef8076082a345c7b70d161cfa98fd31f17454fb60fc8a6ca7d34fa47bc5091a48e4752722d3b7212134e651f8a19017e27ca3bbc7771a62350411e8d388eef1ddc12182411c891dde727823f1d1910463bb8410a7d73b9c740823d1d614b7e00b92dea7d33d7427b8f14a7cf0eec9d483f2a7cb16e40f753e38b6a175c7e58e5ca7c30d3437e53df905648e2244c5510d7216c437f84eb0b7e46843ff88010e823e0c27e870f0e160de424487f6a7bb086400047f58fea20c29edc35310191e96380824b0f4a311a89dd10b0d7e44ea038c0712001)) (q (ReplayFast.packedGroup 6 0x101422590bf199620d40e18ce106720bec62a830b05ae2b6a3e1c42515791dd63e183f10d8d18b6316922c885710ac3ba47c38cae33923ddc39507360cdc03a8338813b00fc03481b501391e962f686e08a5311e42e38697201614a48dd84c30dba1b7c085843a8dab11e4258c4b10daa3f823b8c3db25791c8e1cb838905f5138e2718abc8d8f1c1439a46b7801203349bb465b801203547e74605989e34240c88d1a8c03003c85342cf8d520b3a2fdc5fb0c02366c2458d928c03123c2488ef68bf73cdc6d1848d1e0517ce9af8b2289c729640fd8ab2884b29640fa89f684770e9c8b7400984760022010c4071df9004e36691ee8013004c00488d08027235c2128013196a230c46480210912238a009c0131165109611d8013172d10063f487d487ff1ae42d69174801300249cf42f389b623dc62342058e6a4282009c013056a08ec46b801305e6138c7be9383077a08142c18f9503d605041ff85cd08490ffe10285831f2a08ec36385fb0be6196c39986511ee1081600982af0c0217cc00485fb07fe10043028205099916f61eb85bc8c670d8c7fc462f8b82311a313c8f722fd16f61b1807e89c708ec8aa44b39ad208fc75644418a7623da214c36923f110261ea87a487fb1ed42a2910e85a3443c08f401385a210247d7800907fa004c1ff844125b610a2220c2d1081208ec46b80130b760efc7ca81eb119205042d180090802496c212c8ab11c5102611d88d7201a004c11d88d7233a4f52168c01300120ffc9cb8013081219b411d80c30052110400982d109523eb42e58568881300241ff83fd0851004e11d8013080200241ff84c30b96336406144038ce63192179c23b10c9004e00483ff0802130c92d82a70b9e004c08388a511d2234495793308043230c26a88dc80270ffc004906700260084076823b11ae3f147ea42d180120ffc9d0423b8012189a106c0df0959079622680c2832f3efc8c8416f8b5a13ac0a3913a804b12346d3401b8b0614da004c02509c605bc004801b0c5e1eec38285f30c0a065c20481e511ba083444588990cde1b044478f78841b1eec93e862f11c623244618873028a19bc70141e5803618bc2b380c311ba134446141978f7617ec2f983ff07fa162c05188830ace193c032c4250185006e30085f30cda19f42db80290419002627188d7004a1c142fd85f307fe0ff40048723003632fc42e892d139a030a004c8d70c0217cc00d80090cfe341433e401b91ae00942fd85f307fe0ff443286b711ba136c3288ca30185002601284e30e0a17ec2f9840107fa07549bd863310ba24b42e7869701863eb400482b517de408a004c40107fa4dec0ea86010bf60ffc00d8021032e096c78a8f331ef2196c1e18d3704763ac403287c31fa2002470181e51b661234179402589c61c140b7853908020ff4409802505a2100c3b888d7172e22cc0ea881d1f5a16f445080dd0965228647185a711de175a40ec8e30c6616ec0cb8f790d7223223b8c5fb0be61eec2e488830ace193c2f185b7032e3cfa32dc9050cb5100e16880251026138c0b787230806176c39e44038e0a3eb40199211032d0b4640982d0804b204c30085f30cfe0092168c6010be619fa012c025102623742018f4c804b0b4427180250e622192168c4e30e62235c01293d50be617ec1ff83fd1b420b42201c8a10ce2238a168c4e30e621c8c38f816f0bf617cc1ff84030c9e15a429b81bd1af2030a0cbc771129a23f43398932804b204c30085f308020ff440e84e30f760efc1ed881302de0ffc0098403004233ac2b785690b9a009407681e70372071429b871f07e5009627181970b9a0efc0ea83db0e0a18041ff80250026100430280210566096c26283a305a241dc8d94ceb89c61eec6758faf02de17ec2f983ff07fa15ac2e689cd8ca211c41ff840113993ebe2fd85f317dd368604c8da099d705bc4098013004203b41df85fb0be60ffc1fe865119d611c40e181e69027138c40982b51f5d368632884709027138c40987bb0e7a0ff477f8d050c0217cc3028faf01b61b0433e8da11e9e3d3424882f385e624ca5f7c0990ca24f5a409c81321720ad45cb4813a172138c0b782b50e0a17ec2f983ff07fa220c2b3864f01861094409488397de220a85ccfaf09c533ae2fd85f307fe006c00983fd19d5216606f8fe2903b19fc9bd44e391ba17ec300869907fe100485c885909c61a2446b88e909c2043c2e08fd507fa10042dd84ad016a4dec3368d0522c2228440c8785103a0df41b98266a2c310041fe937b0cda1a8242cc4e30bf6180434c885907fe10041fe81070fe6131425685c701ba235c15993c8a2ab403446b44e38bf6180434c83ff0802138c85cc5c7261d204e2048f4689c7204c27188d70bf6180434c90b910ba0acc46b83ff07fa030c651902289c7235c49684e321731ccc7a3492d89b6133c4965081a40a3c42675c65119d521864308c2491df23bc4004d0588020ff42dd80e7095922ce68288b290cb3f5446b485d90ba219426b892c9fab3f54441485d89aa2172819c3ad1905408e43982011165403643981ff10b122ae46888c9115614ec275913a9fab07e442c4faf8b9e0ffc00d8401004240cc2614d7987fe0ff49034d058406216267ad1a11f961d3a66cc5690881065e2e683ff080605f40cb4cbf83aa16ec7d64cbd86c6) (q (ReplayFast.packedGroup 6 0x180c2fa82af0cfe322c3f08032991717d430182af0cfe23fc1088fb918f21f8463a4c7987e231e2644c5670d5523fe1ec83db07ae0fac47f88e498f317f42fa865119c931de30185fd0422083c38a86990d1a31e47dc8c99191608f463b4c7998f2326c11e8c8c98eb31d464b823d191134361ab8e509a170d4c63e4d098426083c1e282809a0f1d949d8432f8d9a39dc2a68a8486530cbc19483a29a0b0b348ed44978cea125a67bc5a70d7620ac3da4ceb94de442c53348e38b76238a66bc5c119ad32e60a48cb88823112420840f38b1a03ca61ac03f186918ce1eb863299b318549f742578722095a117c679045d31d601b8c7498f300dc63c4cd187a233421c0c37b0701332e40493ae91af0f0c46b4cbf8732493a65dc277273132c61d792f898cb0a6c97a488f87be223a16ac37505a9081e01b82068b330edc8df40f38b3203ca5f2c3411a5d0aa690482a88e5b0f7c3964257873e095a4a8c2cd02ea42224a1c213042a1c141ed83a292770f841d149058ace179247fc6030bfa1a642fa86070dc6194447f86cf1ee523fe47f868d1ed9234e46981f910fd24062e08c64919b10b448248c58ac21aaa457ce6b0b3d22b601183eb0a6322bc42a820311a5008e1f583850426083c011828101b6328c43788ae804709f401186030bfa0a841f58019054e2894456812d17ca14c404c843b224e234a298c2a70022006430680a108c23eca1c9c1bb038e14c2011c6030bfa0a841f5839507260e140938213041e0a0401188ad8c0617d47be867c914f0d7440640238c0617d433e8be511a611e401186071fc6171c83983170986145c27a489d920221bc43f81fb11a521be437889d119a158c1f288df0b8a180c2fa80110c0e1cd446c85e111ba231436085e70cfa22fc33793e8913b21fc46f85b5113a0f241ef88ad069231f435c88c4913b21fc4668705113a236446f86030bfa17d43038215224e162c2db88c50d82232433e88bf0d72229c49d866f029237fa486c211042a1b7c0be833e913b236446f887f07560f9430185f50426085444e867f0ff219c442280330f660e8c1e3890d02fa32fa486ccb1197622b2466c86f11be24342e485fd0bea004400c8607119a250c2b386c1118a10ec3278fb701861ae47958f0d087e3d0a4a1c8d90c0617d430385df0d8223142db86b90a7e19f445f866f1eb1250626880c290df21bc43f490d921a181c2fe86e1042208544a0834106a60cdc1c29123114d250646f88e5119a1b3466288c4921b0d746658951128624343688cc51281332e1e78ccb19b133762b3843a99b339dc4664ccb90fe212c7c188df1f1e2312662c5ad0d7214fc9ef4cbf84220d949378385224532d62b085e499630f2c45649498b821c72494d1410df523e6338913291e724a447c88f30cde23b2497c5fd0bea1942494c929129219cc49749298cea19c44944ca78ab63d5a651cbe511a5324e64981a7035e06c46844c93992634f40d28d10992706b40d18dda990b3214649819903463742649cc851a22064468f4c85834e06bc0ce8d0698e3210442287890f664b841be83e698b719d47bc4a7994f222ba62ac2191d0129e60fb887e93cb237c3f0c67111391f1e3f087c69277004401185b902c92426484893b1bd611346f0493b8886111c6f149099a1a342c21f8d0e920724ec481890892771aec49d45298a52159c83949a182ca072249dc6bd1275240e35c89028db71b6c5a946ed817a02ec53c46eb8dda3b4c3758ee28ddb1bb43778f58933f01bc03b87f2933727944cd899f0cde2682253c551094d313e00a800b01d530f62e5842d0d91309e163836505fd2fbe2d5929a97530e9c9ed4b9d8d7a45d25cdd10b1f9646823fbc4870fed2e5e3288d2e972b1af428046d78db61b5c3044b87885a4ef25acc5c90e620f6c3954b57880e124a5a9c5cd0e4d273635d835327bd256e2dc91bc8d1f1a4c3478608929b215446c88bf1952237a499c30f21dd24b604b8091004d24167ec90a291fb02a4022800891df18d49b984ae91d3197c322860891c7105407184ac91bb16dc2f146e782ea05e435b44b98dce34dc3704009801212e246bc00927292346004937c9193002467b48c3801249d2459c009242922ae004934a914b002480e48a1801242aa44cc0092219223e00493048d230024348472d80121cb2265c0090995095e00482568d5f0024357488b8012256a441c00922d121ce004917890cb002482e460980121822013c009004d015e018844300ad217639980fa903b06e47fb4813a5d61d3a3bac4eb0c5b16b489d431da1ea0ce4119430b86160c745a9866f16ad0c7633a867117350c2e5ce8b590ce62ea216bc65705ad0c2659383b7156d0b5e01b8c710eea324c16b8243184d0b5e3ba82d7061240bc856862d008642fc0614309806e31c4649823d19090b5e3ba8cc5006e31c4649838d0b220e542c4839b061606d40de82fb18aa07ac66585df05ae17545ca8a81196207741758c3d19c24164642833706122e1a185c59101861dd4662803718e2324c1c685890736204c653830b1996177c0e685d5063a0bf466e82d915cd0c2e3ba85910186204c6538043006e31c4649859b071a0e6c0e182fb18aa0b5c18584c502524802185cc5b19260e541cd883519c20ce41858ada9027316c662803718e2324c1c683950736) (ReplayFast.packedGroup 6 0x8462e2821109691f561fc83f50b6212543ea87cf06f2030c1fb894308a5253e3eb80b509292256398894e896b12d444a894b06f224e461488e8896b220483983791182030c25a88e099171cd45004c7980923e3263bce6908f64f9263ac6bf206d25364a688c706f230ce2aa80c29853155448d445587ea0fdc0428454929b25344634b978836106400593aa9707134426c885a93cb0de448e84d107ea0fe424984950ce602d43b688fa9287155446345058f4e208225ac66f07ea0fe426884b486f30de41f28505125a239c46789430a7e231a496c56111cb1cd42f245058b92236c1bc83f507f60fe447088c70b5a23943a786b90a7214fc2ac883f108245cc467892d0fd21f5c46085050cde077424d494d91ca23824a1c3cf0a270fec1fb86cd1cee170c289492f858e0d94622492d910247cc43848a98b0a2e1a1bcc92d11c216d4458837910ae0fd41fd88c70d723e3c474883f0a7215643f488710a0a02640a0814903a20da4454492d91c222c41bc83f507f2215c44085b9227a3f148ce889f016a23042d891910cea21043eb849a86f30de4458892d014616e4440492d8e6217942b381f110e1244e2da83f507f61ae427e49118e8213fa1bcc37911c116060f8887c86f316041bc48e98b6a0fd41fd8f8f0d7240da2c0c5b507ea0fec4638f8f0d7220fc3f484fd0a7241cc46088e911b50de6473858106fe0de448788391f0224422c0c8810b7223144678581118d244644085b9118a39dc467490f9fae231a474c3f507f2136447445818b8616b429f8580921b10b47bf925a9207496c38f90a291fb1b7c29948f3813204b244dc66f1109221e4438731113523a633784b491cb0fd41fd86b90b5a40dc3a748d98e6217922f0c7310bc1235e35c85ad09f916061fa83fb07f21bfc35c8f750b0115ce1dd90528a07140c2b9850691933b8445fcd6904823ab2221cf1108863cba456cceb14b911a60218469202522ae022930102bd22861d483e6913b169c7f3917e91330954059488f911e34f411f8e4a911f08f41208d2c911739041218e889107012c97848738b5a0d0c8ae486f871e3ef23a9c5c70ea5201e09292668023004447e472d802224b2373c0110dcd1b5e00888e88d1f004434746c780221b5a32dc0110cb51ade00886b681030044040400980220022361c01117051abe00888d68d230044455465f80222282304c0111131181e008902a8c07004444745fd80221a422fac0110e59132e00884ca8a63004435744e580221392260c01111050fb6008887285eb0044445425f8022201a10ac0110c11009e00880268427004432f86430982339a108c5b90bbd083e1f188a480470f0c309401fa1023d1a00cc0dd247d00461f686030bea084412f80110256006400f82b507de0fac33f88ad0f4623cc0198c751f71007e1f68011025604a400f859321de0bd410789e5246e30cc45f401f84be004400c801f07da004409482b911ca1cd412f401f8e6a0fb40118215025217f42fa86070e0a2364464889d0e7a21bc32886c32222244a00cc3ed002204ac094825f0bfa17d4303821507e2007c38288e512060ae410788c907da04a4472890307e217f400c873d0f820dac04c81c7121a10ec3f3420f8426083c1c5932a803f42f412f401184be0fb4008801f121e0fc436381070a6244f415c490f8bfa17d4108820f172d236638288e51206236415c453187da041c4818531077e22b47e245318a620ae200fc25f0022007c1f685fd0bea181c10a86c7020e240c4a187051f720fbc15c88c904f622742fa8607125e1b0c651886f048a2444489890f0cde1aec7b249438bfa17d4108820f0ca242f4697490387da0fac48146c784be00444a142a186e234ba00fc211041e24bc4f7401187da08440088215041e007c093892f13de34bc1f8894d194648bc2e382a1185203c436390e29853171c2fe801920e61b242b18cdc85430fb409386030bfa004400f802305420a7c078494d87e20fb409380db0572239439a490380460ae212fc3ed0bfa17d4108820f04be04ac481425f8bfa17d4108820f04be240a4a1c12d07d9097e4a683ed04be0ad40948f7d1285253630185f50cfa253253ccd331d26394c11f8d44929b097c1078d090bfa17d4108890307da097c15a8129128717f400c8ca3245e42842f280990fe6158c21d425f87da17f42fa8943025204ac328894d04be279430185f50b0619fc3d1425f8c0617d4340825e93cb17d436489e50a6a12ba4f2c6030bea19fa4a6c20f125e39ea4a1c5fd0bea084410789038ca212ca12fcf471b5a097c7b448ed9d4a39cc11f8d5e84bf097c24788ec91ff0edc8c88675202912ce2598e7a91cb084410983e124e1237e3388f8691b307541e28fb8915b16242c58fb890ff169c887910a90ab0d7464e47e1878234da1f6c8d907da237a298c3c503aa1ce438288ad1f710fb63f0885507da0eb40fb887f1efa25321f6c3ed10aa29e41f687e110aa3df4487866f09b214c42fa86031efa19f484691e90d8a240c7a448d3907e21143ca87b32311228e1a983ad1852407c1bd8fec8fc30b041f6c5f50c061f841de867f07de0fb4108820f13ca4faa3f0c7e111fe234c7dc89431146239463c8c7691a700a43f081d511fe215433788bf19160fc450088d29917228c0ea83f318ee239439888d28fc3)))) (q (q (ReplayFast.packedGroup 6 0x98459a491f8ff2243684a881e920f19bc8994261931e07e4534898f11c6241c5688abb16560edc1258fd7121a21047e387590f1202d41308ae492171b2c29c890a923b038c7e34907931e3df459084d71efa241a480c4d70cde240248dc7d9234124667df910a922f1c1423c831b0b9e46ac2cf4907920e2cda48ac3570df9244e7c78b2a922309ac13983a290f721ec59d490f97e61b3c5d8490d95a22c848ee8aba920f2cd45908b2b11f7169c47ac66f10ed23c60ac81cc91d7055c070902091d30d3c70a48e391c62ce2473c0a51a5d238e503803903fa263a470c413216d236e3838ffa91af04fc013485b879e2cea39fc85b1f6d02ee05d873e91830f345684039940e00e44604847908e061246acad1166e2cec58a868d24a1232e12291631fc523064c781f114d121f6337926c8d170b5c17743778e622802147c68d0cde136441b86a106ee0dcc1474039960e21f44608039131d09361db8cc880733df47b381410f9202d48d48b3b166e2aec46a80bb0ce20edc465848520e614e459585ad0d723f5c9608839107e21041be824d1f021fa43c485010a0609942bc84ed0c2a00e4345871c91ab19c41db84df0d4a20647c18fd71655233e23c88c78d12128a460c87d1ece05043e480b50b72263c59b8b210b62136433786ab0a722cac35c870b107e4a1c42048b996762cdc5908ad1116316c497d489f88f639a47dd4897a4ca140244ac57909fd22460a38df6911b0b14897488989ae15d2443c55d11030d6467b44b99cda12e243ecb35131e07fc503487b8d9e2bda43cc5590d7238047c7403b9d16497432886170c32186c30e8e8d1d1e3a1c71e866f0d761ae401d48778d7244ca43ac6bb1a1521c68db8357237121b61a98c7290d3404401348678b7a4f0431948638ff23e6445042918522320a130c21904c1217e7eb8fbf22fd216e00784f490af051c5ca47d5877a34dc1b18531043e42ea3e6cf8319611cae3988fda8b6702d413242898f361e3c1e5822d0511160661e82d688a70f7c1fdc6df08010fe631284188177238405d845303f622c41fc88db0ba607e442b82b5113e1d143fc43f98b0202ec22985a903a60fec1fc8743108623841dc890e8b031bfc470453d87be1b643974513817e465225ac4d92265107e39e80fa8803173c20f40bb8176100446a449b8b76075423c85cb187a238c2cf8101020a13c401340e381a2038c013440188021544463449582b204548d9865b02f602340e544558e361c7436586891219114e05d88d488032204470840111b6231c46b86b90fd220fc08f9025113e19bc7be88c0883f1cf439544018176251c05d84010b5a24da200c0bb126e02ec46b86b90fd220fc9b3870b11e219bc7be892687ef0a448c843f582ea05e432d43798d9a100218ac06d1fdd08461168314817721c405d837904220fd424a894511220fdc8a8856c87ef0fd41088455017625144ad889087eb231c05d8379092a24642aa8495042202ec4a2841f118e16bc1fa83fb12220fda20fc871118e02ec0a2814910f6478c48343f7892a02ec1bc8919083e0fd41fb87cd08a512561bc88b9118e14f420f88e1092a235a22ac8710e62239c108c2110176233a108c8c711c216b4108441f918e107c2d688e0883f21c446380bb129a0de420f873108aa251448f889512a614f426f84d111ae1ae443489350fd2467441f8e5d110d115605d88cf118e084629f821106fe144a20fc379117242842db88c109a2236a200c3590ded084638083fb07ee0fe42e186cd083d02ee46380bb042214e447488e08177220443880bb0802467446040bb8176215a200c40101760de422a8b8310c511562008871042214e41bc88810b721f24852913d016a050422a891709a224e222ac3f507f60fe42d584ff0fd61fa43eb883f0936115433789e488ab252c8c888f48803084429c837908aa10044468889112e12563f587d10969100605d8871042214e41fa83fb07f216e43e490a5016a05042c0885f0b56125420084fe8b0321c43e480b506f212141df8c7707ea44f43418efb11b61f5433988fa896b0fd41fb845288ab084429c837907ea0fdc22a87eb0fa212d42c084531229160643880bb042214e41bc83f507ee4674229885a896b11543f587d1042214e41bc83f507ee114c4444455842214e422a88971119115605d887108aa248c8ce885e88ab21c42dc90a5028202ec108853907ea0fec27f85ad1262467443340bb8422158c29c84b50b0221d405d892310ee11543e6874111ae24c205dc8750b0221c410885630a720fd41fc886d10f211543e687d3017622343e480b5092a16c449e40bb87ea0fe405d85b3092921b643882110a720fd41fd85ab10da1fac27f81411ece225c489887c90db21d42c088710422158c29c83f507f21f443eb8455092a02d405d87c910d921d62c084b510e208442b1853906f20fd41fc891510ea245c2d5891d03e2235c44487eb129e1f222c0c4b5021e0de42c089151706246a2c0c4d309be24aa25ac8c7042214e425a88e9096a08442b1858090fb16bc10885630a720fd41fd84ff028a21f244bc89711af0fd41fd88d6896b220447088710b6e42940a08f7d0422158c29c83f507f616b427f87eb0fd21f4441f8943096a0de495088ea92870de495088f509be23aa438c94d116112d6438855f08a9) (ReplayFast.packedGroup 6 0x22344c085d1065a4fcc3c185cd07b633044b6899304ba254c4c18b83130a0d34116803b0ee345248f0877092a73ec435d8357107e21043a3874915ee175437e4783911a0cb44ca89970ba24fcc6608993077a1ccc1578779130226144a9868d069a08b41b487831dd52c064258f831f1e2632446c5d1065a4fcc15781f9065a29bc0fc832d14b617449f98cc114da138412e8b0114ba0da444683db0b9a2c745328b5317071b7c0be85bc96a729b452d8a5f045a0d3401d91cb2292381c9314b1d8b4e13843379133162b1ae4533488d94da29c4317868d11192c062d387b5107220fc4208f810e8e1d243178a7115ef1aec1ab86a30dea1a243658770952b12644b14a73941a279650284998aa21262196c32d078a3df44a5c98b132626342a8894a865b0cb41578203078a3df44adcb0b160a2c0c2a884991619254e4c1889d1309253e3a78994929b133c80c490b82ee009a196c32d12163df44c583c513264cf44c6894b932a126626a85a50d7219bc812883f1082210c3f487d70fb2175c2bd857909322c74628494789aa264a49cc55d11ed1ace359898c9217242c1e288eb12723e540ac8369022a46cc2c28583019e009c0bd81c900d601b460e8537260e0e3c16591cd20d6419a49cc32d127125161ab8dcc92871af48bf86cf068a3e2249cc98d13061af47be898b26da26544c984d5120d23ee0bb815103990cb64858f7d03fe0cb449c8a03140a28342e884d711f641d249cd26b02b20da408a91b3019e115401380c302f613740e4806b04ea195c43ec0011d3a08f4765432d83fe242c1968a0d1efa07fc50189fb140a16943da88430fb221043eb84d70ba215448d0857b0af218b40a09075204202d443e488da5ce213a22ac56512710cb64858f7d08aa17341968ad7164e2bac5988b4306ae154435e84d70dfa209c417879b0e921a8c34492330ee22bf4365888c865b3df41968ae1163e442c35f855111eb0d5c700432d865a2cbc9768ae2865b135c7be9329065a23d4574432d92163df499484550e0a0f6c26b910b10861f6441f87e90d7e23ac1e281d50aa246842bc862d09fa050420390a5018616142b2842d21464ef4196817b02ee24f643283a288ab3df4994845515ae2c9c5a38b310aa2135c2e085d70ffe3e043178b4288ab3df422a8b2915c22c7c2e0855110fe138459244558d8a3df499484d7127a170422a8acf17362b1249ec4d715da2ccc2a886bd0f6a21fc41f85790fd213f420380c30aca3ce222ac901165e240422a8ae89273009c39691f092174c247be890b26da1e0449c8f95022a46cc2c285830b0e033c013817b130e26344c08995079a154435c923910723e0449e84390a6e1b2c36f8c5d27bd24f69e18997118e1c7249cc90b12723df49b6898313020f3443a89949273261c485cf7d04062c0c26b9309160a1e042e8890b1f2a04548d98585019e009c0bd8439277a1cf42b28b0102ba4c5a485c203161a080c56e930912162c3c2e68f7d1606135c58285d10766442c35f883f0e8e2c2c41b868924662bbc39e8b530aa20d1498a490b9efa080c58185a509ae2c1456483d512162b74586845587aa135c22a490b8b9617043c08f95022a46cc2c280cf004e05ec21c853712164ef222ac5c1221621fc41c85390a9e3e0422a80c2926f15e4316491b89c2246a49ac0170016058a498c03f184124ae63d90b692471554489c6bd0df9238e00b843a85ab1e1416a48d5859a438a070c0e1004d21b63a3922490af156442b46b38d7a051c628469598121b3c5dd44ab86621ac4961426187e23a0a03ccb3910da01e413088d50d6612ac59b8abb0e062b92305c5f11f3912ae471898f07760da434a84ab0d6a397441f88430e8e1d2c48981410c16248c163853927c22bda255c5b703b6263c95a80e908fa24ac2558dd905fa171c65f492b8cda00b44428301108605043a589128d2b1a5435a8f9f1cba210c3a58913028212bc31a89278c4a47ea491c1d125ae0b1c16489228d2b1a541224923839a0744034818c8d2b16dc336888510861d2c4898141060218d434a86610959244e1dc85b512260782359c86d055e1aca46ac079131e2cdc1dc89228d671acc03c886d04c2238c1bb88d4922702e455d48d5931e16dc64489131f0a235245cc56722e51ace03c886d04c2263c45c8b370d66136459048b9893a1a241dc8b2122262cda359c3b916762b448c08b2080f30984471886d11721acc53491e90f923d9c8c68f7d01a2426c0a880270b6e171c8398c8909961b240e281c30cae01e469746b3931e21b445c86b3152a2a8c1578a7311830edc65446b384c221b445c88e31ece05440ab83bf0f9216e40ea83d90b8e322416b82af01da095405683a30b3e1acc27a48b984c221b445c837714d2238c7b381510f9247a42db85c708f2322425182d721a2447a45cc26110da2304534826110da263c3e480b5117123068d48a6890db263c58381f7160e238c13088c1124e29a442d91e910d9249e4c78b0703ee249c2948a68924f2cdc1d6892399522c82460c8c1160e263c0fb8a689183238c13082bd23d2263c7be8923118221b6595886d15c9248e8f48bdb171a4bb45e6426184c22cd247cc6bb0d722e7a130c92307ca263c1308b2b0d72169c59b82af09c223e455d4923966a2c1c101898e8f030f143c04261960e)) (q (ReplayFast.packedGroup 6 0x2c2a628ca6d152b19bc53748bd875a0eac537457f8d2e15fa3dbc4ed03551976586857515650d561aa90988c2b13542a9457f820e486a2a9c6730d4913b615980ba868f170411cc4d50ae902ee2a989390aa6280c1a38a950aa62b3445e8b2526522c9c2ae82b5156e0c241258671023e20e441f884110861e3c3f487890e921f648ca8599016a40847e28141163e161c35c8c510a0615fc2bc84ed0c2a175c36b84db0472496c66e87b70d1203d432e828d263202ea688ce010f692a562a98a0303ea29922a9c3470aa64e2c1df832d1d4a34444fb8a0d1af2477454a4d1183fe1e2e1df894a8aa70d1c2a989f903ea296c56b8ad5077e3902350c3b5017e19cc35045538aa60d1c3c583bf14e5268e12592a890af4694061478b941a27a4505871d89aa1a4e44d866f1f49154e1a385530e3a2d0c743869315fa1dc415a86831b423442350c4d50f4e1e2c8ca46938dbe17343448693168613542d28aeb056a2b04350881910421d043ec85d70af2215c598471d868e154c38e83bf13461dc46ed866f056a1a0c688849915e93446116834b1a21376e3b88afb069e08b415a8683157e19d4688ce8d07e23ac2145c3d10515268e36f85cd0d26173434485a5134613543378d1125ce21024d1cae9056a2afc1258e928e3b07d45378a6d09aa19bc15a8a591f4a46422a9c55313461c7456649a38aa62ca238ec5530e3a24e242fc3b710bd24e64c581ff14050a2e116828a8e3b0d1c2a98b250c5e212c7c18b25164e047c15a8ab68aa7154c56c85531d4a154c56a84d50b822b5c7478aad134615d22a9c71d0aa6295c52a834712720efc24c8a4a8aa7170438e8553065a27dc7568d798ba233ce83a899299e317443998f4c8e3b1c7449c8cf1068d1e9e2d287d90f4e466a678cb47168a0efc24c8b328e3b07fc2a9832d132626546bc897e8aa717042d28ddb16860f542e08701068e24e41df81d50ba21ccc2a982b50d062afc71e824b0cea0edc2ba883919e233cc2678f8100a6030c8bf871d05862bec34483d71d120e8a49cc939141e17042d28a0b1bb713546ed862e927307d449c4ead89aa100a49cc5a514da29c426a862f0b8224e26bcc4d50d1a35e2752c9f903fe260274ec1f514b53a262e5842d1d12486a749c21911fd3a3e15a8346934f135426b89a6981b19d46064e89814e3dec6674e878aba2832729c0bd26f1392e56b8e4189322b3a71ecb4323222afa539ca73141538560fa8a6c9bd70ee46f54e079bae110a349c3db0d25191e32391189bd70ecc52e4de183ea29ba50dc66f0ce6286a6d0c66f0ce62b02687c3db0dbe1734349cd0f06c601fc3499118934715744fc46ed8dda25f405f89a299eb0f544fc4a398aba156c51c4b1189aa135c4b346d7964a136c58843479bd61b5c1008a0285130d1c14446d7890a33d217bd0d10dad0bb617b82ec91e30da4478457387ae15ca0b7c54102dd31c62dc8c88900f11747f5459780ce201a079c59701e500ae1d48c70800700ac0014d33879a2b3267accf5099e030c6f5820119ea174c98481ab13f228346f083cd141e34cc344871d10963e0c3a78a049a6710b490d920320ce04043578c2d1b41233690d8d330c8623326ffc3cd15a92a661d683ab153137ae67a8b031bc713545854d3d8d722a222bec66f0af91a8633986a099eb34f410081ab140627e45068de1141e170467a8a049bc328342e8845313fa0d241fb89f7078a281424c8a0a9bb721446e8c7d9267a175a6d3c3a9204d36864fb89fb06a60fde1d683f69af30edc41b4d4596da2c2a69ec5d10c1a1cf45818b0d161619bc5b686831e992db61e284991609189e577855d0b82189a241cb6d0cde2dba12cc48304b11b5e84286d69a6b14b40be9104997b0f5c65e493da64e24f2699c42d21de10b42e5921b19ba19967ec86988a673f6433282a685bb10b416e44ef89de14ca696d08508410b762b28d0885b30b6416e4d1f8d7a2cc2688c7b5204a1ae45714d0f8dbe18ca47ec17d11f910ce219863d0a65342e2c190d2827f0e5c09f88648b9b17349194d0988ea11bc30d90289a0b0c649dd4ceb8556452a32cc5f10cb1339e817929289df13bc3714ce584a202ca332c66524f12d4e2e592330dbe2d4c3474cdd885a1fca651c17f1a09223e3da8b30830742a462793010305222e651888f1115332e02190688f2f17b43cb4cc983ae3f92520c5a70b4a29023afce072396452411991e10ebd331e94181e69947223c69a46998cca1a6264ecdbf26d6058a64dc4e109ae2dea28ec037077a09ac28e46db8d261b6a64cc46d008611d264bc3c11f4d323660484ca990f16146434c7b883218946654c77880a12ba62ec6df067530a68588f4e984312dc18f4c0983ae4aca5edc043009a072a5ddc479098625bc34745539416154c59741a1834225dc4b18143136524ee205916305011b56382824f1275039e66385bb01ce1b525d8c18102fe009a5cfd09317261ae45c541318b0a04c24a7c98d129e261a5cdc67b0cf20852280c6b90a012e56905867c85db00dc1764443888635a25c1c0cf12152d4e27790a2921705ec48540e1819e038258ec17b0a5e01b40e54af797a22f2c8858b8892a71544582488d8d7e2c7a3c1c6cf19a10cb62e8832d27e60abc4468995111a174419693f30f0633044b6899315ee0da44a9898295ef) (q (ReplayFast.packedGroup 6 0x18ee2e186cd0fe2459a1d2c0790f06166c31d90a10b4201e45078a05141a12741ed8b590d7219bc34486cb0e1620fc3f487471f5645ec1a083f3074a0eec88981a08c7701e44b387830c750a3e4b1828f14411e0e50285ab0a7e1b34506866f0d721c2c41f87470de518ee398896b14ae27d426c86928b3716e48508a0b0b721f247b385c713d627b43e480cf00f246a47b38141134601141df85b903aa0fac1f8826d055e166c357863b235207542b993470f761ba49df463b8d9a1b9431d80068d331a343c1459b8b8e058c64e813919924efc2cd86990c8a13124f6c5b90f923d9c2e3827d13d701141df81d50d063e6c9d280ab015a058c65f89eb1436282a4f5c3eb07e239b41d182ed05fa1b0430c8cd49347295452b8a4b0b6219bc35c92651f55259e838896691f332e48a18f30832f282c5018897056a065a31dc66f1419144e21690671189065e44b8a09032e1a0c1598a1b0c76283447c8c8310821e2428989f891f30ee41db89ea8c7716e43e488c508f6030c2688efb080e28120cbc897056a280c44b89a3141218ec50689a3140e282c4fb89e91b421fe405f83b7032e21041be878904cd18ee2dc86ab0ada1f242dc86ab0a7228347b3814101aa171c38a88f91e6604140478481056634b431d48f98b62284441f87950fd227b450a88f9236e289a4f6c5011409268e44b82b51412225c5018a43141a283c39885e50ada1cc42f285391fb632cc4d18a4913e2284c5108a1b11360ee48d149a396b21b2c39883db0d72268c35c8683230a3e3c1a0884307e61d2c1dd8f130d8a0c2c7bc49a393da16c44f989eb1436268a659c6831a72286c7a6848d1e2a11947b44a43a352290c5278a1d1ece05048d485b90d56295c29c85b1232220fc3f48a4b0a0313ac2804197832e39da508c5b123221ed45084813879e204a62bca251fde1fca60bc675232232cc4204b75879a21d244bca09112e315a519c56108d928c63a08cb8912f3e1c44b82051899257e86884f4912f2dd45188f8712be31342dc83c503d605043b680b51e6e28dc2d8866f112e030c519814f8b621ae40a78e570e15225e48186ab00f214e451984eb0d72225a5baca031f0e305c79b47e59cee1f945ba4c1792ae305c5064f8794163e1c4ff4903918a15842c28587120617927c3ca0d14060eb464188450f660ac47ba89f89b4f369c8ca4f7fa306255a62bca03141627fc5068a1b0b6215f462b89f713d202fc1ae802a98af28345048a1b13ee16e42d8857d10821d243c4883f0fd2469406188c5140e281435c8fab02823eec63780b518ae27ea289c9f70a2627a27bac35d204d3cde8458966840b16e410246658b562e7231dc1d5090210c4238863b0cc9369e9158da6851f16c4337828f022643223c1c84f0f2221343ce87829e670f0c63781550cb607b2640c6cb2261120626482a7090210c43044b758a7e2dd2081c1030d2e3202769c69f091e1a8a716c561244d378e77c8f35089e355a64dc4770c7e11ba3fac6b917951f0e3e1848709da2c842df8c9b15e62c9c58f86d1069e3ea43fa901a99ef1b4467b4c9b82d62bca440cc9b13491f0e24387c31102121c27685d106c624e459382b50aba15ac5928683156e0d843388ed29103121c2768b2115c222045934ccd816a252e338811f11a342548e943818d960e02440c16f163d1d36243874d16511f0e1008b028e9b121c1008b03090e24e45938b25056a2adc08f88391f0218bc1598acc8e871a3480b472397c205ac716465d8a8e2202171c74d05c513fe24684fe890f0804243455386c643ea243c1ff09da252c2438b070a8e16fc6f1865c890f13b42e887230b7e151c46887c30ad60eec2df85a50d063ccc2a984d51c7a2d0c597883f10861bfc33a84eb0d721fa466684870e85154e2d285d70aea20145a187490aa53cce5608e93957e126455c47c383ea17443e18a6f0aea135453648d189da1c8c2df854711a23a4c26a8eeb95d22d0c0b78b2e9d27151c2df85a50bae15d44008aeb0e823a4c59848d18b4a2b0455788d1157d3ab626a910e8e4727941df87229a8b05ac4c2494b929606ac6a28b0c92970ef415a894b2711234626a910f25e51c8e59b8b3909322caa135c26b0e451f561ef870507820b1c0ea83a304a2482c1b1924b0faa23442de80751ff13a4e35e93109d1f09545b64e89a0f64bdc0b14e2d8da6461a6e8d135100922063668880947715ac716478b97c21e2a4f2c1f514d11ede3688afe8f17391c56344ed8176280c10084ed01762c0a276c0bb09da24e2313c67317bd02ee3db93090f6e189c4f2878b0176174450589ff141a1cf41d691eb0d1220da4f2c6270f6e283c50689ff0b82169450584d50afa374442147b78c4e1edc4ab8a0d141607e44f247b78c4e283431380bb1476282c74489f70ce6135408f87b7017e27964f483bf13c91ede42187b70f4d3a2615880ba9d0f1354678c7a710421a9251dc62714761a0c5068a0b09aa19bc6784a3b855e02ea3c5c0bb099e13542bf8a3a8c4f189c0ff93090f164e2a720cabf1bb719d45a14b6d87ba414a51cc96d017e25fa313c2010c4d1ede2bf8a388c4f1edc27685a50176174458584d50c4e203c58747b784021edc276855d0b4a1744585873d09aa38fc90685d68f6f080440087b709da376c7c18b0d23222db45594ddb89da) (ReplayFast.packedGroup 6 0x154455c4c95a45a0cea614c7c3140d174e01185d29597296408f8a6e934f27a44fb87f9141923362d385a316611b6e21688cd013211bc08281010632166c18045d3a6121d649a244a79102269c253820103f6174c59b8a0714d21d641e18b2b1642126459c45d3894e07ec2e885d30db629b22e9c4a703f6174439e85d314de0eb42d381ab079a2b2c2f984d50cde46048ab8a710692114c52f4acb8ba629bc16e80c309b63d1c53386b91e9e4cfc85844a7894e2c2a36dc73d0ba5129e5838953094d174e1e1861309da110e08a91b3092a035432d85650836023406186570872110a253c5d10e7a2c3456581ab14c20ee4253920d0ba61b6c61485f3187b19bc64a4c2985ba2c1435c8c291e8d129e5658a610772169c2e884a70be613546ef44a7959629840d582dd0186136c2538b0495970f0c3098b0509322c0a563c10109890b7604c82dd24e5269e03c832d057922060f78ac48fdf269c44043f5858e0f0c0ac91b307ea1c020f7ce7915ae3a940f78eac8eaf169c08f84db221d07be0f782b5155907be56781ef14b60edc7eb88410e9220fc3f488390fde2b5433887570ba61a923abcad50d7215441b485a727c6136c26a8acb159a02645098ad11f5605040e481690eae47b436586d115b2225c5634a1381320da46258c3d0aca056c0808a129d5b0eec74f87591d3e2b34567849915a93aae7ca858902b207541b483bb07ae0b1c48890fa9d4f151403c4c4b8aca312a752cad71cf22b2410181fb1302296c0f7cad5078605640f78acf09322b3274fca5b03f2260274cc66d0a630b1c2e786470d961bcc35a82fd08fe087c2984e79958a39e44fc8ea50f86467474e4d878b4e361a740c31d183939e69848e750f8627e273ac5d11cc3008c3064e5b9d5a226a72bc5ef04b51e86180939126a91d5e3ab8f8e84231b441a682110f421bea708c6d1138532be1a6822d195d38261a7927e97e70d246624bb597e61b445da4ddfa21e320a6c3c5a316fd33163688cc4947f138426b8a3e8def00f4847457da21e15f228ac6bb0dee209c41487ef1f0614523e2c3af21861f126c2c3bf0fbd235e04981c111ad35ae9538262974f1ccc39442e7a2161afc0a482e680af2b9c02b8b3d056a3e5a02bc05716112df60ba92f696e314d4096405795ce015c59f49a3a2722854096428996fa0a245db405780ae43541a889a2943310147f0405796e20ac487e805716e22e9c39e80df0bea28644b74ba7a5c640244d14ba38cae3b825b8c05709620ae224dc5bb0935268e6398b2c8f8b4afc1314221844239e202bc05713460ad455e405780ae097434192cd13460acc3e28d6b174a2e645b88ba3174e1d0c8c84d6b84ba4b3434182190e663a023e2d0ff0f8a1ca467683f11e95350674083f11c9d34c66d38d5c9a47003c005818c984735040d18dde96c717b411142219d5608fc6b2405793460ad41598683259a395c02b90ff025608840a58c231a622d8c98f823d1b0e3a646918e9e96c74b343418d850002396c2468b6317ee2e643818bf49a634b343418e4f1b1e3b3475f931f1a4712345b18bf70e062e62110d02f19d5052e76c8e75047a3a9a02bc9a3056a08846768e570d064b3401982b30e0a1c54087877720021904916823522320054183872907de195c87b843d0bde186430d825b0662001c02b8d31048635ac6a9814b1a4534c67718ec70296384202bce4f1a6239847048e5b035a015a110ce5713460ad4966868305663b6c11182210bda002c11b8f4b9db23cde75382411ac13b6e73a8ed90486358272bca551345369e6f1844b08a2352a6a1c077030933ae9168ceb054d025655e821915cd023e04a808f004d34e609692531a5d34b609a90449a4b48b469748bb863a0cd2426c1cd039202642b4479d909e1e44426879d19a11a6634c88ba924744fc491428b9f160a2a659ccb3035a066c6924cb39a8606647094bef86c23b6a5e9c363058e4e3432890f70c7a18ca5abc3b523910cbe1b0832e8e034b5c0e443818e023e043c7805307021c6252ac3f10e5127ce65c915f13e512c62e7810714a9126e06e8479093612c252ac697053d29262688b56948713445f74a318752369a513c099232d28863668f891c8d286e0e4852703a1268e4d18b229433168443a49eb86ca259a4d1cb09167a268c1e78b3f075a16c433789ea942b04140134a138012073a4d1c9a3161128460938a2493eb47848728e8a93e70ec494849f19e26450c65c4505946220a223fc25308fd05368d28505029927b63f48cb917a5268e4d189ed167a19bc59f49ed85622cfc56983ad0b620f344f5c35d22ad268e5a0880f057125ae046802692cf0b1c96c48c1816a46ca44bc5cf0c8d1fc60828f4a8c8f0f7c7fc807f0c8e1cba3ddc7b306a622823c1c3a922d90536268814c8b37054c0ad802684a3094489c44978aca0264913428f96be02fc54641979412225c0cb828e874b1a24289428f940628142d5828f12ce283435c866f0e1621043a48f7e851f0a3c2dc83a5118a030c2dc88c5147e258426f8657014a021c6ab428f8b3616e41d288c512ae030c3e48a0d016a125c3c18a49055e0a3a3c1c14f0cde282a24bc49714922304509449789a6101c0a784970cde28622cdd1a912d6292c52a87c9016a16e41d288c50186295c337814e874b280c2cd83a512cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c58f465b957e2ae424c8ab68a870a2c00482d30a863e5c338811f107e210442187e90e921f6432d81ef017624342df85450bae13844b6896303ba140232dc3db1f2e0eec1f280290d4a1a7c26d84d50d1225642e7831b08f2030c939829f0d5e130a2a1c00905a6174471181ef0176150c4b689971c8e212c7c18f8f12c5150e14583b703f229c4723884b1f063f5c4b1428b94b207e44bf40098012056481080b50eb20da4593828b0cb6150c5a18da11d0d0a2e4ca80090eb22c9c26b8159204202d499c8b431b4233c2004cf8905a60acc05d896903de2b041458b4314de1a845938b4307b647341b482d3056602ec4b4850903de0eec2e889f5170a2f4c00480c30ad2136c79a400982b60f6c1598369013201fc38f8721001101fe163833700fe48b40dc847493eb142457e86d1069a08b491e8e911b6227d2145cf8905a60acc0f78ac107760a2a4b4c509270d0a2e2e8873316862d1c3bc868d05162bf24b1c98d03f2299a4accc6d03f22992415c82b26cd12064b4895912c60edc7eb88430fb246849c082d30422264c3c787570d0e16ec2e786970186042c24090a49cf72e140ad85cf0c8e1c7c004c29f19d604040048c1c970b0b1c159836907761c0461b930702f24cfc5c24e6da1e24b2c0a54e5386d2259a711c36907760acc39991d89ba31c947364d0b89624d7a668c67309aa37442eb484d86d2213265ec7ff10023e047c18cbd23222bcc5908be1165132f657e8b4717c22ce2625c107189532de1e58afc991b19c4592448389062d921fac36507e931b658182b31315312e34b8a2498532c147c78a609677394c7518ab6962b45fc5994927924e0c02121cd691dc2090c73d4b11858e42bc434859a94e73f4c828480f8ba2203a51fc45f054d21a60ec8e8e88fb4aec112933a84ab46cc3ac93a525ba063207fc4ed0a8a30a2066c25501fe11f406680b28cff194492f85f70cfe342a357c2950c9212e2343c5bb0d0e1aba118c29b046221a233bc5cb08f23232208d3ad0cee10446a848f7863223da51dc4471e45284e020935892c301d487848f7809a0c0a2b5c5090dca41b42e8856b26a63d82428ce230a223c5a418c2c707760a6460e478f962228fc4b044ef89de14ba108c0bb042222022bec60903cd151e2df84e111ee490227ec4d50af9084610884fd0a8e283c50689e907aa39dc1dc884b1f063f5c50244fd8422151c3c7850926a616fc5078a0d140a23341ea8e7709d60ffc35c884b10a205043a08f830fb2429427e9025234216ec2458a028f37192c206478f941e27fc50288131419151e108854707b60eec2a287050b7e14242e88a0b142628341ba89fd058e0d8c5e982b513ee19c41db811f005221043c492a50ad63e7c7a843758b4e15142df86d1069a1bec413882910621e3c3cd8f830fb2334489785d70d360dd43884a1394160eec9c5895709c228148d088011f06283424c811f14063df477145478ba24c240d58e61078629cc50144878a121b940c3854703fe174449089850d9a05ac51d4211890e0eec2a385090ba208441b18bd306c215ac76842118f86121c2a381f51426467452f816b0421284e3e181ff27163b1c4c28f7d0da20d3c4c68fc912fd121e10085d1261239842438b0293cb3a643524877877632f215bc7050b9e0ada410cb2f023e2ae23b8c9e5140d02ee05d84a711022cdc03c877116423ab441082b5157520864108a69017e243459c4821a3662c5459c4771966e01e415a8abb00f246745348b390ff219c441c883f10823e043a387490c5e2cec1ed85cf16564e1c35c86d78d3e48a437940bb894e220405d86d68db71dc453840bb8db60ad436d848501760da432d85a510422afc5608ab909aa368443b48218b4a092c41080bf14262d0c99b8b2e942702fc350890d267120865368a6f09aa1d1236dc32d10423e5c7c486db113607e4420897f134f1e245ab4821865a121405d91b3228a121405d91b3016a3e542c3832d07762084749890d23ba264a410c32d16864ce426a8da10f4e208465b8c6c8ee329645378a6710be297a36dc96d14b24774537465b822a05648d980c901aa196c485808d03911b5e2538881134e3e645098b250ee22ca431788510fb22ca42e093290dae4c342eb46d786d21b5c625856501323dfc36d4771964a0da44978af3164e1dc415a822d069a2adc34186711d190a2e1ea828b1291284e1b483bb0ba23ea43998779056a284c06186571f3a3b847d3834d15f53ea61b4892f0ee20ad450980c30cae3e747d3917115f53e9e26d87451d960d345584f9d96862bf426d939a8e8b1d1408f4f99865a0aea7cbd3ed13253e2e26d8f9703f225fc7c5898c9f2f29645338f8b8ce221da7c4c9951f0f07e45374f7f8706489a4b5c09312d537862a88b2e9a1f1ae45974b15816a24324d3c4a7134e2202565cde11419269e2768f7f233a38544d382b50849269e276919d04ba2b2c0fa8a0d134e19c441c883f10823e043a387490c5e283c68786a513fa17549f086b914092b2e12e84ed233a29bc4f48acb0aba20fc3a38361162a1bf270ace1514153dfe9c5832d09da0eec2e885bb03da02d47638cf3121a3b8e4fb81ff12fd2436125890d023d3b1e50681ff132924864cb81ff141d150e29c89210a853ab62438a069d4b16ec00c80dd23ed39e60fd8a689bbf) (ReplayFast.packedGroup 6 0x3be42488d9c8fb729843bbc1fb268a174427183a90072203c11d810714b60d4c81387ab1f0622b211dc23b26891dae0ba80268e774e1440d423b8476244c58582ad0072203c2e884e30e76175446f876b26bd1cee01c880f04761ddc38a85d109c61f6c4ac873b26bd244e11d8a608eef00e440785d109c608ec24087770571202e798916b16ad1dde4ac8d0a84771a84489935f055a4d9415c868709aa174427186730072203c11d85d70af616fc3bb869708fa486c4b1423b8072203c401880b0e8e1ecc4a9823b0901244e35082b90fb612c42e884e30072203c39dcea104321cec739423b879e08ea3edc7db122600e42e884e3101e4d7c4acca6111170ab4343876b817e3cc4339876b0f12474a3edc2ad0072203c2e884e3075e244c9af81fb26de14e434384d50ce6222c4ac8a5b12ce175c2bd85bf08fa1594061877d0fb629224b3c3cd101e1eec4054959a6be1a1c33984d5055a203c9b7853912b2175c2bd85bf08fa15944b1c0c312a6490c5244959855a203c29c88030e8e254e640831a9117244c9af868709aa00e440785391115244e01c880f0ba2138c4898958867f0f7c19f491392261a1c0fd85d109c6254c26d80c3096223cc52d80b5121a29ba489c91300721744271880f12b314e453082ad029221c635e8870922714e401c85d109c6203c1d78481055a0f3c1a883e70f5a1d1c48949538072237a48dca611e260ab246fc80f0ba2138c75093dc91174d943bb84810bae0f3c40588898f6608ea407cadd03f629723e9c6ed13b114367138f3b0a1a3c7a3dbd2af23bd1e9e26b83fc8eeb2dfc6c383fc892b050431641ef8a8a07ba168c4e105a1110e396856883df0d1467b40ff8a761dd2066c53b10fd00e601c85a30b4a033407f81ef00460c2650281ff131907be9b2803881ff1f0c51e40cd807216847ca93648073002401c93090072033427687c313ee282c50380ff0f6e280a066c039001239d201cc039019a46cc24a844307ea1d6434180b50786002432d81ef16062c9c1848af3163e2c947eb83490ce200aa0f7c5d10e7a02d416987d3232219d442187a709aa203c5858c1703dd1f4e5a1884d0ce63d32221c0cd0072110c24ac539092a4e1a221c009019a174439c803907ea1d641e18443278a196c65e85d70fa621344448b031652204c58f488989aa19d457d8b2f18922d12426cb4309aa2c9a3e9cb07166e2c8427e8b388cb7196c56040cd8012033415c46af9852121a2bfc48703f630a2066c57f0d5e03342e8800909c600e4258868726be19cc9af80c30ab60ab420386571ea22024780457f819a174400484e300721f4c2bf93708fa7342c343857f08fa1ede2df8cd08dcf2bbc0fd8a5e8d5f03342e8800909c600e434386af09621a1c06184db0a724d7c3398cd10d4a15ec40c87d314920ab2357c5390aca11f42df8cd11a1512063578b0e855b299c0fd8b04819b002401c8481019a0ab416383650dcd0ab615684810072174400484e30ba21cec3db8341109a0b740618657194d21369b8884d08f91ede99986a11dad0ab62e8800909c60ab41a083650a72174439d8687109a11f42b287b6909b21340fd93c6909b2c3c57786cd150a2f82156c0390902033400482ad058e1b9e857859b0ba21cec34386e70f6f030c32b84db1e8d1b9e85783dd019a02640e481750dce009c4798415053612bc19b90eb11910ab600485d10e760ab42e8873b0aca11f437293331dda1e7636687b68eef170490686af83f629c2240c48100124d7c2e880090d0e135439d8f3d0d434f2c0fd8952890300249af85d109c614e424093c519a21a1e536867f83f62c2a2b5cd23279a3f7c0784487961a07ec53744818aca00249af85d109c61cec34186571ed236846ed447d9cf22c1a156d333174501fe5818203131501c6101897e80730b04004c2d300120844159800905a6084401c807107e23f6a038c36300e201e424383f10ad501c69c582d3042213b42e5868708f2042c21c84c4807317440048cf327164cf416982111dc60f641dd83e507e63b1c399811f107e210c3a387d906361a5c3658071007216fc2eb84e1090226341b0901a80e30b4c10884ed0d0e11e408591f480130024156807102b2408406a80b505660fd43ac82d3017614240f783690776174432d884d121a1e1c23e8afb1b6232ba038c36905a60ab415980bb12d200241dd85d100e229b403f83db0cfe2bec5c28b2f028247047c7467f869a1b44687918480ff14243998b450ef21b343728afb069a3bb2038c009055a1a841b482d3056602ec4b485bf03de0eec338811f121a1d5c42080b501861e2404c8599042e04b435783db0cfe494c8e5807100fe43ea33fc79d1a5e222c3bb84650c2e19fa3cec6830eed1abe2e887330ef248f453c46a186d20b4c15980bb0b7e07bc1dd85d114b22afc35083db239a0dd4558871d1cf62ada350cabf0e662b0c3bc8c470d1a1b343ce8ab08a870edc46f42ad8a8605648108f950b0e160c3ac800906d20b4c2e882ad017645142848e5304aa23c40e490f90ad10ab67ca85870b0616140ac90210eb20da41dd83e50ba20f6471192d512ce0e5c32d83b70d5e1a8429c85d5270e378498688f1106e341c34482ac8d5f16fc34b928500f20a6c156d00b055a42d450d46a18d42264c4448b248d43047c11c884318da)) (q (ReplayFast.packedGroup 6 0x138e2e78bba89570f146634397872e12aa26ec3a711a5133e2df83fc892f1bac00342e18822030a08fc65108ed004e08f801315710a2e7df862e8027047c01c8aaf00262afc14583bf05c225fc2708ddf158215e432d42e18026047c55f828b077e467432d428b823e0a2c08f8039155e29640a485a31bbe2b0407f85070e8a2aec20284db092e2ad208fc0390d8a004c26e811f15c62334598888f0d7620fc3ca82e1099e2bd2170cae3077e0b82201c5cb09dd0b8610c835706ce1f7c72842d182a2245a130c9d9188e269208fc01309ba0efc20185a3023e00e42e886c504c20edc35c84e3107e210442187950f121f642d286db05a237842a880790aca3d7c17087328aa316fc07f887f0282135c85285bb16490b46009811f09ba098401c86b9076e168c271883f0f2a21043c48403077e210c3ec85a50db61b1427082d10aca154479c42d180f24e1c2df82d08db7264c33891248b4b168c574898309c212642a191a115c21a242df927315c9098601c86c50026137457586bd15d60efc3ef823b04c2254a068d18d1f8e034422a44dd823e00e418e8f970e063e22201c0c300721b1420184dd0026169436d86bd116e050485290210b7611ec3418efd1e92101c6468b268e8b24dc43f457990fe16ec2bc849503d51b6e26e8aeb0e8a2ba2201c0c30072047c2a880130b4a0efc4c18403132a264c2bc84990c5a262c30ac14121cd169606185a50b46047c0fc8a6f1f1629b22d2c11f007226244b687f71305100e4c9875713290d1e7818df509f63d6218ec98303f2297216ecd230391047e16e811f12990b9e3818b30823f154408f42dd823e00e42a88ae2823f0c74009811f05ce0b748ce834723be20fc3ca82e0868f0edc2d3803906161c44420874915d2185457042e18d760edc10c83570e06133c1708afb05860d9c62242dd8072047c18e82dd12460c7401c811f05ba0d1c8ef883f0f2a1aec0a491b6868f1c0c53642dd95d229743a2871d09b62b8416e8ade863b00e40098aeb0d8a0c748ce86831b0a2d0c5988b2704761af43398e7c863b004c08f803915d62cc442f8afd06ce05f451380c314de1fdc59842e7802600e42e882e7233a0efc15986830e661de46c285d10e660d1c446831d0cea315218ecb27168e170420142e7823e004c01c85d10e660b9c1b3817d07ae1de41c382b3066a0c740468575a48e0722173d36500721b6c2ba83b50b4a138c10c900f10720b9c7c08b1515e90d1e5758ae915c20d1c576485f8d7a133c89f93e085e7170417980c28fef052445b45a5968e2cc44a18afc8aeb2bac5718aed10be2b6a11cc2191cf9047e11c811f0aea16fc48d457580721b1424286830b4a237c71e8b43166e20e441f86750aea1fa459786ff0d7213ac67487f68473047c01c8238880712145a3884d1686100c56b423995ca16fc575823915d122365938b29113a2bca08fc013023e467401c8ae1164a2c7c5938b2101fe05046669020823f00e4009888d023d254e1ab82191ca233b476e488d911a253659889238e062cba446c88d23ce246e59c8703166d2236536870314dd047e9b28ae915d629745728ae30ce2047c6f5883f10821fa43c4850103ba4654159888080e3052407f401380262acc009807100721744446801300e22c0a46fc5a519a122de35e8357124646da446c6830e7a15ec3628b9f1ef1216e35e93128f8b135c4c346278b7e2c1a2bdc6750c4d133e1d78219116d0d4622987368027004c01c8aaf06a62b0435d91df107e1d1c6ef86fc80270d4400984cf232220fc3ca867506a61aec10c87c4899f004c598803904760d4c2a886bd0dfa0d4c1d4882910661e4c3d983fb85c20dec3c1401386a2004c01c8aeb232221143d985d10f060f241e783cb15da0fec56d449398ea46421bfc4cf0b4a101c4a6857b09250d4601c8071164e2b8458f918b06a1004e01c80710026216c9c3932906fe2b941a98b39139a0fdc365831b15a10dfe03880390ba20dfc26a86c50d062d0c39e8b2f0d72316a1bfc03900e20dfc36285bf0ba215d459886bd0d062d0c39e86731ef10dfe2df932915d62b8c37f83510d7215d42758839107e21143f487b30fee0dfc3c1488ba43e260242dcae116424e1c99485d1164e07bc4e68af30d9620861ef84008fb719c45fd4013a78a01c401c85d126521cdc36293870fb6175c410801306a220e441f88451f021fa43d9885b1666335c595485b8dfe1ae467c87f709d6216c3c14013968e2ce457580131661208658f8ae11642004c59447db8ffe20047c08f8306a22d1c66b8b3886a346449a1888d15c108ee10c8aea82e3175c80c853902e2030a114cfd715d503e660480e280e31f6c07c8071156503e607c8b0501f200e411d87db161a2b742dd918d08f208a435f910b107e21043ca8789130e0864000812106ae305207cc2030fb600e411d899513060ea410c835101f202d44c683a9221631cc420837d251503e607c898d02821afc469910a8fb71ddc11d45078d7e442c81a85068eef184c1c48ca102a2463406e913913461cb475244e38072047c38788210d7e2ba211dc23b0fb600e42e884e3101e222c9af423ba68a1744271823b020e1ddc3ed8ac904960ed401c880f0b520ab40a4848722161afc41f88430fd21d2c48d80b511be08642ea8d6b0a0e19b463b49139e7e) (q (ReplayFast.packedGroup 6 0x2652270c379104e20a47c0879322fa1c6a239c97b01762b2a15bc9c901760ada208c41108e5133e0388b46890f01c458744018f6a28320f7c1d503dd0ec612783c503aa0abc56e81ef82b20d9487d803716d901fe0ec810c80e307bc03885d100fe02ec73082c480ff07bc01c80710ba20cb49f980791efa0ec42df820300fe26544c9898d0a7613f21d8c5d127e600e47be83c112b507be1d880bb03de100410089fa880307bc0388adc876307bc0388add0406260a1cbc4cb06370c6c34b8396819b16fc06642f38936328215bc3b1146d0ab6276832d002507be15681ef110e1b2c277818f00e217449848487070a1002156c1ef00e20ec20f7c071056e07bc1798f7d05590bce03881aa83df01c405d82b7065a0bcc03c84cf05a60ecc27082031d4e169c4e681ef0d9601c42e88821130913867be80bb065a01e42df85a726462e7c38788430fb2175c3e28b02899f01c405d934485e7283417980bb04062652179c07116190ade0098a0d056e0b1425880710b4e004c17942b780264c24038c071056e12c416242b7856e0abc03842b7856e12640ff803913051266009803913f50ade15b818f09de07fc6bc938b1f8e26547be80b512963b8a1fec01313ed0dd6157801285c713b450685510dd6133c03c42b780e20abc0098d79141a1c0c771407180e2063c2778211056e467417181f514b90b8e1ba80710aba0b8a1bac07103ea13bc15b831da33a29ba15bc2b700e2063c10881ff13050ade038831d06ea07fc27785bb03aa477c41f87e9056e13a43594375932a07fc038431d80e2063c9c540718ab60c742a7832d00f216fc0388211141a3df42d386eb07fa27ea18ec0710ab60ad49c540718ab602ec19680790b7e01c47be9329063a22043f787750a76175c40186bd12890c767be932901760cb403c85bf063a1264270938709aa175c40287491efa13542df83fd06ea14c435244999efa02ec1de8545131612644c645458176264a18ecf7d26520f6c05d832d00f216fc5a19387109a0c742eb45318cde2bcc7558ae089c32cbc59284d509110c7640288030e921d1c35185cf0d121cbc36586fb0de60d5c1a686b515d61f5457e407181763a7c2bf85a70176156c19680790b7e0ef42e8874d00e207e427083fd0a8a0dd418e85d714be0da440288030e921d1c4f24071877a02ec2e8874d00e215141ba897106ce1de42e782e3063a191c36586d90e3e05c40a089770a021ae43a088290de505c616392ab21f609ac3018277207101c605d85d10e9a16fc1de854506ea05c44c2898b06ce1de42e78071063a0b1c32386dd0db21c7c5cd822f0a620854414821f1f06372c17e407180e226322bfc0bb1f11156e009855b13f2004c2a78a0d13ee282c4ab890d23ba02d47e389388ab7004c01c89fb084a2b2c3818e148a9f46741624397872e21ba26dc5bf0b82293a26ac4e109ae2c92249c407092507a684d8cef03d1129e4c082031591121e309860c8903101c061447d82ea22d2229c2c5017608040fa84530b4e00248ce802315b9002605d85d10c1a2974004821088a72b2c8ce83b184022c32004c2af00110bce4fc8b7513fd0b8e35d88f523bd0b1627780bb058a0ad4159828b140627e44fb824b043223fc50642c581760ab627684ef1406281c4ff8a45141616fc27e8a0c851708444fd41fb8e4a10c445241718b52396a05dc0130562004c15a80130516173c17982ad110202640b881db0ba207ec407867f01761cf424383750e3a1b9c58183650bea0b1c32380df043e495469c42ad80260ad414582f302e2114c1d8809903b611f42b2842d244e0ab43508475080a186c0a486bd16a6140c37387ed068a0b14171445382e2076c156814901fe121a145c013056a05c4145848108a6129a240c1db101d114e145888102e2076c0fd8b0b161e49044258f830d5d0a2e0b8845316162b245878b0d05163ec2229c1fb02e10e9e1b581d085e7030c00982b1074e156c0b885a903b60bcc16984a70b7e153c34342f382e207ec2ad82f303b61744407868709b6121c35d8fb127c620fc313874708a61bf41a286e685e7030c00982f3055e120417982b30b8205c42d4855b09aa153e26d85d710023e0c0ed857e89ab19fc0b842f3874e12040b8855b05e512060b881db09010bce2d481fb16160bcc56443a7856a004a0b8c013056a05c21bfc0cb142905c642f80130fee0f144ad87f70026036c1e281e702a205044aa878110be17441bf817116862cbc59286bf1bc21cf436285070e8a12346da417180261e0406d895505620f140f3815106fe0e9c0a08c2d0b420fb44478e4b079a032c013810511e6030c20d916f09aa1eac3d887411f061f648198b310a9e101c44a8170911f2c9c699887486ff004c5708ae315d22bac33790331082210c3eb87d901960dfc01380c3020a23ca3fbc7f714c122361d6915890ff195c780485f80263df453080131efa1fde3fb848714b60f342d3885514cd1fde15880128a0f16b428347c386ca2c4227ec5b109f91e3e1dd8bd28a0316b428047238b861c8a3bec5ad22b90e5e9fe83968eaf1aec451474d9f2e2cf2375c78f032d1b6e2e191ec8cb714e46d345a5806e24422d1c3a70ef90fd64aa83f48af304148eb45519482065a108c2d3042102ee16980ba84a3063c3a640cb81960942277c18f0f85) (ReplayFast.packedGroup 6 0x20fc3854425842247a40108aea881308442e491e9004226e44d683ad0812266421289b1231a22e44db8671119602d441d87851032233c34f4425842247a401089b9075a10244cc85b1182e464405a883f1f761fa40a0903f1f5626ca204c21123d200844dc85b9078a3df40f589b1207e26cc0a085b10e1e100629f83fda06a1402162d2690e1d0846004821115a509c600489c7058a276a108c02104e20ff4101821100120da40ac85090dca0a149908c8f15f10ff60388309875e0c2405d4271842209c41df87330ef109c6004802100e2080c1e1815906ca309c87d8b2d00121ad4010820304224a3c2d68271247220e47c08e7716810be6004899084e3008417c8270876300245d243af80122cb21cec00918050846004821116590dd600489da865b00245d0421184220aea138c00916be271c5c7824b0d724662108c0210a1201c41388309017623ac101815906d246cc99084ab04ea033c16482cb116610a410886c100d21864697430980122be41ce8cc4858b00245f989be84e30f140ea820302b246cc3f0836504e243ea101c00915cd07fe2a486fc8043080c0ff802118e20d4c35d82ad159e2c4c2d1854919590ab61a986bb0e9e14fc700428b8d9a3842142c009177107fe010820303fe2b247b382ad159d07fe1458203004207fc7b391a902820b141428f67028246a401083090b86311c130884b0f9a2ae2184c26116650a167b381412352008414282c5968a2cbc1ea83fe850b3df40108f6702820ecc16285c307aa0a141ff8b1e858b3d9c0a083b304c20b120ffc28b040600841d98b0b06122acc1968b0f0b8607fc1428b02865b092c2e486bb187e4b0458180b5231a22e446543098b720b8e1e281eb055a2c1216ac24b258d0b168d48ca917e10ade338866f16b90ab60a082608517080c01089871302264c8d4898d132e170c48c8c468407002401086bb04062cb2130c4eb0a7e18b2128c53f0a01084681081cd0392033c2214203a216080629f88f480432b5c01083530b461eb43a38b310d7a14fc37e4021961a08042dd8f7d214a05040108b7f03562d32010c02107aa2c3410085bb214a05047e380b51efa170c5a18b311582311c29f86bd173a0ebc4258a210aee0b54204420195ae008458680711ece05041ea8b270cca2cc20ffc715191602ee0048b08804302ec01081f99efa0af20fac95f094506ae29f887081ff00243944039801203ec4e3402181760af4004802117ae30148d48c02804300e401080bb80e246a45a3407180122cfa010c009078a0b4c5ee8bdf17a21ee463884d9179211ec5cf86c5004100e64e480138012279c8d489e2801300e41628013001208041f280710ba2282c3068a0f0ba63df41e789fb141a4c6c4fb403980260024100820312ad004e00482030176004c196898f00e2265c4c68813132900260fc800903b608442128e1503ea07fc0d5803913f61c0c07f421183fe0abc0d5c1f90012076c0d541ff84c209440fc800903ea076c145821103fe0b1407f85a90ba21dc467a84010d7620e47c089490d1249cc0b086c5267a28142b781491bed098612881f9001207d414580ff0f6e27e2128c1f9001207d41ba41ff83f207fc00441f98176004c00481db0ba24fcc0fc82af1d3d07e600481db01763e5c00480ff00e207e405d8997160218ba07fc00901fe076c56541ff83b64e2a07fc0090176076c7c440cd99722712004c2b7019a03fc00481fe80730abc01c400980120acc9c540098b4e4e2c00489e904223a740388a7107aa09442e891df0d7619742ae88390ee23e044a4868908f249640b08a670d8a430444841ff81fe03340d540ff819a0adc13080ff0a9e01c46bc82ad04a207fc7be8fc712fe00e405a894b13050ab62a78d7905c60ab47be8fc7199a0ff2171c2af09310ab62a782e281ff033498482c500462b7465081410c260e3407f849b160d03fe15b80ff1609098613082b7019a01c415682510b7642941df87130a9e08442208071124207fc32e8982855b0ab42dd90a5077e1c4c2a7821108f20c241d8807886130ab42dd854f214a050414580ff0611110603c84790763172c0b18c9d0b023022156c54f051624e403882ad09b601e42d387a712ad0dd60388a0e84c30334108930904c2114c5114261819a4c241628ca1028216ec06e82610baa2c140669309058a0adc50c850684c303341088071056e174439b86bb0d8a3d3a066c2b70762033400982af14ce02ec74f807104c229c4009832d00f2169c29d85471f2d098605d896c819b0ec41ba80131efa0ec415b826109aa004c7be80bb065a01e42df85a700e211045948b1f0a7603342eb8ae10ffe3aac243444180e211cc5998acf12022cba130c44104c1121e7c0878a8883004c7be80bb131602ec4a3426180263df405d82b7065a01e42df85a700e2121c4ea82610882273a243c0bb131a0adc239c01301760cb42448078876302ec15b84730176004c19680790b7e169c0388f7d090e2c14581853b099e135c1d844878176004c19680791efa133c24385bf0b4e2c0c58284a709ae14ec1ea80cd0bae2b743ff91b31f2a3e042c18587118e2522267c0bb130d11ce9048972876303342eb83b10ffe3e045f442b7856e133c7c381ff141a043c0098f7d065a4ca403c8b0d06ea2d0c56b93b50a8d0ade23982b70a9e)))) (q (q (ReplayFast.packedGroup 6 0x2cd22e9c009162d17460048af88b83002459e45bf801228d22d9c009179d16a60048bc48b4f00245aa458180122e622bfc009136915de0048a288adf0024515455d801229422adc00914a51546004899c8a9f00245b4454780122d9a2a2c00914e914ee0048a968a630024540452980122a72283c00912f11416004896489fb00245fa44ef80122a92276c009180113760048bbc89b700245f544d780120d540cb44d58ace073a267c99714e207dc58744ab8152049497e44a7961a07cc53744a38b723e541e244878aaa121a24dc5610b8a45ca249c58b0b12235426044898c2e1ff2243cef7090e39a40ee8df0890f3bdc23d8d9a883f1b4c474434b8012065c0c3834a86f71c1c3848214869708b41a58e0d02d62c1a1a9c06d08750af60048b408513002456942298b7231ba100c009029a2a345ec8009171e2f747d889ed107d07fe0048288829b05341008a6915ca2ce42438b36829b08040a680090406110459f83a90d763ec441f88450f2a1ecc15e414d8402107c1bd85c9029a0d4c1148487091222e40618397166214140ff4489890e2c9c47c8b30890f0d4c65886710eae077401542298402107c1bd814d06a6172411488b914c622b41cb84868453080420f837b029a09745328a670b5619cc29f849b0ace298c42d91a50e921faa0a6c5c90752124c0a685b70bbe14e45718aeb072e08a43388bf3107e21042448ada829b09745708ae3017e19cc29f849b0ace053456f449b8d061b141cb8f588927172453f853f150619c435c92a117e620fc4208a7d09131d1c3a483df0dad1156914869e86f7080422a8353175212245998cb913e61fb41bd87ba89132ea4538445584020ea44538aec883f2ba4536845516850806100841f16721aec5348fb109120d4c0a484dc8403080420f849306a62cc465c89f30fda0dec444449981be0912249ca6f0403107c1008fb1107e1fa465c84899f6221143d985a315720ac45674201883e1aec456820114cd121e41f85491b9911567d8883f0fd232e45974441801229aa20fcaeb155e0eb45718fd7108a1ecc1588f75158908362db820c87fb09c406143c583560c2a12cc71f04b21b1a1cbc39715c61ae457543978d76347a1a2c3451ea63b743778f6e868b411c7aa86f11dbd0c6e1b581ce8617002439e82390d8a493418590ff012a3a0a185c73d001249343628d7305f2048c7a7430982fa3172138cd310cb6378c2268f00812b002404a425580120d7498e4239804201e48f9823903de00245d3423980120c2411c81ef11d63df401080790e0a0f6c36f825514aa0f140ea88fb08aa005449e425580121b149268254847300240f7802100f21b1492683090472054418580e11f8a1614851827086170c24010912100f10c2600481ef0d8a493401080790aca09c200dc17b038601b40f58585003509c64758f7d04ab106c32b8f431e1a030c21f844d1e564b446b2424f9aca3cac9188f4284731e041e281eb03ce2e0c09841ef842206ae2dc814f8042449c03c4021829e47a40d5802107861d641b482af13d60f648e6873302b2408496c850903aa09540e490b5063506ae0d5814f23d201c44f583088357053c8f483c30042093c0f7807104e2055e004841e829f008411c814f03560efc1ec8f6702a2055c2dc850903aa31c42e382d708f2132c14f859f052e40b427a42f58a7e0ab61fe92a0835708e40a78f6702ae1f240d585b9055a07a496e868306160bd4638911b0cae027c1f88eda85eb159c0b981c50cae3b6a156c021055e053e0d5814f05ea0ab411c852900410bd60d58adc855b2bb42208aea829f0bd40d582ad068a0e5c1858aeb155e2b845718adf017a053a1cbc30b137226c44db89af20663e148d24345a13e26b45c98b8919522e4217ac2ad035608e42dc83c503d605041cb8add15da2b845718adf079e101c2d587e485c716b424942c195ee442c9798bd4855b31c411c41ab855a008411c8f67028246a40d582c10d7609841718345229e15c462c8b3285c72bec38182af16b50b065a38b3115fa170c35e835718b106ae3628f6702820abc1b381ab0d7609844a98ab883572cc40d58ac0855b0b8c1608487055a0bd2171c2390582121c3628735173e0ecc2dc82e3161e2c2c5828ab30d9a098429f85ad1fae19c44158141108238147dd87890b65121e58682c117522d1a17acba916650b0611c802105ea0b021cbc23900420bd628481d5078a0bd43c086d5002e0e5a11cc23904050b460048bb715f6442c33888d08473002411c82110d8a49341df84890fbe121c17c80fb04320fc468642398472002439993f08473122401082110a12075411c85bb05a2429211cc009077e1f7c5b58683259a49343628238891300841578210890f00241d98b670a7e23d47eb447380122dac92686c512a5114e0048b22888719d405e8425805646421fdc00915790af61a9821907f50846004873d16f100e639e803883f300244f14021804208448f48ac5042200840fc84251ece05048d491e915da0f541ff8ae283f308448f4802103f2109415e8aed0883204c57142bda3d22b720fcc211004210940fc82bd0b7247a41e281eb02822b8c204c53f07fa1d3a0fcc425081208448f48021088207e45c44441a3d211048ee8b50888316c48f485b9078a07ac5cf8b8b02823eac5c887e90cde) (ReplayFast.packedGroup 6 0x3160b58afa80bb031415982af00ba0fc4014811d133607545008cc080bb0314159829b055e03f41c5839900ba002c07f8399071601740058761271a194432b842f061d017686e805c81ff0a1c96b40fd855e0a8c14d82b3018a16740eb839907b203f407f8335066e01bc0c2852b24b103fe1f88029023a266c50080fe823b164c2c585e301f503f606282b305360a8c15780fd014a16742c9858b023a224c355411d83aa330207ec36d071d031607e8369018a0fc407f40c5818a030c14d80fd018a195c1b4811d0ac6071c4f78241055e01cc5b1843a848327bc02f8860823b164c2c585de81fb0acc08580c505360abc49980fd09ca07547228dcf21ae195c3418033133621f40908c3a81fb042c06282af12660e3c3b08691259603f2062c1d705660a6c15780c509950176182805d0ec103160eb81d90e5a162c64483e301f60fc4062830b0482047460f43e38b16154436980290ce619b43508415216d0e3e1828ced0ec1090660f8c2f048230c2185c1d51fe20c12062c1210246303c014866d01890ba61cd803705f50a165b68d23114909ae23b83fc84ab0fc40d64243807e00f481041ad984606b40d28d14843b3df4660420186164fca0dbc35d036d05ee163817a836f013c1a085bf04aa0d3432e82c727e605ee010815907864b648d98f9500f2328c98385850b0605f4070853700da0722027c18f0dd5002615a80cb0012013c0bd805704021cf41e082b1036e08742cd81c903a2090c135831924764dfa135c471245a2322121c59b07821194965820f0ca222cc99f82fe843b0ad4027817b00ae080439e83c10562041421888f3054e43bc13a826d048629e4189923d18360cc444b4201856a1cf4100420f81ae4f3a100c2b102f6013c00486571dc2030c45f8243245a381a0ffc4d1120d05ee0048099011a032c15a83ed036e080432f83c1009e024c45982fb1bae0bfc955896b0ad24cfc0e6843b0caa05d40ff85f302f61d6c04041ff89b6175c2d4866517e618ba0dbc0cb03fe013c0db81cf056a015c39e826a836f013c00480cb1216035c02b815b231e08741908c7e82f7101c1d7417780e211042e0889b08a5013e02b82b106ca48f415a805702ee06fc0e3873d02f60e3c259845f009e04b47ec807b26921302027c2b500ae1cf40bb81c702f60e3c0278365096611940e2800901960414093820f279e22ca0bdc00905620ad402b836502ee071402781bf038e1cf413b8275043a087c174812d06fe075c9a482850b4a16142c6859509e615a421083e30d1e11c423f86070e4d05de15a80570e7a0d944aa82b1009e00240658177037606dc3c38d2302f60414093837f1166075c14284b304ee3d1c7b48dad091e17ca142c73d025e083c2d2821f07c640a466d420f825e0f04181844b05ca19443cb8281072246b41428e851d6a08fc6ba417b856a1cf402b83c1019604b413a838f096612b430d861908de0c0c03b88b282ef015c0658177020a04a40bd4177856a1cf402781770132195c7ab80c7818e030a0bbc057056a1cf40658177082e12b430d820f08dd12b6328902924ed112e1e09256882f05dc23a820f886205ee2cd81ca82ef195c7a38f571ad211442e9404f8196083c485817702f613040df81bb02fa172c004805705620ad410e93cf0ebe1cf41c7842d082e32646848f7b0cfa194499f804e871f195c259420f8196083c02b82b1056a0d943af873d04d6072c3f8859a84d700242b28c7b0cae007c061420f819607fe4b5811500ad054e22580c281eb06ec46b40e5a71e4d22040cf351e464864780400981be032c02b800902b6054c4b5837f0259002615a80bb05621ddc03880810682039433680f50011020602b808103fe0f0415a82b101be032c135838f025a43bc364808d012616442e7820e871f015c1e080df01960414094838f04ee0bec3d088b2871f02040e8805704d60ac40ff923d07820ad406f84af192e24ec232873d119107fe1e080df058e0d9417d8277043a1e8c3f9812926d20dfa004c00901ef0eb48ab40f58b6a16b429440e58562015c1b282b50682020406f87a3017616142d087f3001203d40388c7d0d6a03941bf934902d203da040c057056a0ac406f80cb0e9e020413b821f043a1e8c25780bb0b0a168451285351f6e03d4082837f08b2166c9a481d102d205d41a0807101ef00241d68c7d07ce1ea435c81fe81031d3c02b83c1056a0ac406f8479019603dc0968081020a12f425784ad1b9e4d542cd826f0b0a16244d188b3114a4d2417d830302ea31a48c983e281ef02640468093025225ac32f88b321e64d2407b82fa8103445406f82b1056a1d3c117922d00ae0f04065812d020a12f42cd87390e7a46b4393838f01020c0a39cc73909651d3e02b80df019612fc0968099011a25ac08a8fee8013002487e40578012015a0cbc009032d0a3e004828e8e8b002442e474180124c7a07dc00901f51ca6004924c861b0024186471d801240f238dc00925991c3e004927a8dd7002494046e780124a3a36ec00920111b6600490de8daf002450446d58012285a369c00913c11b1e0048c0a8d6700245fb46af80122a9a350c00913a5139e00484e68d0f00245fe467f80122eca332c009175d19760048bac8cb700245df462f80122f8a316c00917d9189e0048a468baf00245f345d58012)) (q (ReplayFast.packedGroup 6 0x4cfc3cb859b05de000c6ab8d610d36358a001c44d1e8637cc6ce891309f6000a177cef91e161a6c784420d81be373c106812d0b2a0bba212c0090ace0ad400f8735227a158c0a682d70bb6176432b8005056231ec06f812d07da1094155936288534d848e544258ace31ec20585db13de0f0412284e30ea609bc6e843ed881648b403989ef08760bbc4b785f90e7d007e00f839d927e002200fc009140200242b382b5000a007c32b8563227a31ec1ce401f8ace195c00f427ba40e09ec226843f1aa109ee6a584471ddd039613d8b94800b0024094812b01320fb415a80050cae1cd42f28563038e070c0de837519ca0e741e080e4873b1b141a18f7086eb161c2c74343829a2e7a098c5872085024e0989126800b002404c812b0126232c15a839d013200241a191650386071c89386570256024c046825d021e106c58180c3084a1e5c190837508762e7c7a18f2b1e1a36ac2688004884b244c2688b0a8763123c2458d94873b0ad4004834322ca06f40e181c7224e0fb40a683c1019603921bacc3906420c02072c093011a25ac45980e48687026409480090686024c04685db0fe63ecc065871f1fde242c09843438b92026404685e50bc6158c62b432d8ac60ca6547826315450c2654f86b915510b8e58c8b2f07563f5c35c85551c010b7e2b388e481a3034473b426384c62cbc168ca6d075614fc5a18fd70d7220fc3a3835d0df9098e2e082d10a72043c0ed82631416159c59784eb021e076c131828515d244f416f8abf16322d0c1718b2485bf328424a8b4285a3214c2e04285a3d2008c0cb42638b82264c536835f227a098c30987b9016a2afc5a180fd084a2c92131c3c31dd5095e5748147153d09562e485e082230d64088424d89e2058a118c7311c7d086635d8ee51f6105461f88d3e8223170c366854d0a29034673f86da817b0a24157826307f60cb40fc811105660abc12a823102a202f406883b10d5e086412b40d18406086406881210001034633891d30f1221043fc8328817b02f42ad81970aee15bc3388fc7016a034205ec0bd08e503461a1821905be35040a086830952429205ec0bd004201e41db8671050a093442087492592030c2b288fb01a20e72142c21905a20b7c30a8374817b02d405e8fc720421acc2c0862d0cfe050443941518462095419681f9055e0a141848151085202f435987030b0110a6214847388e60ec2214c3b706ea08641cecca90b010dd694f847e8613156c3818576850b08c412a82af012a095c19486ae8463095419681f905660abc2ae874115d21b1c94f84fd050a13743a6815181f60fbc15980210e2616ec03c90a502a208c41848744850b1b1c1a1874d0b7613b485281410ef9095619682b3055e0a142ae82550e361d643a64255822207e407d83ef065a157412a82b3055e1d343ac91b30852056496c933f0d5a3e7c96e8e6c84ab45dc12a428581f60fbc0fc811105660a148bb8071076e19c466082550ba21d141a683750d720eba1bac70d10da20fa142c0fb065a0fbc0fc8111055e45dc14283750e1e0d343ac8f950852196c33f871b0b421ad425a43758dae1d64214815925b21c6c34186ad25963b62196c2af07f601c41b083b7259e0eba194c4ef0e0614c216dc11b0001093657483b1049a0cb2142c78f05090a6e013872d02f22682149c1d712a20cac5be428590d243ec16381d50c1220c414c80691a5d098e241828884ab1f0c87d41f985660abc0fc411185660abc08881f987e203ec3698551068207e41db825506d21414967837484ab1544381857e82230abc088909b19da33bc12a80fb07de1f7c13182850a9e13bc57480b91af6052427642859c6e33bc67682850ce215142d385470d7e05246fd42859c6e33b414285a7222e151a142ccef19da426c1d886af01720e740a48d7a84c70954157811121fe33b484d8af104c63d2a132c2930651098e14d87c684ab0abc15982550aa21b4c33881f884ab0444159857f055e38dc87f8cef19da2bc401b8f4b236a0a4c12a8ee71c060b6c7bc425580660fbc12a832903921412088c21705660abc1ec8111050a1b4c2a881f90ce20edc01984ad0a0e0dd42d6871110821e241328263016a09241769020895b0acc14281f90da60abc2a881110c6a085c338888510821e241328b81016a12bc3504285842e0acc1578285016a12b43a682570a8a1abc33883b704ca1e24420905b0a5112b610b83fb016a01c41db929f08fe1d6483a867104ca1e2442087110b5a0eba23fc3b70e3618b413285ad234d0a1608882b3055e0f64142847f03aa40847e382ed04920fec038882308a511fe10b874d04ae15143578671253e1f1c477853a850b0eec1578635042e0acc1ec829500ba0bb40f3874d04ae1514357929f095e14ea12bc47f07f619c4038411187b20eec1f98111005a079c15791b1001600349b986230cda00dc305830b252a095c2418167039200a414285cb14361cbc399447f87f611fc038448385660be223fc0b9255a2212225cfa51109105e23c85c71a560bdc26444158b6e24ac12243fda76e3fbc69543e398c61c5a1c7cf5b123a01cc3a943798a9a0de2185c5ed256d0c162db90b6850f0a1c5a5867516f50a1e338866f1691090637680b915350476241811d0ce61f6a08ecc0d17f103fe6d08ab70ce22c9a07ece411649) (q (ReplayFast.packedGroup 6 0x48b49ab8602835f0dc40cb841906aa15840b084210c0218120d3c7531a560aac02f82a082ab0dc4095812919ce04fc695808f0086119c20e413f88c220d4036833b01421494300408f9fc6065c1aa8371021e04fc7658e8b1d8a3af46c6843d011d04fe0cb835506e23af41b880c309ae3b2c21f8ec481b709ec06140d780060ad403d913d000a14e415880d7032e0d8406540d7856a01ec1e0804f000a037c50082450e6a09bc1048d368197065c0d784a7043e032c5448a871a7a16ac33790cc81970ee49678b0480f7015c00182b500f61832047c48d0db101ee93583c101b6079c0aa837f01ad013e09f80570782000c15a81a7032e001406582b106de1cf4027860d247a49ac61680db03ce05542be90c106fe023c4cf807a84bf04a43f98315144904fe15a8003034e44f415881af056a0ac40028003034e065c89e8361247a04fc586836f04e20a442b0865704be09d413b8dd7041e19bc10f429186962bba138ca7b10f22dda10fc21f151d097e43e80c309a2094e536821f83e62c2a107cebf1d9a12346c741ff863e4d320d3c2b1247a037c0028003056a069c7f1824506de188413b81fb206234ba0fdc4650cad069e7be81a683c30784581413f88a6000c09f8197227a07860f98a64827f0ad458140d781ae04b2002c13f0d560ad40fd9073000a04a47d98b0300060ad489e8b0d0d1216840cb8129041e0ee45828b0b028a07fc44d8837018620fc4218cdd0fd21d2c58381e10a8213ac27f420f8d122a24547866f202e2a3c337910683f704fc839913d00060ac415a81af832e129c0f9835b075a299452d829114d904fe00182b5000a04ac09480570c1a035e1e080cb185a079c304806d0fe5001600182b5000a065c8398f7d0c19001600280d7027e41cc63d811e827f04fc0d3c003056a1832027c657009e3b8209fc0db027e032c06b8609020a04b209fc0d7078244b406b800500060ad409f8c7b20e6183209fc005023f030c32b827081af000c15a8057227a035a002c003056a001402b913d20e6065c06bc16106e2324a00fc1a7035e344a002c3c10196000c15a800501ae007c09640d780060ad406d860c803f041400f86090c19007e0f3860c800b000c15a85c70d5641cc2f288e5032e240c1068431000a04b425f801f030e421c1ef83271925007e35585e5056a23940029073041a10bc08f82b1245a10c400181970b1616141e0801f19260dbc1638d37067e0c0c129813f04be014200fc6ab0bca0ad4472800520e60834217811f08620f04065800303f6007c140804d220211da002c0d7000907ee2e390730d560834217811f056248b415a88e51206000c0cb85a1227a09b40fd812c841b342483341fb872210bc25f872f0d9607ec1a084a7041a2c1443c8a60841b0eb410683cd22b62b3a106c3ad22ae07cc194866f259e2a4a0fdd3751fd242ea00fc58b0b120f043f088a506de1c94833842f043d00162c585890782032c1368127142207ec3f940038006002435580090b6e083417183c1003e000c00280cb05820b7c2378c9b041e10c408f8fff1166166c18142df8c3644548149066858311dc23a83190862166c0e881cb06ca348c4599069060508360018009003e44f400282b1056a41cc18d86c50686083423b8475063248b4110420d856a0014001801f00120c6c17785c705be0f7c89e86ab068605345869073041a497432886170c3611bc2188493025a12fc39786cb074e0b045448b8b073a2f2a1d3ca8b171a2f341ced1cf11350b061ce82c104c220fc0a0874703a20d0437a439d971214fc2fd431b92060b7a177c003000a0ad418d8003056a002435580cb000a348c4cf8027026a0e9a106c2b51616002489e820d05c7002400f82b5120624b210fc11f05020c849d4411f8632087c08f42d18b5a215200fc003000a0ad4168800920e62c9400f8bc717aa101c32b85551e02102c20d8e69083239c40058bdb03a217b4803401f85a2007c17782d1001244f400185c522e62c9463d8b2f05c62a4420386570aaa3c02171cb4306ba0b8a177c2d1165e0ac4002800305a2002489e814d0b8a45cc5748b191bfe195c1388e6903a20d046398b4285a300240019073018644f415a81ff05a229bc53283ad09a230f2168c003018641cc1688b2716621344203848685a30ad4001913d018641cc35581ff0b42001415882d11a66195c138887518f62b820ffcb0d14c20b44581401f84c62cda001c2b500062c2c15a8003001244f453082b500062c34004801f0bb6159c32b8563000a0ac40ff80df025a0e7433682ee873b126400442ef8b6a0ee416b871110821d2434f8fe30d120fb43a941ff873a0ad40018b0d05a207fc5e542d189a21a4a0ffc2b500062c342da839d0012007c2ec87350ace195c29c800505623e3c35c883f03fe1d1c48a86fd27c21bcc1a086cb05a2037c65d812d17ca0aac21442d19756191c5c440038012158c89e8003041b2cbc1688b368007002415a913d0ac605341e08567073a007c39a82d70bb6176432b80050562109413d922d041a000c136827504fa27bc3f083ab17ca0bba1d5c2d70e4a0e8c25b8cbe85df158c29c82ef088e11cc35a8fe90dfa1cbc41983c90f660f9c1d583ad1532101c55044738c56230c4924447a67e19249a08924800709ec169825d025a12fc039843b0196) (ReplayFast.packedGroup 6 0x14fc16f42098dda087a074c5ad01d105661b181588347068c10440938ac6024a0d3c3cf034d006e0fe801a81af0fd406b40d1879e0342183c3e507890bbe09286f685d306e469642e3821e128a15fc38d05d10ae61ea8380855b16e47dd803f10590a2615c8003057d08662ab80c2822f08646e481171aad0866091904a821707dc6288a6481cf03ec17c40dd88aa1bd200ac6d7088217041fd807103e20be43fc801504060eec42087890ce20acc1b182c70512166410b82fd0f1e00a41b08ed90ae6198c962401580e200541fd4085810a030a002c0e704320f4c3e4819701ba3d9c0a085b9000a231403c8a0507fe2832002c47920e63df43e480dd1ece01142dc83bf2352075416b8257027215b448e91ff071e042c7e09085000a42da10cd1a9141d039e1568a0b032e1f2406e8f67008a16e40ea907308f20b8c16b8219145a25742b680e723fe19dc50f42e38f92065c06e85b9118a01e48398539055a3d9c0a08a05141a0b7e1ff85010d7216b41b987e9226d0ab60cb8f7d0f9203747b381410b7246a45178a1d043241cc462853900f2295c1568a4a81cf030c26f868d24a2205c7c08c470ae2150c40d87cf10323e0c55889fd010a157c22b8af5080e3e3c57980e714bd06de16f81b7014e17020dbc10f007201c422983fb036e110a16fc2a907f6114c05e91dd00e10b562f38004843f087c5b242c5a0c2006c4c340a183a2324c0cb4017801e005c0504269886609a20aac15504d50a6e326864101b50a362479212849b13ec53f40a9818602a441e8908846f188481842338516263a044c0890185023e23a808f018507b61078d890916362a053c0bd07f6029c2e88071075e0edc2d6834d0d724b3c16a88c10dad029e163836307f6092c14183af077e075415d89eb233a1b5c03884530e3a16b447f9191042e20fc42082c105fa1fa43c487d702821ad4521881f23fa030c05a85d5085a07b42c4906719ba029c2b9422b86b2153436685c309c1034e1e980d281d31ae41624047806e011c13a80e903b202ac2b9421985ae41cc2b685c507ae0efc3898f670b76075423c8257181247fc126891d06c64d1a0b8c361259d044e20a87a307fa46ea075ca01032d034e1a786cf1c123e4c41485712511033e59d8a39131502a66898de7089a37ca01dc40b27a1006e0f9896c802b1c0c2e04009803611042e08009055e0a22004c01504060d5c01d85d107ae0024344868d057a173c39780710d960862004c00900360be400a820306ae0a0c01d85d106ce0ef405480cf02361a8c40c8f831f6201c2054c2f904060d5c6df936b01523b2c26f84d90242030c2298d8d01a60a6a054c65725e20a6c05780a9050243a46c881211d9d033e6e08dc305ca371435d807080770a0c1168699057a0b7c1ed830704ba173c97283f10075005612e8369055e005414485d1045a170406782bd07b6173c972803a819f0abc14480150d32174200ac0cf00120be40bc80bd183a16f42e0822b0d96005415e86e70d1a1c6442787910e920a3408d86a2802b006c00482f9055e033c0bc85bd05be0da460e806b0f1e48b41eb9347058e002c00a87210e3e1b2426680eb0b3a14746818117022633fa067c009055e0da416f83bd019e08cc0ac80bd02fa05d42e0807924820af43c782370c664d5c38f817102b6166c43281d90fc108ce15785d104660b8a01dc3db0b9e00ec2e042e3855e0a24116836905be09741f585c105c6173c01d42e3855e0a2434c82bc819f212c7c1801b019e110211bc23706663e842fc85ed0bee180c15e86cd0d1a3daa0acc2c707ae3a02067c0711f1e0eba01dc34d007601c200dc00911d60b7c1de8239004205648d98f951d560da403c80cf0b0e0454485802711e2072400d8067260e0b2c83591f485bf03ec00482f885830eec2a942b58ac6072a147c28f0b6502c605883a281c32c74070417ba1b602f207ac6b90a7e461206bc36502f5032e04680f4811f023c06580d6856317c43d242a7a41e1032150c3570de90a461ab83610aed09ee5748b37168a1aec2a6919e84e314e486642578b6e11e427b40fd81fe03f2120c10f23660f1210fc25d04821f4a0d1c1a30332374a104cd19032234a20a1cae90286095a0f3cf6d1e8e1a6c7b441b18e6e1ca475441af8ece0aac39741a7857a175471f86dc833b3b64765848f1b1905563288c9b0cad04fe71a8d69032637f206bc0d71ab9037e000866b1aad035e04780cb088a3542065c4511475023e6ab8f3508923c6203dc07b0362066c715407b9daa0674709404f870604dc6c0401f803e39c2002c8c51f6d000e001807b02aa00140cb80df0b6e25ba002c15501ae0ad4001837100f6171c02780050562069c065812b0252339c09f87f3054e023c2f190850e3e1dec19d40cb834e035c03d913d056a000c0b0835502aa17b41b880050a720ac430291191a5e09d43148fe30195069e06b807b227a0ad40018355000a14e4158865708ca21640654155856a01ec2e3804f000a055432b86512052117c2fc85f720ce180c39a85e282ab035c15a800300f6013c00282b102aa069c0d780db88e2036a0d7c2b50006035c03d81a710b2065c1588005009e44f40aa922d06aa0dc40b086051a5e14943008226834f0ad41588003000a013c03d913d01ae05541b881af140212640d387350cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x19c465481f115c62c7c53391a90f922ccc05a8283051e2cac24d80a51a7e3ff46b4428f86c21b34197854d06fa1bec133878d10650a0e01d8a05075e195c3c7849b15ea2cac1e9832e842f085c1578ace842f2cbc598803b140a05dc4c6821703e2299a10bc177131a0ebc8d487c91efa2ccc05a88b1163d00ee597803b157205dc4c683af16621c0c33883b715c632a48f48b1f14ce16dc2258c89066500ee0bb898d075e0ef410b873116622ccc1578acf0d322bd41eb83670b8e0a0c163878f23d2299c1dc8ca9163e22e423c82d7066600ec66190e30f310a0e5998acf0d1a2b8c1cb86c506ae3b741898ee8842f0ebc15780c7159e2bd41168699166617241ed91e325ca0e5c3628eb282ef2cbc0158ae300060b9c55c402b842e2c141ae8b2f00062ae41d78b310ce205dc58f9191005602d405f8fc314cd05de1418acf096205da141c217160a2cc41ae800315722cbc1e683f710c62c7c0118a66842f05dc00183af093a2d6439883770c860acc43b868301fa08d45678af5045a3ac20bbcb310506299c0bb8b051666000c55c8b2f2106085a141c3af02ee2c145978003157246743e48b1f016a19cc59883b7232221043c49195042f0acc567417796662cbc0018ab9075e0f941d483cf02ee299c0118285163e0d6c33988a10f5e1d2442b892d101a2caa0bbcb31075a0f3c1d7800302ee2c7c2db81f3140a449c4538b2a82ef2cc42da8ab90cea0e7206ec73511b9029e0538b4281770ed48e340a780062b0424282b3014e129c0cb40a7890a000c34182b3002a19cc02b865712823cfa02bc5670d56312c472401580e2015c05d80dd06ca029c1f2801500061c6c341873d06ba3b9a06ec0a7075e00540cb80dd075205c206ec00307f5029e00183fb00e2000c00a871b00ae02ec1d785ad076e1c44420878901ba0fd40bb9195014e0a3a0bbc003002a1c6c1d78683017a05da06ec015075e0edc0b881968177037405d835d0006005403883af0b5a170403880ff0dba03da0d3c645277105de39e86b91ef244247b440dd802a015c00180bd014f1704053817708a611041fd89a71081005603880150b81014e2008fd6802b000c1c7800307f60ebc2d6800307260e1c38888410f120e9c0d3828300ae16648ca8217016a014c37383d10e0a174405d82c706c60b041dd82fd002a056c1e24053875e16b40018393070e1c4480b80570726000c1c381a7075e16b4388883910821d243c48599042e0eac1dd830d0dfe092c02982c3057a1c141ed802907461a2441f874705061ae458d85cf19d60fc414f872f01ba0bf409485e90c6e3cda15ed0170d1a0af21e2c3bb0e0a0f6c7cf8033074612bc7c6862511e61b042ff8cce87570a0c14443a7834e0a0c1f28288834f0e4c1d785ad000602f405d83fb088219c43fc883f108a1fa43d9873d06ba228401586b9034e07747d5439d86ba03da138c1c903960d0413843938046015a1c7c67107f50e1e1dc83b714b107ae35c8b0c818f0ef43bc4095838e025406383f10bc906c60ec81d70e59032e45486aa818f032c06381eb036229945378a61075a32a4536435189b219bc35241f98b6222320d8c0cb018e07e44b640c7818e07e40f580cb012a06c42558351016a071c1c38079071b3374355438781c207dc586834113e203d456e86d106ca2bba1a8c1f901c20d441b28987130a0f2c1c0c2d113290d460fc80e1036202d44c183811e2506ee2e2845d06a106c60fc81c7037602540639129038206c439685e50212109a1c0c76f108a253a1a8d1290a5d090635c8994818f07e40f581c70382031c036809f008600f41a881f9018e07ac06581c70482299c036809f00860e04532834b09023bda1c0ca6700da027c01e804313161204780863f220217ea1a8c24301c212041a88c331bc90d460ee8c331b250386070898c8487262c0fb8b02848330cc53340c783d603040e381bb012a44a43538657018e02020fcc1eb019602540dd81c70382026404681f9048244a40d8896b04860d0c06086c5060f0c1c1a88efd0ea23ce21a8c31524323c12183cf251de6054c78e42db8b8e2b1a121cfef048509060fc8095037609041b586df012507e604a81bb038e09040fc811512d61794049871f048704047d94241812a071c47241f9811a026404a81bb038e1aac894934912d6040462b41eb812a071c83941b1a69222d41b540e183ee2c12065c095094607042dc81eb070e3eec0e380c92252032a04ac09506ca0d9c0708099040103b621688fc81c302541b38365038e03841a88e3f036230cc1d740e181da02541b281c70d8a1ca47a9875508d23c9478292191e71025604a82f901c20da402b40ed98660c9c34340e181761b7403882d1075d025604a810f01c2043c01c4095821e0da400490ff012a03b42e881c103f202f4669822d1baa09046bf81dd08810906087803d211e0b6c6dd40ed86d200240e081d5077e408412190a50042439c2c285830b1201e49d280ed07264c9c05583e9074502561b48009012903860e081c707020f9417c8241060e00847ca875900f216142c181b7022a03821c0c3e527e50dfe21e84e686e710f482b40c388ae030a1aac44f0185021e04380c28697134c061433f8abe030a199c4df01850ca62a580c2864f1524061431b8892030a18ac44501850b7e0b5841e843f) (ReplayFast.packedGroup 6 0x16dc355835700de01fc09e41858056065c15785b70146280435587070e120b5c1ab806f07e206145cd88e10429061601b83950736065c2f6842f0ea61ba47c89029066e0624697413d84ae04f40c243578b8e16dc364841708b242da125c24b123d0c7609e926086131434428850f0a16387215ec56107190a1e26582570ea613cc2fe41ab821e06aa13dcc330075084e32c83448043008403c41e7807a4802075c0eb1615078e3ac81b680a3043c12180511605052e2e386c9212e410205dc8350175047636886cd178503ae0fb8a6c81b30dcc81d837e81ab147c25d85f1042502ee424833a80a30f9453284a3032e07f44c5402b823a02ec028802b01d60a1c06a80d921062ca206cc0bb01aa2994015805101d619c406c411d8176014401580eb0ce2035400a849d23521a2434f88191f061fe49508a928177014401580eb0ce20edc143824b002a320c42087890e92465405d80b50f92047424e86891da504761db8c8310821d243388789232a3b4c3468a7081d7000c06a8ab70056014433780eb01b300541df87b90256049c8d4800301aa1a0c159852310a60fac1f880d91db6195c1898a3e81d70144015866f050e00540018387190621043a4869f0d121a3424e8ac280a3014406ac015023a2802064c2b114e501ee482885680a301ec028802b050e005400180ff15822c9c5ab8785103203245a380eb16b20f6c46c81e300760fcc40583bb15d50326346869e80f701440158287002a000c07f8a6f077e1ee48d480c901aa2d1c346869907c62bf45d88b3880a3000c18e8683002a014439883f100560acc03d83130296079c26a819706c203fc76c41e7829600540288731056601ec189831d0612076c1f881e704f6065a0f3c003002a073c0e485631cd20e720a5c01500a21cc4159807b210a0c4c18e80030d060fc4015902f0eba03fc0a5407b863a01440f383f10056005400182bd06ae02640cb8bef08d601ea1abc6830cae03fc7b142bd9966065c26a81c90cae39a47a08d6303ca3c2a08ec0150b6e1cc41f882b30006047415e82e6863b00542db80510e620fc41598003063a0b9c08e431d802a014439883f10566000c15ec127025611e48dd8d2b057a0c4c6924309863a29bc02881e7002a1cc41f883eb07de0acc0ea87b90b720364093812b061234bc32b8313196613540cb4309a45a171c29941e780560a1c34680ea823b0e4c00a40eb802a1cc45a3405180560a1c00a800300a21a24346849d16de148c50090a115561a0c08e8bfb14224742028c01503ce171c07585e506ea014409490f880a3005415985c711ba24140cb85e5196a0c2422f846500a22d641894051802a171c46e8197061240a430e85e30b7216141ba84c505b636c4082812710ee058445a8051004d0c266b481991c6903ae00a80eb16b246a41848657000600542e388dd0bca35a404481970ac60e3c06d8e69083207241b38db08613005409485e506ea20d482042ed9282244a075c657002a0acc2e388dd210a148c85085e508320bb42b180eb011235a400b92971c6a06446fe42ed8006097c1ce41e7802a079c07589050611079e00a802b00060bb409585e506ea0c2423584670f321a0c0f343098cae3db2176ce3b033235c2015c02b168509ee1b082678cae022469f40d9819200547b381d50566000c6c28c6b1cae0bb2015c0d900562c94143824b0cea46444208789017600541db8267016a1f2453640d980062afa015c0150b6e00ac1bb82b300062804644847907e2195c1ab8fc105ce421406c40f5828a014a015c02b074a0fc400a83770b6e0acc00185c708f203d452688c50af2195c16b835718121adc17340f5874a00ac1f880f516860e9c43c803a81eb00542db86ab0a7246741bb82b315462aa44628361153e0c2432b82d7011216b48668c9106ae095c69f866d210a40c4643402b94160054284919d06ee2d145368b43074e1b3413d80f500550e9e1b08a0a874b280400a439d81b60e3e32284bf08760df69e6812c865f2894850428785662b54159828715ad036606c90ce850f0cbc14380150e620acc56c4287802a0acc0018287155a1c0c1db8ac5071e0a12143c0150566000c1ce8287155a2b3452d9191017e112c41c8841123e25047c0874906fa39dc34f83a515a10e7600182b3155a005419783f1056619c452d87f910821d2434f8689072741cc3a985eb06af00541598003237604a43a98479245a0af4697432f802a28041c98357065e0c3400a82b300061a0c143839d074e2d3c3818f6916e6195c23588770ace35bc0c38197033238e21d3c2b306ae0e4c19780030d060a1c56886cd000e3da415890e4873b0acc56a4393865e0c341598003002a17142b088dd0cae1a0c1438f6886af0acc001832f002a0ddc1438683061a0d5c197801506ee065c001801523520e1c1c7c17100750d5e2b386571ed10cbe1598ad6861b179400a42e79f821e8a171c1970112029417182e71a8e123c6a642e7891a12446ac42e3832e022405282e319fa122c67d42e3814a065c0448d00858718049db8846857b18d4867802d0f310a0e2dc8282851f07c45324283804244ac03c4217885a28ca01dc177131a00ec1d78217140a0b8c070c0e114cd085e01d8177131a07f4582403b96622cbc10b8ab9076e05dc4c6803b140a0d8404183af0e06)) (q (ReplayFast.packedGroup 6 0x36a07ac00d0056000c53b81e102e2029a078c0150ac200340c7802b1dc2431c1b7812506e103762408ef881670e1c15b80b30b6216d454340b38e223e1419f88570fea433204cc5b91e65006600c800d0056000c04c8b0d14c20e1c07a81768133000c00c8a77001a007600e80dd14dd00760f9800c80330264006800300322b040598aae8033000c04c801d001a427400c8aeb01bb05c40bb4019803a098c00180dd0cda006407f40dd802a007404c8003001a0d7c06e85b9031e00ac1b881e90476393c95c8e4c81bb0034059c16f02ed007604c801d02ed026600a803b01663f0c05a8229028216e479981db0a1200340c7802b000645942b680dd06be102404c8ac11462040c56b40dd8056000c55982f5161902ce01182dc813300ac00a820514dd0076006802b00062c2c5598add0f3e2c32006c00d00560264015800d002a007405985d901b902ce00a8a01001902362db82e7048a0234465409989620a22046c30b001610ec3a9401d802a41cc006c197001a0234059801c80c70b847ee832c803b04a41aa8003013204ac135804901e20074031817d2299018e1aa8129002a02640958003213609ac024812d07ba053407880ab03b2023c2f2802b078e1cd446d8705269e018c080412d80560a22080c02b020102660158289020e04b404c82e304bd0536095828c82530c8c32b40b3832e003404680b3002a159c094865701b6227c00a8563029904a600a85670cae005409486c50b72000c0f485670ac621240598397044104a600a85670ac62124059802b000609c410d843b0bda483c111810186860882059c02b051204ac05982cd021225aa059c0150ace158c09481bd012a0b447d19088811b003400a819700060b1c1b28101013202340598563037a070c060818905a21a0c32b82dd050b3cfc78492191e5102ce046812b025200540019129026202cc4b5859b08f902ce1b282c7016622641c8838925ae06d49464101832e003400a828505da0d9400a81cf02f202842cd813105b60d940e780a102b605f4191810085db065c0068365002a159c2b190cb058e00ac32b828901b60b461ee884923864222080c849002a000c138843b0b8e0d5c32481010ed60cea138c07306f9086e0018015107a171c17641c99e7e07946b041c58d9a39dc7bb86f2801b0cdc0cb81c9001a0b740e2420f85a200ea0e2c1c5038e00542b181bf0a720d0401d821b041e29a45378bf314bd083e0018271196e2ce45608afd0da2083a138c5af0d7209c210dc02b00062c345838a6115de0e1c2da86d10d721be4757821a866f072400a802b050a0daa006c00d032e005401588e5224e0cbe625828880af17143b28d070d4d00360e4819700ae0032196cd611ea20c6c794400d80560254006841b023d015e00a81970056015a191c02b002a015e02b8288801b00340058d230396166c1b542ed801604141ab42dd800603f2058c0b10b3d0b0e0508e6904d507260cb83230392026409582c30386030400a8fbb00061a0c32b802b05ba0cb41768a6485bb00ac9998ddc8587026412fc02b002a097c8b2414d829a00ac001868306861b141618f648393065c1918015066e159c0e4865705ba036a0e4c02b0512065c19b81c9188600ac1448197002a0c8c19b856700060cbc2e381070a460d5a197c19706460cdc0158289002a159c42480030bb2041c1978357825a0e3c5ff432f866e00542ed81970ace195c0018356839300542b3802b03924f4c17585c7020e19148058735065d0d5e14281e91a5d0b7620d8e6905b90cde0cb8323066e0d5600a85b90056459219bc1cf014204d40c6806f000615ac0964323832e0b8e0158289002a158c4728c4b224d0a360e780a104d604d491a411d823a1a52107c78306ba24a20f6c20f051a07b2161c02b00062c3415b8b610ce215ec592429f828a051c52e424b86e2195c69f42159cc6379200fc01f1e0e3cf40f28d5e803f007c77f8c9f1a9d007e0a983551ab5006e10a824b0b6e0a7c0cb801f0036007c12585b7053e085415483d707760d8c86580a507e6176c08f42a9a0c2261a00fc24b0b6e0a7c0cb8215024a0aa473184190c5239a406090cb190a0c8c00f42a9832e000c01581e102ee120410c80891a9204ac34185fa824b092c2ed802b0b6e0a7c0cb821503c205dc24082a9024a149470d8191033210e46f481731a9d0aa60cb83191cc639a406090cb03460c8c2594125832e07842c38eff1dea48c46a78f1124b21fcc24481251e2a123c6cb429f8496158c497829f0bca00ac39a429f8496158c0be85850b060d9429781cf102a01b48ea424b842a110400a82f903e20aa436b80e9801203a2115cc1d05d618ca10ac5b9002a16ec2dc80d7032e162c2c482f903fa00e40ae84530ae603a4137826d05c506261b282c70e020e1445d418588aa0a82088c111032208aa09ec3c31a6d03a6087817a81a7156406940b982c237da02ec5390df5014e36b819714021cc4507802b00ba001438a8079141a27a41dc8a0501d2014c0a489fd028227ec60e85bd0f3630da02ec05d0dad01fe05c824a80bb00140cb85b70b8e1aac03f813d05660b0c1228fe312de182c185907f1cd60dec14f805d062d04f603f81970b6e028c002802b0b6e0b0c12282e7082e1d4c6df8d4280ff065c15785b701461aac01581850ada) (q (ReplayFast.packedGroup 6 0x42e00d856502fa04b436f88fd02163252096c73301cf000c00d80e70aca1792095c9410202264a094c34b20f903ae0758992824b1204069c24314c9006e09280d30036449a069c1250ac641cc001817d0252073c40a909123aa16e425180d3077e4eca094c1250ac641cc0be8095039639a408f4127801202fa092c00305f203a4001821082170d941b380030401035e76284691d6d02fe001817a80f71204782404f9326262c33780f303b60be4027897f01de1a0c05f8db30e62277c8d789bb001a0da44e1834d1b1d013e4c9898b113621043a4883f0e8e1dfc33780f300f6277c35c80d7137600341578369138626ac027834d045a4f8442b930b048e14e44c7807d244d035e35c82f903b60524130898f0ac621cc4e180d70d960a8203dc2f90e6201ea083c1971326262c44d88410e9219bc07983b9020e05c44ef410785f2471424e40f39326039607280f3020e260400689830e060abc4bf410793160ee43378743190503ce4c583b9190620e47c0898507a60c42072c98b0772320c41c8f8101ca03cc4c78be1130903ce344898b0772320c4208749131619bc07982f881cb1a34344898b0772320c42087490cde076c17c80e501e7144c42b402b86b200aa072c00d131e262c33787151302260c15786cd0d7603bc34180cf00c20a9c6d740d787ae0d9c0be8b7d102a073c01f900481a747a411c40ad89024a62050c8f708410196398924880c3266c3418006809f004c1dd82f90632018403282c9009e0bea032c0650776411449340658ace432a030c31905f200340308383009a4f9c210861b0e62084a030c30119960282006c00d063200d6163836307764d74160400d8f1e0be400682170069011e1c6932d0a2500d616383bb05ae195c01a86831336035c019822b053248b201ac2f910ee195c16b800d0a12004c0238731058e0f5c1b183bb05a6097415780ad01a601941d1920b0b4a09bc85d82850d6a00d49378633013a149c17040358492264c152927901ca39647858eef1b2a371c3088035041618c403040e581ca36a46c18d991aee18c466c806180c210aa072c49112ea27644eb89a503a639740ef868d057220e2069d22d045502b617c801310ee011c1638363077643ec13b851d015a00ca006c2c706c60eec00680d301c900360068c3706c60eec17c8877058e0f5c07980a10ace065c99f8fcd260e0c8416785bd035a4464157899a81e70d8c1dd90fb058e010496b851d03ae06c480190e11839039617c8877001a1e3c1b183bb21f6004c02382c70162035c13b851d050a02b66298ca518761244911400d858e0d8c1dd80ad01a6003206bc68313360a12006c0b10cae003417091d50ec601ac60e400d801a036a069cdd727a102c6424822a815b0be40098877008e1cc416383d706c60eec05680b10b16176c1d18d050f1e09ac236806d01a60aec61a883081a70abc61a81588163004c17c80b1055e322496f908702b102c61dd801306c60f5c16382f910ee1cc402380ad0d06266c01983a30162414415880d281630b1c1dd83d7074621dc398836301ae17bc15885bd25de03cc12d85c70161035e16383bb07ae0e8c1b18fd301a74bbc15d40ad80f20e84383839f006e0bf405686831336310410486cd000e0ac436040ad8502187c07240478e620b1c1eb83630776313c07793031782011c0138865055e417c16082fd015a15cc3c7815924160e0c2c4859105ae30d4238922d0c6614ac158860680270be42dc8f670f9247a40a08197002626344ca86b9043e034c4c78985118a0b5c0ea83bb07ae0b1c2b990e301563e6a009c2f92352277c4ec91e9032e15642d582f913263d9c0a085b900261ae4337870b107e1fa41288503131e2314240405985f2016408380d7036e002403880390dba083a083c059032e114c01d80710b62170433783612205016617c87591efa05ec8324017802e0162081c5b70f7d009678480251e7d0406199834b164903c607880ff932603d64c5866f132903c6085805101d619bc58640b398660382053d0bb0ae5016677d8f1b00b23562015c33f003b1aec68840198d9a2ed200bc017243248c46a640179de207946a9401589023bfa006c1c30ad9000e00c801500562c1c0bb8019002a000c55d83a9001a05c459c4015802e0054355801d00560cbc39a401d861a005e00a856105ae005c179801c802f00341b08017003a00542e285b90bc60754006818f00561cd405383c306de173469b82970511029e0538016803b0074006802b04a5029e006818f00560dc200bc01d002a158400b8e63101211ec0ce8b2481333b2c75e81e51a7d005e00a8561001a00ac04c80a7002e0782053c12b00061a0c0f6409984ce003200ec02b003a0a22011c07d01b614940cc8e2503ca385a00ec00d06c200542b08657001a022400e818f005603c42ed8023014e227c00b824b01b610e404c4017801a063c00a812b002e0ab2053c00d0056000c0f080b3014d008e00a85610cae003404482d70b8a008c093812b184a1b2461090c48047005408386c91fc625bc5b8401d800600542b0800d01120d6c07a802314ee0072011c00d031e00ac0118ca1049624d40b940f5802a158432b800d01120d6c0c7802b03e603d41b8824b1d9604ac00b8941055a299207ac01502ee158432b80f51f8602640ae812b0872) (ReplayFast.packedGroup 6 0x35a048c16702e201ac1118243012a000c04880970216118c296852f0c6e06d40be807b0602441410980e1072e37bc27c8f2480f701ec978409182ce0244098806b008e091c11180950006006c04f80570082195c07dc05910f902460b3806d0122195c13d8f2281af08f474a406b808601ac314822880d7000c07384691cbe000c0738405012a035c234800301ce010c08a809f00d603ea08ac46902e2059c00180e70376088c0be8d0701f708f474d40e7808601b422e809e816702cc18a81531ddd02ce77c87511e3101ee32b842d02ce05c4111852d00f6186c872407b82ce02cc03d92cb012a11bc08f407b82e2059c111852d02720454023807b04b2195c396846e80f705c40b382230a5a18dc31e80b300f61b8c358865508de025418082ff07821d72059c16702e2056c111852f036a024c23786568127186c114407b82ce05f411193bc80a304040ec8fb4808f06c40808039036203ec120816704d607040da80930a32011c0b3822302e203ec0da852f012619240d8810104261a0c15780e70cb235b4371404782ce06c403d8047020204a4028407b82ce000c0d881010486262c07081b7021602cc03d410b82ce011a07dc0fb0c3e098412f809503620404085935b0d09042e61c825e81f7097c04a8167039a06c4080810b0072098c236830701f61bc404042618362040401c81b10d8a097c04a8167039a0404085826108da098e295834484c31b141cb834505d60c1a12fc1670362040412f880925fe097c0d88621020220240b3822302e2116c872852c84bf059c0d8810104d6185c3cb92270c9d09060268e64836f090407041038cae0bc41b28369012a06dc0b381030eca023a081c1671ce2000c05940fb8206097c18a80fa84bf3ae43a88ec082073b0c76492191d750026081800884bb0c14004406580ca0022078c0f10011085e10b800884b70ad4004405780ae00220ddc1bb0011095e141800884ab0af400440cb81960022028c0510011052e0a5800884a70a1c0044251920a0022125c2550011044e0898008848f433c0044245a0de0022121d1f3001108ee82080088473095c004409381260022118c231001108a616a8008844744a4004413182620022110c8e50011087620b8008843708a4004421391b20022108c5130011083e71680088417240c0044209913e0022102d1a90011080e638800884031cac00441f3919600220f6c753001107a6695800883c7231400441e196b200220efca010011076e7b3800883a746ec00441c38f7a00220dbd1e9001106c68938008835b478c00440a3814600220d5c7b9001106763e4800883373ecc00441999f7600220cac7e70011062e86c80088313179c004417b8d5600220bbc49d001105ce7f1800882e31714004416f8bb200220b3c5630011058e2b0800882bb171c00441578ace00220a8c5c90011053e39880088273179400441378bc60022096c5df001104ae2ee80088237176c004410f8b720022080c5b7001103ee0a98eb681f30d040b48141032a07340cb40e9993e3d42064d073001102fe7878d6703ca3d1205ec0090b8e1b241518752811b002423c85b70b8e023408993b71f820c2c99a409d848a0022042c0091ece0d8c0d04047808e002203fd147001101c6581866f1615017e291800880b30404095898a808b1db400440398f2e440201ac6bb1c02407a00ec05f110609aa004c00900060be2008c83d001642ca004c15701d200740cb847902ae014c2e580fb22ee0024169816721ce3f1c2dd893501f1002601a810f007202f4004801d008a1b5410180710b8201fc0088440808b00740048197021e0872004c20300e2170400481e3088202f403f83fa806b0f940ab401d83e2110400290628023043c02c4005806a021405f8005003a043c00880a50cae34846b4819b02a100460878035010a3d9c04e87c90022195c08b4035810a16e446280350a46021201ac085017e03243e48275025a04e413682af1efa00147b38141008a16e48d4801d021e0efc0ea83eb07e2176408d8035026d046e0878079029a48f40ae90dd08d6046c43e403590ce00d460e84b921c20a6a09ccf7d1ece1f2402281352006061c83d8d430f1e00d423841278562454a064c0850b721aac0ea83bf021e007404287c91ece46a42dc80bf024e04e4064836307e21b1449883971ae503261eb91d90bb204dc43382c7019104e609380bf030e043c03c8085000a3d9c0a087c9008a46a400e812d027217641f8814d029e05761b08d1a829f062c86e84610d9105360b58aff15fa087c57a4139810a043c15d83d90b7204e4826411b823636da096c8530109049e04285b9118902fe0d58085821e0164087812c803b043c00e80210106014a00ec085010e15940a78539021e016414880830ab615dc31385ad00390216042814f00fa043c041814d032e3df405f408582ba053c093807d032e021497f92270c361084854804d190905767be80bf029f043c2dc8083029e001209cc3f1214104de02281631d1241ec09c8137066a4ff4198859f0532438c33490ec829b00841b38824825b02fc004821d0006170417c845304064bb4038410b8c424152076c1f70701039e073810b01da04b439a801b0aca05f41eb84d5144e2054048809702b222ec16682bb04720592096c3670e6903b600d856501d9)))) (q (q (ReplayFast.packedGroup 6 0x8404a8033007a12ac97e814b0156066c3aa864500ed00ce064813907de084c03d804b012a01840cd81950eaa00cc7fa406182f6162c2c4813907de0fac03d804b012a024408482a3052a09141d188070eaa0184049409182f6084c03d804b00064dac4e880f301220914236908503110246025806702f601ec001809513a2084c079813907d60fbc2c5810d015e10bc03bcff509720242030c72d199204ec06f403380c21a0c321807b00ee0f6414b86e50dc2236c07e803280ef01ec374406180f60abc374404f8426032403b807b0096000c4c780210dca08cc030804f055e03cc7aa407780f6000c010807701ad03ce3aa8313048901de03d8003131e00840a7824b035a031c08086c5207e1a0c4cd807681af0324079404f8192013a067c683019e03f46cf40919fea0a9c83e408f81fa368a025c07b0006008402580c9012205ec12885890b1609ac04783f1086207440e78135009a05940c68d050ae50246048807b0192012c5cb826a8123023c025c223009502062f892d28097012c32b820d02f501de0278f58809701ec32b845b0406084c02582b102a9012e31f910100f602040e7807703a204d40c6813907de02040e7807702f6162c2c4815d0192074409a81310f1e1b143298165009602446de828101fa125a048c265200102061f8813880f701ec32b807b0122056c108407b82ea01ec0ba80410846059c06b808080f701ec06b80c082eb05d41f88167027105d60b380c902ce0b0c0b380d725fd044635d83b30221056e32b90290c36083a082c1050475054e90b92210dc1051692280da8287040423c860703d904a62d885ab13b9045e0438d5c81c748040f4409384d60cf47fa400f885a023c237804d0125002e20589ef020204a418b91630216003c00581fe818b051452e40bf818a2cda04ec00301490266001807880eb389470b92191c3d01460f89071152a2992027c53f0a9a065c4ee804f12ed011670c848b1c4d002604c807500a205c40c0817f0012027408782d7041201140cc409d81c602643bd805100ea000c292818102fe002404e81670816355c08b80bf02ce102c19990610582050a08bc40b017e0ccc50540e380a2059c0018089010e255a05fc1a105820452004ce6905d22074026860901c6002204ecd131bda48c46f940518ada008e011809900ea1dec0df817908163e846974023813201440f68022808b01242508fb7182617c44574009a2c60022011c00300f215b40df809900a201143bd847b08320fe4158809d004602fc02c904f1aad02a60ae84c280a3103c7378b9704f2074c73581010d15011603a815107be011429282eb034e1cba022c07502a21c1400180990152059c28d8231008a2ec4028841a808b01240268044815301d41ef8151000602643bd840b0ada06fc0dc81790152189436082cf1f4214f2054c1510602093c81f8117035e34ba04ecf451ace48c4796407580ea0264054809c817f000c04c877b0816067405f82e9060102a605481672151042e24f8808817f1b1481f824e815301d404c8d23013b106c8b1809c80eb000c04c877b08161294024847b18f212847db85ed05ae01d40c381bf12c234ba03acfb70816059c290839907161fec609830300ea0db447340998006412406d8525098e036c7378e6b0a4a2124175827f00ee4ee416b82390216016404c818d04564cfc7a18d57010e40fa04cc0db0a4a39bc735884905d609fc16b82390216016403c81e1013202fc03b8135015206940cb81750516021c6ab410b81b614949dc85ed109239bc085800f026a04ec6978227044a09cc7e6410b81b6149403c8e6f05d64ee42fb85ed017e01dc6a1818d0042180c08540e99e8e3cbc9188d68816f06a4773401782a603a405b801682a703a46b08f3f24623ca2079c997132a03cc4b640e98cae072401981530326056c04e825d009206c480980e88363097423c8101063e04a20c9ccd51956186c361415b82b6195c784415b972e054c21b815b27a639a40928e631bf2064c717415b9cc603a60748f3e82a735346b080b78c36106430d80b7013904fe28b82388253027411c80491f6e17c42f688e309e904960cb8167172d047e23380c081bf055c0e6407d8816187406d407380e601f46aa83151ab501f664f831b1e4101ce79e8d5f24623c9a00ac9410029011e03e813e808b066408a40238042042a000c80900061a0c000865700b2372477c803b09024ffc13e8d9c8003016401180470cae036c03380a523aa390c0f381670042071c000832106023d0c16c8df31df24e7412640238f2e1a0c32b80230006016402281ef1012034c06e80e0808b01cc13e804480e7000c08a80238006108c011835300820292011c0590cae011c03981671012065c0118d5680e701640a78657008e05bc424843b00e60abc17b84c90cc219f431180de808f000c32b880904d6011c05240b380060452023c26b0102011c0368797087502060598080822b0b14626410b8d9a133a078c1ef01e1035e04880970082108c0b381710446084c297817d02e204b4111846d0312196429640918082108c0b381710446084c69a852e80f7059c064406b824a0382020c167026201ac0238247000602440208ef902160162020c0d7008201ea06bc0d708c6195a06bc16702e2088c03580950a5a14bc75b8e550ece) (ReplayFast.packedGroup 6 0x1e71980030dca00840c38e27009600644c780310006264c01c80070cde27044f383f105bd006601081870096006426c84690072009200cc6e50042061c025804f00a6047426c801b0031014e0918d26809f020c68e403380660312022c0030fc5006600c890e804b1b9459280bf023a0114003401592260ec401240118006004400a80a500230044023c6571ad1007e00d81968023004432b8f468023195c0f2801100123c4400f81971cd2011a00fc011001215b467180e905ae04fa008c073003e00440278f47193e35a2027c073003e3d5c008c01102e204ac0808e628023070c008404b8042014a018ce2903be04e4018804b1a52079471a8e631c35012e0188009013900c6018846b1c6900c6018845f1c6900c6694804b1c42036c0188003009e36e408c8992809f00c402d8e491c1e18e409180d88063000c02c804f1c7204e4025845f08d6386c7108d290916183c018898b00aa04647078e491b71013e001805902ba013c095858709121a0c51280a904ee39242318e0b1c1e08fc694404f8c2e000c02c815d08be11ac43587691a52383c3408277047e382a025c4651c6901264b88107138101064cb81f114e100f6354818a8067051c0a489e8805f1aec3da8eaf06f100b60a0821a804f00242b6401d87e204aa00dc15d004e007488a810100361164096401b80360b5c013801d005a11e40ae8101025a00cc2b6840b13de0c7a00ec02702ba04047f0801d00da00f40178461025900be001809e803b000c017802d003a34bc12e81011fc2077c13e8ffc805f040412e802702ba18fc30b81b30259009e0f6801b004e09748748040804f006c0f481df005a032402581fb004e000c05e802f084e34ba013c0c903f6000c0f4801b0192012c0ef802d004e00dc69780bd084d009e08087a303d2006c064804b005a009c6ec8d2e804f077c01381010f46012402781e904a6109a027c1e90036032402581df005a0404209807d0ada34bc33b8426809704042cb82370f45009e0ae8101004e0024096402783d2075c0ec80290cda097408087a30092009c033806f099607b40ef87fb1822012c0a78053210a08a2025c10103aa00a433687a308f2075c0ec825d0092009c0828114808307a40808fe10b2e036a019c00301cd00b6016922d02ba3192016c1e9055607b200ec25d005a05ca00dc0090191002e0da80228013002c0ab86570011002e0018157004207bc32b802101d6002c00d80210e69006e0ef80591e8d002e011800b01b6006c34b80a903da042c02c80171aae021c07f401b80420a22005c15d003a006c16b8023031e2124019800b024900ce00d80230066021c1998d56806700840708023036e00cc020836526e9010603c8987132a2fcc4c240338d8a3c346b281e50121007600d8079064e008c0e781cb022e00cc4248e7105e20072019c02308222f6c06480f500c5006e011802102ce096c00d81cf02060daa011c0230192000c01081ef0066008c06980eb0082012c26c80cb00f203840db80ff0a7e3d4c1908f508097008c04a81cd008202547fa907d02da21f4922864b18560a740cd4041800600cc04a8097004600543ee808104464ef403c80410612147c1224041810200840f780eb01a61364122848905ca147c07f8496806700cc21180410006008c064801500da20f403c800100420c9c0788f508067195c00a80230192000400180c1050a008407840238006055c0b380610046047c021880701c5008e001802103de055c16b80150236059c0118075006601640f48fe104ba019c187803d20f20bbc33d8252806701e46618ef91e3201ac28881e904ba07b406a8f44804701b40ab81671092000c0e3809f21ae00f40b980fa802b000c0ef813902ae047c12b802101d6038400a80d28043013c001803302ae00840a8814f035a01943628397077a04dc08080590d0603f47a44021800601ec03c804f009600cc0ab8077004202ac32b80230b7a0cec3628397245a38c42888f2a8043000c010804b0066055c03d808b011a022c019807b0562055c32b8077009e054c07e8419002e06f405d8284811700cc03d82b11fa6055c32b804b0dd201dc0278003018e05bc011808b00b2106404880b1028a3072045c22f0286074c0458d3a815701dc1eb804f0006012c019815700f62df432b8ce119be3d1402c80ab26d6033a03bc07b00661b9400180930096055c0578dbf26d601dc6708cdf019e01647a240cf82ba08e423c81f503e502be01981570cae01ec372809319c2337c7a280ab8006012c019815700b207a410e81b081271e7443d404f86d200cc1f881570d8a0e5c32b8f70804301ec0018020809701ec02582b30041012e02581df0006040403b803302ae01ec15783f1017a008c089830b1f3e013c1a98575087502461cb8f4280ef00cc030c1570cad013e08083d9006601ec1dd8369239a0abc951816f08f232fa025c2b30066055c02c82af01de033a019c07b0096000c04a8021009e04e410983eb07de03240bd85890066016403082af0d0603bc084872d05261b9409080fd011e363c377800680c30324001803300f601e4109804f00420184597853f14da2b545a18b450c76087c35c85c30d9a0f5407c8f9280c3136401d8b29164e2b3429f86b907aa0712019c17b0b16032409c83ef07d6084c03d804b0006)) (q (ReplayFast.packedGroup 6 0x16c37140178cb2063c0159261004a058c014801700da100c064803b0ab2004400581db031e10843cb8051068d00a60c7802b00220094018802d007e057c4088059040a307412a80068017002c01280290c6e1aa49a7821680530044005803d0d521b140148c1d27f640bc0bb40298022002c362803d031e01a43b980290581002e0c7800b008a00440f0800b000e16f4362400b801600940b18c67004a063c18e804e8017009400880730d8a16f40bf801106c60eec0c780050052002c87d4025831e0272003c093000d0046008802500762c345818b0b00e21ae494e803590821d240324025831e02cc020803b0ab2063c0088025161a3df456e8ab30ce20d6401a4041831e01040088f7d00cd01060c780b3008200ec2ac818f002200945868aef15661ae42d6834f0ce24332020c3c303be06ac05a87350082092401d818f002200945868ab30d724b02020c1d502790086010801e80030a3c00040038006010200ec15d003901460288000800b0014000406780060aa2032c3510001018e199800080b3000c87040499676000201cc003030500c60018930805f000c455402d800630d2015c003180d00a6001932e804f32a40004025a116000200cd0710001005e001809a802b020c000401383e20002008c1fd000100360fb80018006005400c801b1326019c072800112da043c018400180060064000801b0042065c00a898b132604a4033866f01ca004c4bb86b90e1620fc3a38e090092003436281a10022087c0b1898e8027000c00d898b1326019c3378019025200040108197002a043c009903f0e1620fc3a3817b02c6263c1bc89828023000c00c8021207e02e2000c0030002263c00d80190042065c00a898b132604a400889dd01ca00bc0164011800600044c78027003600640108197065200544c592b109020044024800d00d606840b082148023000c00d80190042065c00a801300dd000600d80110002195c001801b00b2262c4c98f3f0cde266c4ee802901b9004600180170032008400d80110a4e00ac0ed83bf002604d4012402b8cae000c00a80190042006c7b9806b0d9e003402440178032006c0108197002e0cfc32b8f56802f000c00a8019003600840cb898b1326005c4ee812901ca00ac016c977002626ca00bc0030036000400c8021032e262c10c8481002e266c43f80298032006c1048e6318f601aa00bc0030036262c24080190042065c10c801701823c0a00cc0030032261a00ac003002a00b44f38021003600a4009810712f900a60018015005a279c00d898b132619bc4ef86b9253a20fc3a38021032e156448a89ba802b000c4ca815d005a053c00a85f500360814733870500720c9424486230006006c4c589930cde00a4031806a8073000c4c9801b131619bc016814f002a00840cb81e10dbe263c2a682051eba3d3401c8f15091a36cc62788ab24ce380c6b78085016d00e60fd8f68802b000c016801504020aea00ac15d000600b410083bd029e399c34481e10c861b2c102801b0042065c4c5899300920d3c0328015046a0db402c8657067e31ec01c866f13ba26a4240822d1d2d00e60018077132500560ae8003003600b401083bd029e399c0f0864307b6262c032820b01460db47f4812f031636c42c584b9223a0b2c13680a1002900b600180191396000c00c802d0072271429f80748073000c00c8c33138900b60018019161a264c00d898b005a25cc44d88410fae20fc3f48079000600640168039135a01d40018019161a264c00d898b12e6226c41f87e9019900e60018019161a264c00d898b005a25cc44d883f0e8e000c00d898b13260064586866f0e0a00a403d89bd07be0b1c01c407b800600649a893e080f3271400c81eb00f100b6001801b1316006458685b1132619bc08781ef032e00c44e281eb0e1620fc42087e90fae01e40f1898f26223eac01689ac80f3000c00d898b0b62264c3378059015900c629c817a80330f9400c8067006201e200cc01b0032065c1af8067075a01e41e680030076222c8ad40798006006c00c819706be264c0fc898a80ef1cec34e401987ca0024110800300320f940f780091326006c4c5899501ea40cc2d8883f0fd201ec03e898301c206dc03f8079125e26141e5807680ff3eac29f81dd1b4a0c846d1407d800605744c9801b1316265481988450f6621043a4883f0e8e03d435d85a313020f840c2407b80060f940f7896c80ef0d2407b4019800600644c183e503de25b405a89930036262c4ca903310861d2c789803a8033000c00c83e503de03844b68985079603b200cc00300360f940f780ef07824c0c62782c706ca03845e0801920be21940b4817d0fc2263c06884ce80eb082c03c407382c6060421a406f8006263c4ca8111130501ae00180210342000c010903f0d8a05846fd406780062652028c051032d018e1b180a680c30084433405b82c609a202ac0950f81002e005929680a7058c5c3404f82c6428a00cc0090031012e001802103dd00e600187ca8063000c4c383cf132d009603f86670355008e001803102d635140f88a5e8033008c0e74007800e012c0c8814d0131001e00186e50042061c6308c5f009600640028007047213a4064853900f207c4020872314bd001e3728021030e00640038005051e012a00cc01b00061b9401081871316) (q (ReplayFast.packedGroup 4 0x5c0098a5d0d7a005468b92e91a25005e008800503b60a7a007c36100220f5c002800b077630dc1b182c7057e4cfc98383390c66446400a8c190531001600280890046002c0c7801900c6195c6ab40058016003c0088017029e00140128011002e053c002800700c20ac4163836300460eec0c792df1fa6421c17e8c1d243a0cac87a402587760e6c2c4803703c6001c1b1812700c10016008818f000a0582007c163001d005e0c7801702c2008e0028010802f017c00b8025013200441b1818f25be3fcc011402583be063c008801725be421c01282af02b2008c04c4025802e063c01792df210e002c02480fd0d0635f4680819f1b1d005e00b80890016011a00bc00b031e005c696820e802f002c00b804d041d005e0c793a300a5002e0c7802b0022002c0128029002e07840168c37000e49840b18c66805b002c0148025031e0e5c016813302c6011471881911bf5005e0058029031e005c0228033026600c41cb8f7106c2015476e40318052005c0c780450016026400881db006100ce00580990022076c0168031986e001c0a78022805b00440ed803b0ab2002c0c7802c802f004401481db007615640058025031e058c00b802d872e00cc6fb4017804a058c0088213031e00ac0088029001630dc93083bb004a005c0218a130596) (ReplayFast.packedGroup 3 0x4001800513fe00240648001000600145858b0313fe012c5308b0d006a226a002c001000a012c00f4005801a29b453788bd004e000400689e90012032453240038042000600a8539001e004400281db031e004c00c8a5f069e001c0b1803b0112018c00580030d9e017441787d10186120400d800080170224008800b029e011a003c00f000a002c008818f000e061c0a781a2802b003c008800503b6002c0c78c85019200e401d8559002a0124341808e802b005401d855900160014649800f190a063c0c3858500ae162c00883f107d20db410388ec802b00140058011003a324a007c03b002200140ed800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34610 : (runProg 6 (evenMask 217) (s34610,get4 s34610 0) p34610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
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
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h79 h80 h84 h88 h103 h104 h106 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z796 16),(R (R Z4927 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5843 u106 106) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z7285,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u20 Z153 20),(R (R Z4123 u15 15) u79 79),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1146,Z5122,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6422,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u120 120),(R Z7560 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4426,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1357,(R (R Z5258 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2159,Z6726,Z2159,Z2159⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7748 u52 52),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z558,(R (R Z4770 u15 15) u79 79),Z558,Z558⟩,⟨(R u29 Z1477 29),(R Z5579 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R Z6951 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z930 u84 84),(R Z4972 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1763 u106 106),(R Z6000 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2554 113),(R Z7369 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4196 u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1183 88),(R (R Z5176 u106 106) u126 126),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1957,(R Z6540 u104 104),Z1957,Z1957⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7609 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4593 u106 106),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1393,(R (R Z5279 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2222,(R Z6773 u52 52),Z2222,Z2222⟩,⟨Z3243,(R (R Z7775 u64 64) u104 104),Z3243,Z3243⟩⟩,⟨⟨Z574,(R Z4811 u126 126),Z574,Z574⟩,⟨(R u93 Z1498 93),(R Z5633 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R (R Z7015 u64 64) u104 104),Z2329,Z2329⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z997 20),(R Z5027 u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1820,Z6084,Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z7494,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z268,(R (R Z4219 u15 15) u79 79),Z268,Z268⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R (R Z5220 u15 15) u79 79) u126 126),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨(R u103 Z2023 103),(R Z6604 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7697 u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z459,(R Z4670 u106 106),Z459,Z459⟩,⟨Z1413,(R (R Z5306 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2246,Z6834,Z2246,Z2246⟩,⟨Z3319,(R (R Z7804 u52 52) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z605,(R Z4847 u126 126),Z605,Z605⟩,⟨(R u93 Z1531 93),Z5701,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R Z7122 u52 52),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1116 u24 24),(R (R Z5062 u15 15) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1853,Z6288,Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z7534,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,(R (R (R Z4247 u15 15) u79 79) u126 126),Z290,Z290⟩,⟨Z1329,(R (R Z5238 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2050,(R Z6668 u52 52),Z2050,Z2050⟩,⟨(R Z3046 u124 124),(R (R Z7722 u52 52) u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z508 u106 106),Z4742,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5460 u120 120),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2273,(R Z6869 u52 52),Z2273,Z2273⟩,⟨Z3385,(R Z7832 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z696,(R Z4894 u120 120),Z696,Z696⟩,⟨(R u93 Z1594 93),(R Z5754 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2484 u80 80),Z7248,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z803 16),(R (R Z4932 u15 15) u79 79),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1733,(R Z5859 u120 120),Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z7315,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u20 Z161 20),Z4151,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1169 u24 24),(R Z5141 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1930,Z6432,Z1930,Z1930⟩,⟨Z2787,Z7581,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),(R Z4462 u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,(R (R Z5263 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2189,Z6753,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7754 u52 52),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z562,(R (R Z4774 u15 15) u79 79),Z562,Z562⟩,⟨(R u93 Z1486 93),Z5599,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6982,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z934,Z4986,Z934,Z934⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4203 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R (R Z5188 u120 120) u126 126),Z1190,Z1190⟩,⟨Z1970,Z6550,Z1970,Z1970⟩,⟨(R u113 Z2921 113),(R Z7619 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4606 u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,(R (R Z5284 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2229,(R Z6778 u64 64),Z2229,Z2229⟩,⟨Z3259,(R Z7782 u52 52),Z3259,Z3259⟩⟩,⟨⟨Z579,(R Z4824 u126 126),Z579,Z579⟩,⟨(R u29 Z1502 29),(R (R Z5648 u120 120) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R Z7023 u52 52),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R (R Z5038 u106 106) u120 120),Z1042,Z1042⟩,⟨Z1827,(R Z6146 u52 52),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z7514 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z275,(R (R (R Z4228 u15 15) u79 79) u106 106),Z275,Z275⟩,⟨(R u93 Z1286 93),(R (R Z5224 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6630 u52 52),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7705 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z478,(R (R Z4714 u120 120) u126 126),Z478,Z478⟩,⟨(R u60 Z1420 60),Z5422,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2250 60),Z6841,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3335,(R Z7809 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z612 u80 80),(R Z4857 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,(R Z5715 u126 126),Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R (R Z7146 u52 52) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1121 u24 24),(R (R Z5067 u15 15) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,(R Z6370 u104 104),Z1860,Z1860⟩,⟨(R u113 Z2726 113),(R Z7542 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z294,(R (R Z4252 u15 15) u79 79),Z294,Z294⟩,⟨Z1335,(R (R (R Z5243 u15 15) u79 79) u120 120),Z1335,Z1335⟩,⟨Z2083,Z6677,Z2083,Z2083⟩,⟨(R Z3050 u124 124),Z7727,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z512,(R Z4749 u126 126),Z512,Z512⟩,⟨Z1451,(R Z5499 u120 120),Z1451,Z1451⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6873 u52 52) u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3427,(R (R Z7836 u52 52) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4904 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1637 88),(R Z5777 u126 126),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2490 49),(R Z7256 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4953,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5962,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z7348,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z176,Z4167,Z176,Z176⟩,⟨(R Z1173 u24 24),(R Z5153 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,(R Z6510 u52 52),Z1943,Z1943⟩,⟨(R u103 Z2829 103),Z7586,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,(R Z4538 u120 120),Z354,Z354⟩,⟨Z1381,(R (R Z5268 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2209,Z6757,Z2209,Z2209⟩,⟨(R Z3182 u64 64),(R (R Z7758 u52 52) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4779 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1490 93),(R Z5604 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6988,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,Z5003,Z979,Z979⟩,⟨(R u103 Z1798 103),Z6058,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),(R Z7385 u52 52),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4211 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1230 88),(R (R Z5210 u15 15) u79 79),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z1974 u104 104),Z6576,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2934 113),(R Z7626 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4615 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126),Z1404,Z1404⟩,⟨Z2238,Z6801,Z2238,Z2238⟩,⟨Z3300,Z7789,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z584 16),Z4829,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1506 29),Z5674,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z7029,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3618⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨(R u93 Z1076 93),(R Z5047 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z6206,Z1836,Z1836⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7519,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z282,(R (R Z4232 u15 15) u79 79),Z282,Z282⟩,⟨Z1304,(R (R Z5229 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2042,Z6638,Z2042,Z2042⟩,⟨(R u60 Z3009 60),(R Z7712 u52 52),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z486,(R Z4730 u126 126),Z486,Z486⟩,⟨(R u20 Z1424 20),Z5432,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 Z2254 60),(R Z6850 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3352,(R Z7818 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z617 u80 80),Z4870,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5723 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z7181,Z2435,Z2435⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4055 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,(R (R Z5072 u15 15) u79 79),Z1127,Z1127⟩,⟨(R Z1867 u104 104),(R Z6380 u52 52),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2749,(R Z7546 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z298,Z4351,Z298,Z298⟩,⟨Z1347,(R (R Z5248 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R Z6685 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3068 60),Z7736,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z536,Z4756,Z536,Z536⟩,⟨(R (R Z1465 u84 84) u124 124),Z5516,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2297 45),(R Z6880 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3471,(R (R Z7841 u52 52) u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z788 16),(R Z4914 u106 106),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u88 Z1650 88),(R Z5801 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2508 113),(R Z7265 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z894 20),(R Z4962 u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1759 u106 106),Z5986,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2550 113),Z7360,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z185,(R Z4184 u126 126),Z185,Z185⟩,⟨(R u88 Z1179 88),(R Z5163 u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1948,Z6518,Z1948,Z1948⟩,⟨(R Z2835 u120 120),Z7592,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z360,Z4567,Z360,Z360⟩,⟨Z1388,(R (R (R Z5273 u15 15) u79 79) u120 120),Z1388,Z1388⟩,⟨Z2218,(R Z6763 u64 64),Z2218,Z2218⟩,⟨(R Z3233 u64 64),(R (R Z7770 u52 52) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4800,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1494 93),Z5620,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z7003 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u84 84),(R Z5014 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1809 103),(R Z6070 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R Z7391 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,(R (R Z4215 u15 15) u79 79),Z261,Z261⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R (R Z5215 u15 15) u79 79) u106 106),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R u103 Z2016 103),Z6584,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2958 60),(R Z7689 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4659 u106 106) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R (R Z5301 u15 15) u79 79) u126 126),Z1409,Z1409⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7800 u104 104),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z595,(R Z4836 u126 126),Z595,Z595⟩,⟨(R u29 Z1510 29),Z5693,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),(R Z7067 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3984 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),(R (R Z5058 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1846,(R Z6270 u52 52),Z1846,Z1846⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7525 u52 52),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z286,(R (R (R Z4238 u15 15) u79 79) u120 120),Z286,Z286⟩,⟨Z1322,(R (R Z5234 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2046,(R Z6660 u52 52),Z2046,Z2046⟩,⟨Z3038,(R Z7718 u52 52),Z3038,Z3038⟩⟩,⟨⟨Z497,Z4736,Z497,Z497⟩,⟨(R u60 Z1429 60),(R Z5441 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),(R Z6858 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3375,Z7824,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4875,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5738,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,(R Z7240 u104 104),Z2467,Z2467⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4095 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1135 88),Z5101,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6388,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R Z7554 u52 52),Z2770,Z2770⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4362 u126 126),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1353,(R (R Z5253 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2151,(R Z6705 u64 64),Z2151,Z2151⟩,⟨(R u60 (R Z3076 u52 52) 60),(R (R Z7742 u52 52) u104 104),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨Z546,Z4763,Z546,Z546⟩,⟨(R u29 Z1471 29),Z5554,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z6896,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3500,(R Z7847 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4923 u15 15) u79 79),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5813 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7278 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z797 16),(R (R Z4928 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5845 u106 106) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7286 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z4124 u15 15) u79 79),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1148,(R Z5125 u126 126),Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R Z6426 u52 52),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7565 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z332,(R Z4442 u106 106),Z332,Z332⟩,⟨Z1358,(R (R Z5259 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2160,(R Z6742 u52 52),Z2160,Z2160⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7749,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4771 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1483 29),Z5580,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R Z6953 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z931 u84 84),Z4980,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z7370 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4198 u15 15) u79 79),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1184 88),(R Z5179 u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1967,Z6544,Z1967,Z1967⟩,⟨(R (R (R Z2865 u24 24) u52 52) u64 64),(R Z7612 u52 52),(R (R (R Z2865 u24 24) u52 52) u64 64),(R (R (R Z2865 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4595 u106 106),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1394,(R (R Z5280 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2223,Z6774,Z2223,Z2223⟩,⟨Z3245,(R Z7776 u52 52),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z576 16),Z4812,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1499 93),(R Z5643 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z7017,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),Z5028,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z7495 u52 52),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z269,(R (R Z4220 u15 15) u79 79),Z269,Z269⟩,⟨Z1254,(R (R Z5221 u15 15) u79 79),Z1254,Z1254⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6606 u52 52) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7698,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z471,Z4690,Z471,Z471⟩,⟨(R u20 Z1415 20),(R (R (R (R Z5308 u15 15) u79 79) u120 120) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2247,Z6835,Z2247,Z2247⟩,⟨Z3321,(R (R Z7805 u52 52) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z606,Z4848,Z606,Z606⟩,⟨(R u93 Z1532 93),(R Z5704 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z7124,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4035 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R (R Z5063 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,(R Z6290 u64 64),Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z7539 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,(R (R (R Z4248 u15 15) u79 79) u126 126),Z291,Z291⟩,⟨Z1330,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨(R Z2052 u39 39),(R (R Z6670 u52 52) u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z3047 u124 124),Z7724,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4744 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1440,Z5476,Z1440,Z1440⟩,⟨Z2275,(R Z6870 u52 52),Z2275,Z2275⟩,⟨Z3413,(R Z7833 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z714,(R Z4896 u126 126),Z714,Z714⟩,⟨(R Z1604 u79 79),(R Z5769 u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7249 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4933 u15 15) u79 79) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,(R (R Z5864 u120 120) u126 126),Z1734,Z1734⟩,⟨Z2522,(R Z7319 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z163,Z4156,Z163,Z163⟩,⟨(R Z1170 u24 24),Z5142,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,Z6434,Z1936,Z1936⟩,⟨Z2792,(R Z7582 u52 52),Z2792,Z2792⟩⟩,⟨⟨(R u103 Z345 103),(R Z4464 u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1370,(R (R (R Z5264 u15 15) u79 79) u120 120),Z1370,Z1370⟩,⟨Z2197,Z6754,Z2197,Z2197⟩,⟨(R Z3179 u64 64),(R Z7755 u52 52),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4775 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1487 93),(R Z5601 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),(R Z6984 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z4997,Z936,Z936⟩,⟨(R Z1791 u39 39),Z6018,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,Z7379,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4204 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R Z5192 u126 126),Z1193,Z1193⟩,⟨(R Z1971 u104 104),Z6552,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2927 113),(R Z7620 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4607 u120 120),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1401,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1401,Z1401⟩,⟨Z2235,(R Z6798 u104 104),Z2235,Z2235⟩,⟨Z3260,(R Z7784 u52 52),Z3260,Z3260⟩⟩,⟨⟨Z580,Z4825,Z580,Z580⟩,⟨(R u29 Z1503 29),Z5654,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R Z7024 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R Z5041 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,(R Z6148 u52 52),Z1829,Z1829⟩,⟨(R u113 Z2616 113),Z7515,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,(R (R Z4229 u15 15) u79 79),Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z5225 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6632 u52 52),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2999,(R (R Z7706 u52 52) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z481,(R (R Z4715 u120 120) u126 126),Z481,Z481⟩,⟨(R u20 Z1421 20),(R Z5427 u120 120),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2251,(R Z6842 u52 52),Z2251,Z2251⟩,⟨Z3337,(R Z7810 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z613 u80 80),Z4858,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5718 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7159 u52 52),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1122 88),(R (R Z5068 u15 15) u79 79),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1864,(R Z6372 u104 104),Z1864,Z1864⟩,⟨Z2731,(R Z7543 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z295,Z4331,Z295,Z295⟩,⟨Z1336,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z6678,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3055 60),(R Z7729 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z522,Z4750,Z522,Z522⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5501 u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6875,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3455,(R Z7838 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R Z720 u80 80),Z4906,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u88 Z1641 88),(R Z5781 u126 126),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2505 49),(R Z7257 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4959 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5966,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z7349,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z4170,Z178,Z178⟩,⟨(R u88 Z1175 88),(R Z5158 u106 106),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1945,(R Z6512 u52 52),Z1945,Z1945⟩,⟨(R u103 Z2830 103),(R Z7587 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4546 u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1382,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1382,Z1382⟩,⟨Z2210,(R Z6758 u52 52),Z2210,Z2210⟩,⟨Z3183,Z7761,Z3183,Z3183⟩⟩,⟨⟨Z567,(R (R (R Z4780 u15 15) u79 79) u120 120),Z567,Z567⟩,⟨(R u93 Z1491 93),(R Z5606 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6994,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z983 u84 84),(R Z5005 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R Z7386 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,(R (R Z4212 u15 15) u79 79),Z244,Z244⟩,⟨(R u88 Z1235 88),(R (R Z5211 u15 15) u79 79),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1975,(R Z6578 u52 52),Z1975,Z1975⟩,⟨(R u113 Z2939 113),(R Z7631 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4616 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1406,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1406,Z1406⟩,⟨Z2239,(R Z6805 u64 64),Z2239,Z2239⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7790 u64 64),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z585,(R Z4831 u106 106),Z585,Z585⟩,⟨(R u29 Z1507 29),Z5675,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R Z7030 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u93 Z1077 93),(R Z5049 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1839 u52 52),(R Z6210 u52 52),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7521 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z283,(R (R Z4234 u15 15) u79 79),Z283,Z283⟩,⟨Z1307,(R (R Z5230 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2043,(R Z6654 u52 52),Z2043,Z2043⟩,⟨Z3018,Z7713,Z3018,Z3018⟩⟩,⟨⟨Z488,(R Z4731 u126 126),Z488,Z488⟩,⟨(R u60 Z1426 60),Z5434,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2255,Z6851,Z2255,Z2255⟩,⟨Z3353,(R Z7820 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4871,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),(R Z5733 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2444 16),(R Z7187 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4056 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1132 88),Z5096,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1868,Z6382,Z1868,Z1868⟩,⟨Z2750,(R Z7551 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z299,(R Z4354 u120 120),Z299,Z299⟩,⟨Z1348,(R (R Z5249 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u109 Z2128 109),(R Z6688 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7738,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z537 u15 15),Z4757,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1468 29),Z5520,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),(R Z6882 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3472,(R (R Z7842 u52 52) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u16 Z789 16),(R Z4917 u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1655 u80 80),Z5806,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z7266 u52 52) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z4964 u126 126),Z908,Z908⟩,⟨(R Z1760 u106 106),Z5992,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2551 113),(R Z7361 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4187,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1180 88),Z5164,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1949,Z6520,Z1949,Z1949⟩,⟨Z2843,(R Z7599 u52 52),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z362 16),(R Z4575 u120 120),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1389,(R (R (R Z5275 u15 15) u79 79) u126 126),Z1389,Z1389⟩,⟨Z2219,Z6768,Z2219,Z2219⟩,⟨(R Z3234 u64 64),(R Z7771 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4804,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1495 93),(R Z5621 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z7009 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R Z5017 u120 120),Z988,Z988⟩,⟨Z1815,(R Z6078 u52 52),Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R Z7394 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,(R (R Z4216 u15 15) u79 79),Z262,Z262⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z5216 u15 15) u79 79),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R u103 Z2019 103),Z6588,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2959 60),Z7690,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4666 u106 106) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z5302 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2243,(R Z6817 u64 64),Z2243,Z2243⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7801 u104 104),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z599,Z4837,Z599,Z599⟩,⟨(R u93 Z1527 93),(R Z5694 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z7082,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4011,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R (R Z5059 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1847,(R Z6272 u52 52),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z7526,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z287,(R (R (R Z4239 u15 15) u79 79) u120 120),Z287,Z287⟩,⟨Z1323,(R (R Z5235 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2047,(R Z6662 u52 52),Z2047,Z2047⟩,⟨Z3042,(R Z7719 u52 52),Z3042,Z3042⟩⟩,⟨⟨Z499,Z4738,Z499,Z499⟩,⟨(R u20 Z1430 20),(R Z5447 u106 106),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u60 Z2259 60),(R (R Z6862 u64 64) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3376,Z7825,Z3376,Z3376⟩⟩,⟨⟨Z671,(R Z4884 u106 106),Z671,Z671⟩,⟨(R u93 Z1583 93),(R Z5739 u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2473,Z7241,Z2473,Z2473⟩,Z3679⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,⟨(R u88 Z1136 88),Z5104,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1905 109),Z6406,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R (R Z7556 u52 52) u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z323 u39 39),(R Z4363 u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,(R (R (R Z5254 u15 15) u79 79) u120 120),Z1354,Z1354⟩,⟨Z2156,Z6721,Z2156,Z2156⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7743 u104 104),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z547,(R Z4766 u126 126),Z547,Z547⟩,⟨(R u29 Z1473 29),(R Z5555 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R Z6911 u52 52),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3505⟩,⟨⟨(R u16 Z793 16),(R (R Z4924 u15 15) u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5816 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7280 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 (R Z798 u15 15) 16),(R (R (R Z4930 u15 15) u79 79) u106 106),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨Z1712,(R (R Z5852 u106 106) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R Z7291 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z159,Z4146,Z159,Z159⟩,⟨Z1161,Z5133,Z1161,Z1161⟩,⟨Z1924,(R Z6428 u52 52),Z1924,Z1924⟩,⟨(R Z2785 u126 126),(R Z7566 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4444 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1359,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1359,Z1359⟩,⟨Z2161,Z6743,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7751,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4772 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1484 93),Z5589,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6954,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z932 u84 84),Z4981,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1787 u39 39),(R Z6006 u52 52),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),(R (R Z7371 u52 52) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4200 u15 15) u79 79),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1186,(R Z5183 u120 120),Z1186,Z1186⟩,⟨Z1968,(R Z6546 u52 52),Z1968,Z1968⟩,⟨(R (R (R Z2866 u24 24) u52 52) u64 64),(R Z7617 u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z380,(R Z4596 u106 106),Z380,Z380⟩,⟨Z1395,(R (R (R Z5281 u15 15) u79 79) u120 120),Z1395,Z1395⟩,⟨Z2224,Z6775,Z2224,Z2224⟩,⟨Z3246,Z7779,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z577 16),Z4817,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1500,(R Z5645 u126 126),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z7019,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 Z1013 20) u52 52),(R Z5036 u106 106),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1823,Z6118,Z1823,Z1823⟩,⟨(R u113 Z2613 113),Z7496,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,(R (R (R Z4226 u15 15) u79 79) u106 106),Z270,Z270⟩,⟨(R u29 Z1255 29),(R (R Z5222 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6608 u52 52) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7699 u52 52),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z472,Z4691,Z472,Z472⟩,⟨(R u60 Z1417 60),(R (R (R Z5309 u15 15) u79 79) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),(R Z6838 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3331,(R (R Z7806 u52 52) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z607,(R Z4852 u106 106),Z607,Z607⟩,⟨(R u93 Z1534 93),Z5712,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z7125,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4036 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),(R (R Z5064 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1858,Z6350,Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R (R Z7540 u52 52) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,(R (R Z4250 u15 15) u79 79),Z292,Z292⟩,⟨Z1331,(R (R Z5241 u15 15) u79 79),Z1331,Z1331⟩,⟨(R Z2053 u39 39),(R (R Z6672 u52 52) u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z3048 u124 124),Z7725,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4746,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1442,Z5480,Z1442,Z1442⟩,⟨Z2277,(R Z6871 u52 52),Z2277,Z2277⟩,⟨Z3417,(R Z7834 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z715,(R (R Z4899 u120 120) u126 126),Z715,Z715⟩,⟨Z1606,(R (R Z5772 u106 106) u126 126),Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u104 104),Z7250,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R (R Z5871 u120 120) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z7321,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z172,(R Z4163 u106 106),Z172,Z172⟩,⟨(R Z1171 u24 24),Z5143,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1937,Z6436,Z1937,Z1937⟩,⟨Z2796,Z7583,Z2796,Z2796⟩⟩,⟨⟨(R Z347 u79 79),Z4510,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1375,(R (R (R Z5266 u15 15) u79 79) u126 126),Z1375,Z1375⟩,⟨Z2198,Z6755,Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7756 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),(R (R (R Z4777 u15 15) u79 79) u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1488 93),Z5602,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R Z6986 u52 52),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z941 20),(R Z5000 u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u103 Z1796 103),Z6022,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z7381,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4206 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R (R Z5208 u15 15) u79 79),Z1200,Z1200⟩,⟨(R Z1972 u104 104),Z6556,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7622 u52 52) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4608 u120 120),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1402,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1402,Z1402⟩,⟨Z2236,Z6799,Z2236,Z2236⟩,⟨Z3261,(R Z7785 u52 52),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z582 16),Z4827,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1504 29),Z5658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R (R Z7026 u52 52) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),(R Z5043 u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1831,Z6150,Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R Z7516 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,(R (R Z4230 u15 15) u79 79),Z277,Z277⟩,⟨(R u93 Z1292 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z6633,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z3005 60),(R Z7707 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z482,(R (R Z4716 u120 120) u126 126),Z482,Z482⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5429 u126 126),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2252 60),Z6843,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3339,(R (R Z7811 u64 64) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z614 u80 80),(R Z4861 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1555 29),Z5719,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z7165,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z5069 u15 15) u79 79) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1865 u104 104),Z6374,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,(R Z7544 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z296,Z4334,Z296,Z296⟩,⟨Z1341,(R (R Z5246 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u45 Z2089 45),Z6682,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3056 60),(R Z7732 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4751 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5505 u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6876,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3456,(R (R Z7839 u52 52) u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z721 u80 80),Z4907,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u88 Z1643 88),(R Z5797 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2506 113),(R Z7259 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4960,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z5974,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z7351,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,(R Z4175 u120 120),Z180,Z180⟩,⟨(R u88 Z1177 88),Z5159,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1946,Z6514,Z1946,Z1946⟩,⟨(R u103 Z2832 103),Z7588,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z357,Z4555,Z357,Z357⟩,⟨Z1384,(R (R Z5271 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2212,Z6759,Z2212,Z2212⟩,⟨Z3211,(R Z7762 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z568,(R (R (R Z4782 u15 15) u79 79) u126 126),Z568,Z568⟩,⟨(R u93 Z1492 93),Z5612,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z6995 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z984 u84 84),Z5007,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,Z6064,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R Z7387 u52 52) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R (R Z4213 u15 15) u79 79),Z247,Z247⟩,⟨(R u88 Z1241 88),(R (R Z5212 u15 15) u79 79),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R Z1976 u104 104),(R Z6580 u52 52),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,(R Z7632 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4619,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z5298 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2240,Z6811,Z2240,Z2240⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z7797 u52 52) u104 104),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z593,Z4833,Z593,Z593⟩,⟨(R u29 Z1508 29),Z5679,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R Z7035 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3982 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R Z5053 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1840,(R Z6212 u52 52),Z1840,Z1840⟩,⟨(R (R Z2678 u84 84) u124 124),Z7522,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z284,(R (R Z4235 u15 15) u79 79),Z284,Z284⟩,⟨Z1309,(R (R (R Z5231 u15 15) u79 79) u120 120),Z1309,Z1309⟩,⟨Z2044,(R Z6656 u52 52),Z2044,Z2044⟩,⟨Z3025,Z7714,Z3025,Z3025⟩⟩,⟨⟨Z491,Z4733,Z491,Z491⟩,⟨(R u20 Z1427 20),Z5438,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u60 Z2256 60),(R Z6855 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3359,(R Z7821 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4872 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5734 u106 106) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2453 16),Z7202,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1133 88),Z5097,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1869 u104 104),Z6384,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2754,(R Z7552 u52 52),Z2754,Z2754⟩⟩,⟨⟨Z300,(R Z4355 u120 120),Z300,Z300⟩,⟨Z1349,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1349,Z1349⟩,⟨(R Z2133 u106 106),Z6690,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7740 u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z541,Z4759,Z541,Z541⟩,⟨(R u29 Z1469 29),Z5527,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),(R Z6883 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3488,Z7844,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z790 16),Z4920,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5807 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z7273,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z4965,Z926,Z926⟩,⟨Z1761,Z5996,Z1761,Z1761⟩,⟨(R u113 Z2552 113),(R Z7362 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z189,(R (R Z4194 u15 15) u79 79),Z189,Z189⟩,⟨(R u88 Z1181 88),(R Z5173 u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1950,Z6536,Z1950,Z1950⟩,⟨(R (R Z2861 u52 52) u64 64),(R (R Z7606 u52 52) u104 104),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4583 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1390,(R (R Z5276 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2220,(R Z6771 u104 104),Z2220,Z2220⟩,⟨(R Z3235 u64 64),(R Z7773 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z572 16),Z4808,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1496 93),(R Z5623 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z7010 u52 52) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z991 20),(R Z5022 u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1818,(R Z6080 u52 52),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7490,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,(R (R Z4217 u15 15) u79 79),Z263,Z263⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z5217 u15 15) u79 79),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u103 Z2021 103),Z6592,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z2962 60),(R Z7691 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4667 u106 106) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R (R (R Z5303 u15 15) u79 79) u120 120),Z1411,Z1411⟩,⟨Z2244,Z6832,Z2244,Z2244⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7802 u64 64) u104 104),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z600,Z4838,Z600,Z600⟩,⟨(R u93 Z1528 93),(R Z5698 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R Z7087 u104 104),Z2382,Z2382⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4016,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R (R Z5060 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1848,Z6274,Z1848,Z1848⟩,⟨Z2705,(R Z7531 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z288,(R (R (R Z4240 u15 15) u79 79) u120 120),Z288,Z288⟩,⟨Z1327,(R (R Z5236 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2048,(R Z6664 u52 52),Z2048,Z2048⟩,⟨Z3043,(R Z7720 u52 52),Z3043,Z3043⟩⟩,⟨⟨Z502,Z4739,Z502,Z502⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5455,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2261 60),(R Z6863 u52 52),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3380,(R Z7826 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4887 u106 106) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1590 93),(R Z5745 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u104 104),(R Z7242 u52 52),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3689⟩⟩,⟨⟨⟨Z141,(R Z4115 u126 126),Z141,Z141⟩,⟨(R u88 Z1137 88),Z5115,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),Z6416,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7558,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z4364 u126 126),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1355,(R (R (R Z5256 u15 15) u79 79) u126 126),Z1355,Z1355⟩,⟨Z2157,(R Z6723 u104 104),Z2157,Z2157⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7745 u104 104),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z548,Z4767,Z548,Z548⟩,⟨(R u29 Z1474 29),(R Z5567 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),Z6927,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3506⟩,⟨⟨(R u16 Z794 16),(R (R Z4925 u15 15) u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5838 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7282 u52 52) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 (R Z799 u15 15) 16),(R (R Z4931 u15 15) u79 79),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨Z1723,Z5856,Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R Z7312 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u20 Z160 20),Z4147,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1167,Z5139,Z1167,Z1167⟩,⟨Z1925,Z6430,Z1925,Z1925⟩,⟨(R (R Z2786 u120 120) u126 126),Z7578,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4447,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1360,(R (R Z5262 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2162,Z6748,Z2162,Z2162⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7753 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4773 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1485 93),Z5593,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6966,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z933 u84 84),Z4985,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1788 u39 39),(R Z6008 u52 52),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),(R Z7375 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4202 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,(R Z5185 u126 126),Z1187,Z1187⟩,⟨Z1969,(R Z6548 u52 52),Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R Z7618 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u88 Z382 88),Z4603,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1396,(R (R (R Z5283 u15 15) u79 79) u126 126),Z1396,Z1396⟩,⟨Z2225,Z6777,Z2225,Z2225⟩,⟨Z3258,(R Z7781 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z578 16),(R Z4822 u120 120),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1501 29),Z5646,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R Z7022 u52 52),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u20 Z1014 20) u24 24) u52 52),(R Z5037 u106 106),(R (R (R u20 Z1014 20) u24 24) u52 52),(R (R (R u20 Z1014 20) u24 24) u52 52)⟩,⟨Z1825,Z6126,Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z7500 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z273,(R (R (R Z4227 u15 15) u79 79) u106 106),Z273,Z273⟩,⟨(R u93 Z1281 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6610 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7700,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z475,(R Z4695 u120 120),Z475,Z475⟩,⟨(R u20 Z1418 20),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2249,(R Z6840 u104 104),Z2249,Z2249⟩,⟨Z3333,(R (R (R Z7807 u52 52) u64 64) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z611,Z4854,Z611,Z611⟩,⟨(R Z1552 u126 126),(R Z5713 u120 120),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7131 u52 52),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4043 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z5066 u15 15) u79 79) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1859,Z6358,Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z7541 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,(R (R Z4251 u15 15) u79 79),Z293,Z293⟩,⟨Z1333,(R (R Z5242 u15 15) u79 79),Z1333,Z1333⟩,⟨(R Z2055 u39 39),Z6674,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z3049 u124 124),(R Z7726 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4747 u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1445,(R Z5489 u106 106),Z1445,Z1445⟩,⟨Z2286,(R Z6872 u52 52),Z2286,Z2286⟩,⟨Z3422,(R Z7835 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z718 u80 80),(R Z4903 u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5774,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7251 u52 52),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4936 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R Z7331 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z174,(R Z4164 u106 106),Z174,Z174⟩,⟨(R Z1172 u24 24),(R Z5144 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,Z6500,Z1940,Z1940⟩,⟨(R u103 Z2827 103),Z7585,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z353,Z4518,Z353,Z353⟩,⟨Z1380,(R (R Z5267 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2199,(R Z6756 u104 104),Z2199,Z2199⟩,⟨(R Z3181 u64 64),(R Z7757 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z565,(R (R Z4778 u15 15) u79 79),Z565,Z565⟩,⟨(R u93 Z1489 93),Z5603,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6987,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,Z5001,Z962,Z962⟩,⟨(R u103 Z1797 103),Z6050,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2586 49),(R Z7383 u52 52),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4210 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1229 88),(R (R Z5209 u15 15) u79 79),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1973 u104 104),(R Z6572 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2933 113),Z7625,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,(R Z4614 u126 126),Z406,Z406⟩,⟨Z1403,(R (R (R (R Z5294 u15 15) u79 79) u106 106) u120 120),Z1403,Z1403⟩,⟨Z2237,(R Z6800 u52 52),Z2237,Z2237⟩,⟨Z3263,(R (R Z7786 u52 52) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z583 16),Z4828,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1505 29),Z5667,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z7028,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z5046,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z6170,Z1833,Z1833⟩,⟨(R (R Z2675 u120 120) u124 124),Z7517,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z281,(R (R Z4231 u15 15) u79 79),Z281,Z281⟩,⟨(R u93 Z1293 93),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z6634,Z2041,Z2041⟩,⟨(R u60 Z3006 60),(R Z7708 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z485,(R Z4719 u120 120),Z485,Z485⟩,⟨(R u60 Z1423 60),Z5430,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2253,(R Z6847 u64 64),Z2253,Z2253⟩,⟨Z3351,(R (R Z7816 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z616 u80 80),(R Z4869 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1557 29),Z5720,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7177,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4054 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z5071 u15 15) u79 79) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1866 u104 104),(R Z6378 u52 52),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2748,(R (R Z7545 u64 64) u104 104),Z2748,Z2748⟩⟩,⟨⟨Z297,Z4336,Z297,Z297⟩,⟨Z1345,(R (R Z5247 u15 15) u79 79),Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z6684,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3062 60),(R Z7735 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z534 u15 15),Z4755,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5508 u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6877 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3458,(R Z7840 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z722,Z4911,Z722,Z722⟩,⟨(R u88 Z1647 88),(R (R Z5800 u106 106) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2507 113),Z7262,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4961,Z883,Z883⟩,⟨Z1754,Z5978,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z7356 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,(R Z4183 u126 126),Z182,Z182⟩,⟨(R u88 Z1178 88),Z5160,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1947,Z6516,Z1947,Z1947⟩,⟨(R u103 Z2833 103),(R Z7591 u52 52),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4563 u106 106),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1385,(R (R Z5272 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2217,Z6761,Z2217,Z2217⟩,⟨(R Z3232 u64 64),(R Z7769 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z569,(R (R Z4783 u15 15) u79 79),Z569,Z569⟩,⟨(R u93 Z1493 93),(R Z5618 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z7000 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z985 u84 84),(R Z5010 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1808 103),Z6068,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),Z7390,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z256,(R (R Z4214 u15 15) u79 79),Z256,Z256⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z5213 u15 15) u79 79),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u103 Z2015 103),Z6582,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z2947 60),Z7688,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4655 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R (R Z5299 u15 15) u79 79) u120 120),Z1408,Z1408⟩,⟨Z2241,(R Z6812 u52 52),Z2241,Z2241⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7798 u104 104),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z594,(R Z4834 u120 120),Z594,Z594⟩,⟨(R u29 Z1509 29),(R Z5688 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R Z7062 u52 52),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3983 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z5056 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1844 u52 52),Z6214,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7523 u104 104),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z285,(R (R Z4236 u15 15) u79 79),Z285,Z285⟩,⟨Z1321,(R (R (R Z5233 u15 15) u79 79) u126 126),Z1321,Z1321⟩,⟨Z2045,(R Z6658 u52 52),Z2045,Z2045⟩,⟨Z3037,(R Z7717 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z496,(R (R Z4734 u15 15) u79 79),Z496,Z496⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5439 u120 120),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2257,(R (R Z6857 u52 52) u104 104),Z2257,Z2257⟩,⟨Z3373,(R (R Z7822 u52 52) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4874 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5736 u106 106) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2456 u64 64),(R Z7207 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4087,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1134 88),(R Z5100 u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1870 u104 104),Z6386,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2757,(R Z7553 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R Z321 u15 15),(R Z4356 u120 120),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1350,(R (R Z5252 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2150,Z6694,Z2150,Z2150⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7741 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z542,(R Z4761 u106 106),Z542,Z542⟩,⟨(R u29 Z1470 29),(R Z5535 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R Z6895 u52 52),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3495,Z7846,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4922 u15 15) u79 79),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5809 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z7275,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,Z4967,Z927,Z927⟩,⟨(R Z1762 u106 106),(R Z5998 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2553 113),(R Z7364 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4195 u15 15) u79 79),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1182 88),(R (R Z5174 u106 106) u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1956,(R Z6538 u104 104),Z1956,Z1956⟩,⟨(R (R (R Z2862 u24 24) u52 52) u64 64),(R Z7607 u104 104),(R (R (R Z2862 u24 24) u52 52) u64 64),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z366,Z4587,Z366,Z366⟩,⟨Z1392,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1392,Z1392⟩,⟨Z2221,Z6772,Z2221,Z2221⟩,⟨Z3242,(R Z7774 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z573,(R Z4809 u120 120),Z573,Z573⟩,⟨(R u93 Z1497 93),(R Z5632 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z7011 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z992 20),(R Z5025 u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z7493 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,(R (R Z4218 u15 15) u79 79),Z267,Z267⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R (R Z5218 u15 15) u79 79) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨(R u103 Z2022 103),Z6596,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2965,Z7692,Z2965,Z2965⟩⟩,⟨⟨Z455,(R (R Z4668 u106 106) u126 126),Z455,Z455⟩,⟨Z1412,(R (R (R Z5305 u15 15) u79 79) u126 126),Z1412,Z1412⟩,⟨(R u60 Z2245 60),(R Z6833 u52 52),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3318,(R (R Z7803 u52 52) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z601,Z4844,Z601,Z601⟩,⟨(R u93 Z1529 93),(R Z5700 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),(R Z7089 u52 52),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4023 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R (R Z5061 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1852,Z6286,Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z7533 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,(R (R (R Z4246 u15 15) u79 79) u126 126),Z289,Z289⟩,⟨Z1328,(R (R Z5237 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2049,(R Z6666 u52 52),Z2049,Z2049⟩,⟨Z3044,(R Z7721 u52 52),Z3044,Z3044⟩⟩,⟨⟨(R Z507 u106 106),Z4740,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1432 60),Z5459,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2262 60),(R Z6868 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3382,(R Z7831 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z685 16),(R Z4888 u106 106),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1592 93),(R (R Z5748 u120 120) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7243,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3690⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4122 u15 15) u79 79),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1140,(R Z5120 u106 106),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6418 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7559,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z329,Z4374,Z329,Z329⟩,⟨Z1356,(R (R Z5257 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2158,(R Z6725 u52 52),Z2158,Z2158⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7747 u64 64) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,(R (R Z4769 u15 15) u79 79),Z554,Z554⟩,⟨(R u29 Z1475 29),(R (R Z5570 u106 106) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),Z6946,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3510⟩,⟨⟨(R u16 Z795 16),(R (R Z4926 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5841 u106 106) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z7284,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34610 ok34610)
