import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s30760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 253979) (lf 7379400270195359711248) (lf 253979) (lf 253979)) (node (lf 1564847) (lf 1008901980485681198) (lf 1564847) (lf 1564847)) (node (lf 6376054815) (lf 9002803819577788989454) (lf 6376054815) (lf 6376054815))) (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532105) (lf 6715398552731947221016) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 792718755963994124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 96768029491236) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 89620667285532) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460911) (lf 7896026204447548293148) (lf 12953460911) (lf 12953460911)) (node (lf 6510223439) (lf 1062958374113345606) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 134156257230956) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 95668451000366) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 123156980039726) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 8560117987306438590472) (lf 16577650899) (lf 16577650899)) (node (lf 3178761) (lf 8781587028970692018232) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 8117414155484147122316) (lf 117657408552976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 954862082686812212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821471) (lf 108861583835156) (lf 17248821471) (lf 17248821471))) (node (node (lf 13490004101) (lf 9663963152) (lf 13490004101) (lf 13490004101)) (node (lf 15637815433) (lf 819738700165857304) (lf 15637815433) (lf 15637815433)) (node (lf 15638012101) (lf 9932333076) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 810734798842003486) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638464533) (lf 95668115193886) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034097808) (lf 6124958618387998687240) (lf 15034097808) (lf 15034097808)) (node (lf 134706416484532) (lf 7674638259462424887334) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 47832447000599) (lf 864791188510081078) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 109964048269376) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 9002947931467330224136) (lf 15101239497) (lf 15101239497)) (node (lf 3293461) (lf 8781587035567761784900) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 1008885487811264528) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 954863182198439990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 9076734914359372414996) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 702645109250031640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 86871887822876) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 13154607172) (lf 42336231399437) (lf 42336231399437)) (node (lf 893029) (lf 108863999754296) (lf 893029) (lf 893029))) (node (node (lf 936845489248256140) (lf 13087653934) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702322458773) (lf 7084360459103108497438) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 90169080578056) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716105818216) (lf 7674674293757002055728) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 118209782161559) (lf 954873085252239432) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 14362001486) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 101164465455116) (lf 680011) (lf 680011)) (node (lf 3522847) (lf 1153049061244076102) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 56628540203047) (lf 711652309108768792) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 109956397891656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 7305658333195195957270) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603766799) (lf 107212584894488) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 123155772080156) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 1062939682415673380) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976937) (lf 127556637229126) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004465171) (lf 622659) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 8265042151815214858270) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416725) (lf 8781388844198808289288) (lf 16443416725) (lf 16443416725)) (node (lf 135255903944894) (lf 8781695110963702595632) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 31337759301653) (lf 123156241842254) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565801316508) (lf 819750794927980590) (lf 105565801316508) (lf 105565801316508)) (node (lf 6510321693) (lf 90169483231246) (lf 6510321693) (lf 6510321693)) (node (lf 3506479) (lf 9003083094431732973676) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 1269907) (lf 86871082516496) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568176) (lf 7896161322331974303790) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321375) (lf 8707800029585975410702) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205143286557491204) (lf 3391869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815463) (lf 783709903281045528) (lf 15637815463) (lf 15637815463)) (node (lf 13490512069) (lf 1044920335097200652) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 114360215797796) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206245908618) (lf 954848888547205148) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105564995960976) (lf 8265006121918684200988) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 1098992668690514000) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 17181818990) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 819754092724666420) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 12080218164) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577650887) (lf 8560172030501967134728) (lf 16577650887) (lf 16577650887)) (node (lf 3522827) (lf 8707908139066776682552) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 783705505234534416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 963869282075787316) (lf 1597507) (lf 1597507)) (node (lf 141302345474257) (lf 134150351650836) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490135177) (lf 783715955024183312) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 864774696439644184) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027399305) (lf 828747553519894548) (lf 14027399305) (lf 14027399305)) (node (lf 15638257865) (lf 17181229094) (lf 15638257865) (lf 15638257865))) (node (node (lf 79724190736521) (lf 86866519416862) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 109961766567966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 6124985639985762959368) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 1153029267886997542) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371463) (lf 1008913531129298998) (lf 47830836371463) (lf 47830836371463)) (node (lf 499763) (lf 117660629778496) (lf 499763) (lf 499763)) (node (lf 123159665344712) (lf 1153049057083326472) (lf 123159665344712) (lf 123159665344712)) (node (lf 3277079) (lf 8707908145663846449220) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 5829873772398985314328) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 1008906378532208694) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 91269531746326) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060943) (lf 711654508132024348) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 13959913552) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906717924) (lf 130854232637496) (lf 15906717924) (lf 15906717924))) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 7896017198347805163550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 107761266884616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 208914994790492) (lf 8560172052492199690288) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 100615985488007) (lf 10939383884) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 127552744914956) (lf 1810635) (lf 1810635)) (node (lf 3260709) (lf 8781695128555888640080) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 8264852997332330070040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 963886874261880908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1153018271696814102) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794827) (lf 1008913529116033048) (lf 43432789794827) (lf 43432789794827)) (node (lf 7010555477762724118670) (lf 7379481341585722294300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 1071947981182058534) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449944113) (lf 17181491270) (lf 7449944113) (lf 7449944113))) (node (node (lf 46732801155093) (lf 14228414548) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 963857187447881758) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 7305658325498614562824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 1153051258790969392) (lf 3187075) (lf 3187075))) (node (node (lf 1261038683667218440) (lf 1008922871206674499) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362592287) (lf 864786791067549742) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 107761669537806) (lf 761933) (lf 761933)) (lf 3309875)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606868) (lf 95667175669776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187618913452080) (lf 8264961099116549947444) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843297) (lf 1153051256509267982) (lf 1843297) (lf 1843297))) (node (node (lf 9731907719) (lf 3506557) (lf 9731907719) (lf 9731907719)) (node (lf 12416589989) (lf 6715425574329711493144) (lf 12416589989) (lf 12416589989)) (node (lf 128107132035271) (lf 10403037198) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 135250937036836) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 1008895937198424092) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 85767142080540) (lf 12282405043) (lf 12282405043)) (node (lf 5436448785) (lf 1108015261108060268) (lf 5436448785) (lf 5436448785)) (node (lf 958549) (lf 6789194542823244169252) (lf 958549) (lf 958549))) (node (node (lf 6641530511650192507012) (lf 98966985867316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 7674737322161552801800) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 1153051259327840312) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 7822230214356251344912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 8265105214304626065460) (lf 680003) (lf 680003)) (node (lf 827427) (lf 7674593213570546450452) (lf 827427) (lf 827427))) (node (node (lf 5033287691) (lf 89619861979152) (lf 5033287691) (lf 5033287691)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1044920335634071572) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 114361021104176) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 954849988058832926) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 117658348077086) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 8781316786604770230280) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 9002947947960004640806) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301523) (lf 105558217089088) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 116561655005256) (lf 516139) (lf 516139)) (node (lf 123159665246360) (lf 1153052355618258952) (lf 123159665246360) (lf 123159665246360)) (node (lf 3440925) (lf 1153052359644790852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 1315106069256880132) (lf 7379400274593406222360) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1026930679425286276) (lf 954868679756578880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 108861718052886) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720901) (lf 819738699561877528) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957880799342247591950) (lf 98966515908636) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344237589254090412032012) (lf 16375832692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 819741998700740638) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416787) (lf 129751499767816) (lf 16443416787) (lf 16443416787)) (node (lf 1711431637323710524) (lf 1153030368069730352) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6715326495144419672198) (lf 116561319460940) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575901) (lf 810743595539005486) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 1153018271025725452) (lf 1728715) (lf 1728715)) (node (lf 3211559) (lf 1153051260938453072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 11745419399) (lf 105563317338136) (lf 11745419399) (lf 11745419399)) (node (lf 57729259987013) (lf 1008923970718318670) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1153030366324899862) (lf 15906676933) (lf 15906676933))) (node (node (lf 81604190059559036492267526) (lf 10469531676) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715618958) (lf 8264925057125391384604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1062950677531951160) (lf 1712209) (lf 1712209)) (node (lf 7315529777) (lf 134154378182736) (lf 7315529777) (lf 7315529777))) (node (node (lf 83418980840614172431630340) (lf 14362001475) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 98967723868206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 7231916385199915925512) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 8560172056890246201400) (lf 3260675) (lf 3260675))) (node (node (lf 10268893321) (lf 5829855753602429288464) (lf 10268893321) (lf 10268893321)) (node (lf 12953575607) (lf 8265006131814288850990) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 129751902421006) (lf 15101304989) (lf 15101304989)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1204363) (lf 1204363)) (node (lf 846763051944411276) (lf 109960827043856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197728433) (lf 8265006135112823734324) (lf 141300197728433) (lf 141300197728433)) (node (lf 1585320401457348688) (lf 8707538824106122330132) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 878285499884830736) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637880997) (lf 810731501045317656) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 891797947900542990) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 107763280150566) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 10603749406) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 1008892084881047580) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 1152998479547695112) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852433461) (lf 9002902910864219226148) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309060) (lf 954870335466537012) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 12214452278) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430150809) (lf 1153030365385375752) (lf 14430150809) (lf 14430150809)) (node (lf 3457297) (lf 9076689904751377694788) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 864770298527350800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 7822284278442500816950) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 9002839851673342902292) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 954870333050617872) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 963853888912998424) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 738675561106538518) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 134152230699056) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 1008893184392585246) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702591025301) (lf 7379481342685233922078) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 1153051258119880742) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985504407) (lf 109964249628744) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 14227767372) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 8707538819708075819020) (lf 761931) (lf 761931)) (node (lf 3408159) (lf 9002947965552190685254) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 15369412773) (lf 86871619387416) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 963875879145553984) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 130851950936086) (lf 7047258149) (lf 7047258149))) (node (node (lf 85771571798154) (lf 83567984533528) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403519221931) (lf 10469605404) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114897932) (lf 747687708499165220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 130855037943876) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 13423108168) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 7822284265248361283614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443482325) (lf 17180983304) (lf 16443482325) (lf 16443482325)) (node (lf 140753999085790) (lf 9002947953457562779696) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 7896026205551489900678) (lf 123158389325900) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499741) (lf 8264952088618760306734) (lf 499741) (lf 499741)) (node (lf 1810525) (lf 1153051256375050252) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 8781713156148537688168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 116558433779736) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 698136016963354636) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 9076734915458884042774) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 900805692213452828) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477615) (lf 7822230220953321111580) (lf 4362477615) (lf 4362477615)) (node (lf 44535523155985) (lf 1062957274601717828) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657385142991847472) (lf 134155988795496) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117108257235091) (lf 15033983072) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 11677564974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 1153018270757289992) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 9002902921859335503928) (lf 3449251) (lf 3449251))) (node (node (lf 12416393353) (lf 7822104113566684741648) (lf 12416393353) (lf 12416393353)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 17181032462) (lf 6510338135) (lf 6510338135)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 221195) (lf 702640711807500304) (lf 221195) (lf 221195)) (node (lf 1564831) (lf 954858784151945262) (lf 1564831) (lf 1564831)) (node (lf 6375989279) (lf 1153018271159943182) (lf 6375989279) (lf 6375989279))) (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 7084333434206809341976) (lf 15637733541) (lf 15637733541)) (node (lf 12101532530700077023300) (lf 828747552983023628) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274535) (lf 101166076067876) (lf 7047274535) (lf 7047274535))) (node (node (lf 6420178585566483398790) (lf 85767142006812) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 8264961085922410414108) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412305) (lf 1098987171132375110) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 135255768875116) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525703317) (lf 954858789453594670) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558553) (lf 100067638165556) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134423) (lf 1153022668803866632) (lf 14430134423) (lf 14430134423)) (node (lf 3211529) (lf 9002947957855609290808) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1302559) (lf 123154966773776) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 963869282075770932) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490641) (lf 114359142055956) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10268844169) (lf 10939924496) (lf 10268844169) (lf 10268844169)) (node (lf 15637880969) (lf 819738700300075032) (lf 15637880969) (lf 15637880969)) (node (lf 13490495625) (lf 10403086356) (lf 13490495625) (lf 13490495625)) (node (lf 860263) (lf 130853024677926) (lf 860263) (lf 860263))) (node (node (lf 44533509398537) (lf 878301993499017246) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329702032) (lf 9002650693891923230728) (lf 123159329702032) (lf 123159329702032)) (node (lf 134705476960436) (lf 1153018272770555942) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 30238650327059) (lf 100060793167926) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526425) (lf 12885524544) (lf 12953526425) (lf 12953526425)) (node (lf 15101239449) (lf 9076734907762302648328) (lf 15101239449) (lf 15101239449)) (node (lf 3326229) (lf 9002947964452679057476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 954842291477528592) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 963870381587398710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1153049057888632852) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 711652308504789016) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 6641539521041959993372) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710733) (lf 13288128539) (lf 59928551710733) (lf 59928551710733)) (node (lf 893005) (lf 114361557975096) (lf 893005) (lf 893005))) (node (node (lf 936845489248256136) (lf 12080021539) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 6936804533563976614036) (lf 810734799445983262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 91268592222216) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105818168) (lf 1153022671488221232) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 100615985488019) (lf 963880277192015939) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 15033172046) (lf 1564827) (lf 1564827)) (node (lf 12765570287955020955674) (lf 107761535320076) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178789) (lf 1153051260267364422) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 56628003266567) (lf 711652309242986520) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035945575462789314) (lf 116553870327884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 7674593214670058078230) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 954846689523949592) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384971431) (lf 6641611578635998052380) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 1098968479434702884) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976913) (lf 129755660517446) (lf 7449976913) (lf 7449976913))) (node (node (lf 15944596496389) (lf 1597516) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015777091735) (lf 86866653708318) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206597) (lf 9002749773083725561864) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248821441) (lf 1153049059767681072) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759301641) (lf 123151745400899) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 7822239238048180518958) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 91268994875406) (lf 6241820749) (lf 6241820749)) (node (lf 3244337) (lf 1153052362329145452) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 1269899) (lf 6715326490739862650896) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 8265096203806836424750) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827031) (lf 8781587005880947834894) (lf 1827031) (lf 1827031))) (node (node (lf 9740205143287027277830) (lf 3416479) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 7822203197156533583896) (lf 12416508041) (lf 12416508041)) (node (lf 128106595147973) (lf 1062934733606715404) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206245908614) (lf 954870333855924252) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3691421747) (lf 900805692481929244) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 1062977065811017832) (lf 44535388905489) (lf 44535388905489)) (node (lf 958579) (lf 135256305746036) (lf 958579) (lf 958579))) (node (node (lf 117108525670533) (lf 864790095440904244) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543157) (lf 12080234548) (lf 4362543157) (lf 4362543157)) (node (lf 14430036119) (lf 9002893888271801679880) (lf 14430036119) (lf 14430036119)) (node (lf 3178765) (lf 8781695115361749106744) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 8264925050528321617936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 1008905279020580916) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 135249863294996) (lf 17248821457) (lf 17248821457))) (node (node (lf 7379382255801213173892) (lf 810737552788455440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 864774696573861912) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035209) (lf 882790749048438804) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 101166881374256) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015053) (lf 89620801503262) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337364) (lf 10603823134) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718232147) (lf 7305577260705321746440) (lf 7718232147) (lf 7718232147)) (node (lf 13798700558169410289718) (lf 7674737338654227218470) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 900825483422752832) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 123158187999296) (lf 499755) (lf 499755)) (node (lf 1008923978503880856) (lf 9003074032256896827400) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3424537) (lf 1153049061109858372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 85772107743256) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 8265096208204882935862) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 96767089967126) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932933) (lf 810737553325326360) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049810471) (lf 7895918118056491204636) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132458639373) (lf 15570526312) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906717924) (lf 134152767569976) (lf 15906717924) (lf 15906717924))) (node (node (lf 3422724115) (lf 12214255651) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 8264952079822667284510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 108860778528776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208914994790460) (lf 1153029268558086192) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118208171532423) (lf 5235114051) (lf 118208171532423) (lf 118208171532423)) (node (lf 855787295240175770) (lf 6715425586424339398702) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 9003056057440805912656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 95667712540696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 1008922871206674508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 7674674279463350894614) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863536651) (lf 711654507528044572) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781505959783715651750) (lf 783712102170083356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 882802294390292528) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449747505) (lf 127557308317776) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418967) (lf 1008893184392675358) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 7674593206973476683784) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 1153052358302613552) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 1008922877850550356) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309039) (lf 864786791201767470) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 108861181181966) (lf 6241755165) (lf 6241755165)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 10478164998020038606860) (lf 98965710602256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 141300197744825) (lf 864790089602433076) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348688) (lf 9076870019049658892302) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879620745) (lf 7084360455804573614104) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 738675560569667598) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 17181212708) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 1008892084880957468) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 954848888547278876) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 140753327317100) (lf 6510223433) (lf 6510223433)) (node (lf 958517) (lf 1153018272636338212) (lf 958517) (lf 958517))) (node (node (lf 7822122132367603810436) (lf 98961281540148) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 105565330604086) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 8560181037701221892104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 999886538786652302) (lf 8264952072126085890064) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 1153018271562596372) (lf 843843) (lf 843843))) (node (node (lf 80396297311661228071944203) (lf 79170072240144) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154468875) (lf 83568118824984) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 1062934734143586324) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 127555160834096) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559503) (lf 963857187447791646) (lf 114910844559503) (lf 114910844559503)) (node (lf 103916265447573) (lf 123155906297886) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 82472499068936) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 9076734924254977064998) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 105558351306816) (lf 100615582834835) (lf 100615582834835)) (node (lf 516123) (lf 117661166649416) (lf 516123) (lf 516123)) (node (lf 123159531028632) (lf 78074720927756) (lf 123159531028632) (lf 123159531028632)) (node (lf 3490077) (lf 8560226107782356140102) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 702645109854011416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 963875879145537600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 114359276273686) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 702640716170477700) (lf 864774695835664408) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 100066027552796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 16509747227) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960527) (lf 114362363281476) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 8264961087021922041886) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916693) (lf 130851011411976) (lf 14295916693) (lf 14295916693)) (node (lf 17249001711) (lf 8560226095687728234544) (lf 17249001711) (lf 17249001711))) (node (node (lf 7895918115861830975622) (lf 117653516156995) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532541) (lf 810743595673223214) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 8707691942095406694412) (lf 1728667) (lf 1728667)) (node (lf 3227943) (lf 9076870055333542608976) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 698134917183275016) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 8560226081394077073430) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723237347941498886) (lf 13087506460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 7379508363183486566428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 891820488761327684) (lf 44535523156041) (lf 44535523156041)) (node (lf 7047094321) (lf 135253889826896) (lf 7047094321) (lf 7047094321))) (node (node (lf 83418980840616371454885892) (lf 15033172003) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 7305703361494888349704) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 1153029269094957112) (lf 3293443) (lf 3293443))) (node (node (lf 12416393367) (lf 83572547584016) (lf 12416393367) (lf 12416393367)) (node (lf 12953575599) (lf 900815588086579246) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 130851414065166) (lf 14832803997) (lf 14832803997)) (lf 3522875)))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 1335435) (lf 1335435)) (node (lf 990878240020267148) (lf 9664299024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695665) (lf 900818886755680308) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818512) (lf 91269397528596) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9731907717) (lf 878287698908119056) (lf 9731907717) (lf 9731907717)) (node (lf 15637717129) (lf 7896017195049270280216) (lf 15637717129) (lf 15637717129)) (node (lf 14027399365) (lf 936833944174329870) (lf 14027399365) (lf 14027399365)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 13087522846) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929043885775664726162) (lf 7896161312436369653788) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097864) (lf 5460875831733246869512) (lf 15034097864) (lf 15034097864)) (node (lf 134705544077493) (lf 9003074047650059616292) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 963869282075697204) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 116560447045686) (lf 12416639129) (lf 12416639129)) (node (lf 15101255881) (lf 8560226073697495678984) (lf 15101255881) (lf 15101255881)) (node (lf 3490065) (lf 1153030369411907652) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 7674728321559367811092) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 963877532305375248) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 1008889885857792024) (lf 15772016811) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 11812429872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 135251742343216) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 1008913529518686238) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103915996881045) (lf 783713201681711134) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 7674521149379438624776) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913337) (lf 1153052357631524902) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171548823) (lf 109956397858883) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 14362001484) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 90169349013516) (lf 761883) (lf 761883)) (node (lf 3440927) (lf 9076734941847163109446) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682161262724) (lf 6641539518842936737816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687948871) (lf 1008911876090347584) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 135249997512726) (lf 7852630117) (lf 7852630117))) (node (node (lf 85771370446980) (lf 107212584878104) (lf 85771370446980) (lf 85771370446980)) (node (lf 97318524477583) (lf 10469621788) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028331806791) (lf 828752501791981604) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 135253084520516) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7896071241543333707806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803989) (lf 6125057697579801018376) (lf 14832803989) (lf 14832803989)) (node (lf 140753999085758) (lf 9076734929752535203888) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 7896026205551422750854) (lf 116553870327875) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 7084369475098456277038) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 82472901722126) (lf 6510321749) (lf 6510321749)) (node (lf 3162411) (lf 9003074085033454960744) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 698139315498287116) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1153049058022850582) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 900827138327379996) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288719377) (lf 8264952078723155656732) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412361) (lf 1071964473856475204) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986913395) (lf 135255500439656) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 810743601377476654) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 11677581358) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 7231952413996934955016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 1153030368606601272) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 8264825971336519286800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 95662746730542) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 8781388847497343172622) (lf 6510338127) (lf 6510338127)) (lf 3440961))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 702640711941718032) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 963865983540903982) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 7674674275065304383502) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 7379481339386699038744) (lf 12416589991) (lf 12416589991)) (node (lf 12101424440460528091144) (lf 882790748511567884) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927751) (lf 107763145932836) (lf 7449927751) (lf 7449927751))) (node (node (lf 711647915559436422) (lf 107212853329948) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783057) (lf 864776895462899740) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465169) (lf 1062963868517138459) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 17181802604) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190661) (lf 963865988708352046) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543159) (lf 105565196386356) (lf 4362543159) (lf 4362543159)) (node (lf 14967038151) (lf 7305793433487435923464) (lf 14967038151) (lf 14967038151)) (node (lf 3293449) (lf 9076734934150581715000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3440973) (lf 1089541) (lf 1089541)) (node (lf 10551816850382935736334) (lf 6641611572038928285712) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231119024) (lf 1008905279020564532) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305041) (lf 127553281785876) (lf 15101305041) (lf 15101305041))) (node (node (lf 110511187435657) (lf 9664225296) (lf 110511187435657) (lf 110511187435657)) (node (lf 828759099600830600) (lf 7822239225953552613400) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595131529) (lf 738675560972320788) (lf 128106595131529) (lf 128106595131529)) (node (lf 860261) (lf 134151559610406) (lf 860261) (lf 860261))) (node (node (lf 10035389090457605750796) (lf 864780749256523806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 100066161770526) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329702032) (lf 81372987424776) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023543) (lf 7674674288259443916838) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371475) (lf 954863182198366262) (lf 47830836371475) (lf 47830836371475)) (node (lf 864792845495992472) (lf 12885540928) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14295834777) (lf 1153035862943596552) (lf 14295834777) (lf 14295834777)) (node (lf 3162391) (lf 9076734940747651481668) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 1008885487811280912) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1008906378532192310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 9003074038853966594068) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559947) (lf 878288798956634136) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189316623) (lf 6715326497336932417564) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 13288824902) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 127555697705016) (lf 7315693645) (lf 7315693645))) (node (node (lf 936845489248239752) (lf 12080930868) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857885867424759972) (lf 810734799580200990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 96766150443016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716105719864) (lf 7305793455477668479024) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 118208171532435) (lf 963880284506996808) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 117661971955796) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 108861046964236) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 1153052359779008582) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 7822131139562495524888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 963880284776317062) (lf 117653516173388) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 6789194535126662774806) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863553039) (lf 963853888912908312) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384971407) (lf 6715398554930970476572) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 891803996086911014) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976881) (lf 134153707094086) (lf 7449976881) (lf 7449976881))) (node (node (lf 29139004497941) (lf 1335374) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 963857187447865374) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 1153011673687425032) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248813248) (lf 8781713125362212110384) (lf 17248813248) (lf 17248813248))) (node (node (lf 31337759285257) (lf 123158389325902) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 96766553096206) (lf 761941) (lf 761941)) (lf 3195187)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 1286173) (lf 711647911062257680) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702576) (lf 7084369478396991160372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967038111) (lf 1153035863346249742) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205143287027277828) (lf 3441021) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637880999) (lf 7895990173451506008088) (lf 15637880999) (lf 15637880999)) (node (lf 110514274869385) (lf 1071941932861472780) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 129753378816036) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 963859940924637212) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691405331) (lf 900805692616146972) (lf 3691405331) (lf 3691405331)) (node (lf 6510223437) (lf 1071986464089030764) (lf 6510223437) (lf 6510223437)) (node (lf 7852679221) (lf 17181868148) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136348821) (lf 864790088998453300) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 116560312827956) (lf 3825639449) (lf 3825639449)) (node (lf 16577650839) (lf 9076680864566774104072) (lf 16577650839) (lf 16577650839)) (node (lf 3195149) (lf 8781713129760258621496) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 810727102864588816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 7896161325630509187124) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 17181081620) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 878307490117713936) (lf 1006739467) (lf 1006739467)) (node (lf 1044936280432230536) (lf 7896071238244798824472) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15638012041) (lf 891797948303196180) (lf 15638012041) (lf 15638012041)) (node (lf 128108541542600) (lf 107763951239216) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059469) (lf 86866653634590) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 10603839518) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438002440724053245970) (lf 7674512142180183867400) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 8707800042780114944038) (lf 16577880279) (lf 16577880279))) (node (node (lf 84022336846697872777953286) (lf 900827140743299136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499739) (lf 13422395464) (lf 499739) (lf 499739)) (node (lf 123159665344664) (lf 1153051256106614792) (lf 123159665344664) (lf 123159665344664)) (node (lf 3375389) (lf 9003074065242245660740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 1315079680977813508) (lf 6420169582758764707864) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1026937276696404162) (lf 8265105215404137693238) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925283) (lf 101165136543766) (lf 1925283) (lf 1925283))) (node (node (lf 9887797105876965343236) (lf 810731500307120152) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026049777679) (lf 8264852999531353325596) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 15838961772) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941738) (lf 135252279214136) (lf 1941738) (lf 1941738))) (node (node (lf 5570207763) (lf 12215148598) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 7084369466302363254814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509764628) (lf 114358336749576) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 208914994659388) (lf 7674737344151785357360) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118209782210711) (lf 13086867532) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 7084360467899201519662) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 134149814779916) (lf 1827019) (lf 1827019)) (node (lf 3326245) (lf 8781713142954398154832) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1008923970718318668) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 7674728322658879438870) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750407) (lf 878288799225069596) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781442908838841073806) (lf 783712102304301084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 936845489918836784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315726417) (lf 129756331606096) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190509573) (lf 14228676692) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 8265096195010743402526) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 9002758780282980319240) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 7305793459875714990136) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 1008923977362178134) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309023) (lf 7822284274044454305838) (lf 4228309023) (lf 4228309023)) (node (lf 761885) (lf 114358739402766) (lf 761885) (lf 761885)) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171377) (lf 864790089736650804) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348688) (lf 1153052356020912142) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10268778631) (lf 3383707) (lf 10268778631) (lf 10268778631)) (node (lf 15637815461) (lf 7379508360984463310872) (lf 15637815461) (lf 15637815461)) (node (lf 15638012103) (lf 747682759824424974) (lf 15638012103) (lf 15638012103)) (node (lf 16577847527) (lf 96768163708966) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 10603487262) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308936883) (lf 963856087936237596) (lf 16308936883) (lf 16308936883)) (node (lf 5436416017) (lf 76974940848136) (lf 5436416017) (lf 5436416017)) (node (lf 7852433461) (lf 1153022670682914852) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309074) (lf 954862087988478004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 109963377180726) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255893) (lf 9002902895471056437256) (lf 15101255893) (lf 15101255893)) (node (lf 3375377) (lf 8560181070686570725444) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459926) (lf 8264961079325340647440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 864791189114060854) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 7674674278363839266836) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 107212048023568) (lf 9597722763) (lf 9597722763)) (node (lf 7181033515) (lf 963853888912982040) (lf 7181033515) (lf 7181033515)) (node (lf 5167996939) (lf 1098963531162615828) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 129754184122416) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 963877533244899358) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 6641611579735509680158) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 6124994647185017716744) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1153035864956862502) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 954868679756505152) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455200006170) (lf 123158724870216) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778333) (lf 81373255860236) (lf 778333) (lf 778333)) (node (lf 3522845) (lf 8707800060372300988486) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 702645109988229144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276495052932) (lf 1008911876090331200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 127553416003606) (lf 1876069) (lf 1876069))) (node (node (lf 702640716170477700) (lf 900803493190197272) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 105563585773596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 16510050422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960495) (lf 127556503011396) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 864777994974527518) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 134149546344456) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001695) (lf 8707800048277673082928) (lf 17249001695) (lf 17249001695))) (node (node (lf 7896026205551489900690) (lf 123156241842252) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074909) (lf 7822230230848925761582) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1153035863212032012) (lf 1663131) (lf 1663131)) (node (lf 3260711) (lf 1153052360450097232) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 12282290311) (lf 10201169944) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874311) (lf 10402988040) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 8707800033984021921814) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 819744752848519196) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 810733699934355484) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 936856485035114564) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260479568) (lf 17181573200) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 86321931657363) (lf 15033720928) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 105564793733166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 7674638242969750470664) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3318163) (lf 7674737348549831868472) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 6641512492847125954576) (lf 10268876937) (lf 10268876937)) (node (lf 12953575583) (lf 900815588220796974) (lf 12953575583) (lf 12953575583)) (node (lf 123160135106716) (lf 134149948997646) (lf 123160135106716) (lf 123160135106716)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 990895282651873428) (lf 9664315408) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 869299194305118384) (lf 7822320306140008218676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556802128) (lf 101165002326036) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110510650499205) (lf 734173610343907344) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416589961) (lf 8264952076524132401176) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035269) (lf 1062934733740933134) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 114360350015526) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 783715955963707422) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 8265096193911231774748) (lf 1482805) (lf 1482805)) (node (lf 123159329702032) (lf 78074452492296) (lf 123159329702032) (lf 123159329702032)) (node (lf 134706416615636) (lf 1153052357497307172) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 30238650343447) (lf 1008905279020490804) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 117659958689846) (lf 12953526453) (lf 12953526453)) (node (lf 15101255833) (lf 8707800026287440527368) (lf 15101255833) (lf 15101255833)) (node (lf 3522833) (lf 8560226106682844512324) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 900799095412162576) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 7896107283534492270646) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 7674737328758622568468) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 1008885487811190800) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981793255562) (lf 8265096191712208519192) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128656485138570) (lf 12349300792) (lf 128656485138570) (lf 128656485138570)) (node (lf 893035) (lf 17181311024) (lf 893035) (lf 893035))) (node (node (lf 936828446616682632) (lf 11677319203) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859460773) (lf 783713201815928862) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 8707538817509052563464) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986815033) (lf 7231952435987167510576) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615582834823) (lf 109964249645128) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 15033172044) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 91268860657676) (lf 778323) (lf 778323)) (node (lf 3473695) (lf 1153035867104346182) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 6715326495137909162008) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 8265096213702441074752) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 17181098006) (lf 7315693637) (lf 7315693637))) (node (node (lf 85771571798148) (lf 83568118489112) (lf 85771571798148) (lf 85771571798148)) (node (lf 131403519221927) (lf 116558702215196) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523106831) (lf 882795697320525860) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 17181474884) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 622627) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 8265006123018195828766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443416773) (lf 7305649318299359805448) (lf 16443416773) (lf 16443416773)) (node (lf 140753998954686) (lf 1153035865627951152) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1253401) (lf 117653516173379) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 7379517380278345973806) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 7674521152677973508110) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 1153051262549065832) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879637157) (lf 123155503644696) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 10403020812) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1153051257046138902) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938927759) (lf 85767007789084) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477585) (lf 819740899189112860) (lf 4362477585) (lf 4362477585)) (node (lf 5436465225) (lf 140750642962500) (lf 5436465225) (lf 5436465225)) (node (lf 7718199347) (lf 17181769832) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670547) (lf 819750800632234030) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 116559910174766) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 7305739390291907379208) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 8560226100085774745656) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 85771570872336) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 954858784151928878) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 1153012773601722382) (lf 6510338079) (lf 6510338079)) (lf 3473729))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 1302683) (lf 8264843985735028801552) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568176) (lf 1008901980485697582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 1153030365788028942) (lf 1843423) (lf 1843423))) (node (node (lf 9740205138888510980100) (lf 3375485) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 783709903146827800) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614661) (lf 936833944040112140) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 108862657576996) (lf 7449927719) (lf 7449927719))) (node (node (lf 783705509597364358) (lf 954852741669879836) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953460881) (lf 864776895597117468) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 1062963871671484496) (lf 53331750395977) (lf 53331750395977)) (node (lf 1108019665060905138) (lf 135255903092846) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117110136316053) (lf 1008901984982138926) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 109963242962996) (lf 3825655833) (lf 3825655833)) (node (lf 14967038103) (lf 7674728314962298044424) (lf 14967038103) (lf 14967038103)) (node (lf 3326217) (lf 1153035866164822072) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 10551960965571011592206) (lf 7379481334988652527632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620096901296) (lf 954862082686828596) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17248821469) (lf 129752305074196) (lf 17248821469) (lf 17248821469))) (node (node (lf 13490069641) (lf 13087408144) (lf 13490069641) (lf 13490069641)) (node (lf 1044936280432230564) (lf 8264961083723387158552) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15638077641) (lf 747682760227078164) (lf 15638077641) (lf 15638077641)) (node (lf 860233) (lf 135251071254566) (lf 860233) (lf 860233))) (node (node (lf 10035389090457605750792) (lf 864777994370547742) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987297813) (lf 105563719991326) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 6051198663690790535176) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 7674728331454972461094) (lf 7986896951) (lf 7986896951))) (node (node (lf 30238650327047) (lf 963877534855512118) (lf 30238650327047) (lf 30238650327047)) (node (lf 516157) (lf 116561118134336) (lf 516157) (lf 516157)) (node (lf 15101141145) (lf 8707908112678497615880) (lf 15101141145) (lf 15101141145)) (node (lf 3211543) (lf 1153035866970128452) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 8265096187314162008080) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 954863182198456374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1153051256911921172) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932939) (lf 10939990040) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 13959299099) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906717924) (lf 129754720993336) (lf 15906717924) (lf 15906717924))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 7822230222052832739358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 101164197019656) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206715971502136) (lf 7674728336952530599984) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118209782145171) (lf 1008916280780783688) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 123159530176596) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 114358605185036) (lf 1810643) (lf 1810643)) (node (lf 3227941) (lf 8707908152260916215888) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 7895918115857467949080) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035937878814244998) (lf 123151745400908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 7674638250666331865110) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 1008889885857701912) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 7084333436405832597532) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1062940781927301158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 135253218738246) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190542357) (lf 1597518) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 954849988058923038) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 6789149491433807593480) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162371) (lf 9003074054247129382960) (lf 3162371) (lf 3162371))) (node (node (lf 1261038683667218452) (lf 963886874261880899) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592303) (lf 7379562416274619760686) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 101164599672846) (lf 6241820701) (lf 6241820701)) (lf 3277107)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 10478164980977407000588) (lf 8264852992934283558928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 819754093328646196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 1153049057485979662) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637733513) (lf 8264925054926368129048) (lf 15637733513) (lf 15637733513)) (node (lf 14027399367) (lf 1098963530625744908) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 134151425392676) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 963856087936163868) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 7822320292945868685340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395921) (lf 1099008061853302892) (lf 53331750395921) (lf 53331750395921)) (node (lf 958565) (lf 17181884534) (lf 958565) (lf 958565))) (node (node (lf 117110136283269) (lf 98961147199523) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 117659824472116) (lf 4362543129) (lf 4362543129)) (node (lf 135804116164759) (lf 1153029265873731592) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244301) (lf 9003074058645175894072) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 810727102998806544) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 8265096207105371308084) (lf 614467) (lf 614467)) (node (lf 843877) (lf 8707601874500905631764) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 79169938022416) (lf 2885787659) (lf 2885787659)) (node (lf 1044936280432214152) (lf 8265006119719660945432) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8560226109437932765320) (lf 936833944576983060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 108863462883376) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015049) (lf 107212987547678) (lf 97316511015049) (lf 97316511015049)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 8707529810309797806088) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 8781587019075087368230) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546404981246148614) (lf 105558217064483) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516147) (lf 13422411848) (lf 516147) (lf 516147)) (node (lf 117661972889752) (lf 9003083039456151584776) (lf 117661972889752) (lf 117661972889752)) (node (lf 3391773) (lf 1153051260133146692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315106070263537698) (lf 6715317487938654404632) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 954873085387358340) (lf 105558351380544) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990851) (lf 107762206408726) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 819738698689306648) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 95667980976156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 15973179502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941732) (lf 17181376568) (lf 1941732) (lf 1941732))) (node (node (lf 3422740499) (lf 13087719478) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 127552476479496) (lf 14295916741) (lf 14295916741)) (node (lf 208914457788476) (lf 8560181059691454447664) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 118209782145159) (lf 116553870311491) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 7379508373079091216430) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 135249326424076) (lf 1826971) (lf 1826971)) (node (lf 3162407) (lf 9003074071839315427408) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3408241) (lf 10134610055) (lf 10134610055)) (node (lf 12282355879) (lf 100065759117336) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 1008922871206674510) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 7674737329858134196246) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 10940022812) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 7895990175650529263644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 1062946279485440048) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315726385) (lf 130855843250256) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801187861) (lf 14362632278) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8265105202209998159902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 1153012773199069192) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 7674728341350577111096) (lf 3227907) (lf 3227907))) (node (node (lf 10268893333) (lf 5756068777307456864272) (lf 10268893333) (lf 10268893333)) (node (lf 4228243487) (lf 7896071250339426730030) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 127552879132686) (lf 15101305045) (lf 15101305045)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 121506572181645) (lf 105562780467216) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 7822284277342989189172) (lf 141300197728441) (lf 141300197728441)) (node (lf 193520556818524) (lf 7674521155976508391444) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13490004103) (lf 684626310546522128) (lf 13490004103) (lf 13490004103)) (node (lf 12416491657) (lf 810731500911099928) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 882790748645785614) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 10940039198) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 963856087936253980) (lf 12282388627) (lf 12282388627)) (node (lf 6510223377) (lf 8707493781512778776584) (lf 6510223377) (lf 6510223377)) (node (lf 7852564533) (lf 1153029267752779812) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 954862082686738484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 12214435894) (lf 12953526455) (lf 12953526455)) (node (lf 14430150857) (lf 9076689871766028861448) (lf 14430150857) (lf 14430150857)) (node (lf 3408145) (lf 9002902928456405270596) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459918) (lf 864770298393133072) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 864791189248278582) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8707691946493453205524) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 954842291477438480) (lf 11476770955) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 954846689524039704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7181295691) (lf 10403102742) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 130853695766576) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 1008895937332641822) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025317) (lf 7084333437505344225310) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 6789077433839769534472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 9003074048749571244070) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301511) (lf 109956263641155) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 639052) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 7231790286609372577804) (lf 761939) (lf 761939)) (node (lf 3359007) (lf 8781587036667273412678) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 12148056197) (lf 8264843990133075312664) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 954868679756595264) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 129752439291926) (lf 7047258181) (lf 7047258181))) (node (node (lf 79174300680324) (lf 900827138058944536) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318524510351) (lf 109961632350236) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 2097307) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 129755526299716) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 13422362659) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 864777995108745246) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 135249057988616) (lf 14832804037) (lf 14832804037)) (node (lf 17248936159) (lf 8781587024572645507120) (lf 17248936159) (lf 17248936159))) (node (node (lf 7896026202252887867526) (lf 123151745384515) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499765) (lf 7896017207143898185774) (lf 499765) (lf 499765)) (node (lf 999920077649821850) (lf 1153049057351761932) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3309863) (lf 1153055658985029712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3277175) (lf 13355901063) (lf 13355901063)) (node (lf 15503646887) (lf 10201186328) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 1062934733338279944) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 9002947939163911618582) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 878307490923020316) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622097) (lf 810733700068573212) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436465229) (lf 1044942876092203076) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260282928) (lf 129757942218856) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 99516071190675) (lf 15033172035) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 109962840309806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 8560081958509419560968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 8560181064089500958776) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 684626313432203280) (lf 12416393365) (lf 12416393365)) (node (lf 1581247) (lf 7822320302841473335342) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 135249460641806) (lf 1826911) (lf 1826911)) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 990895282651873420) (lf 116557896908816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9445602264933595545776) (lf 98961281613876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321425) (lf 107762072190996) (lf 15101321425) (lf 15101321425))) (node (node (lf 10268778629) (lf 878288798419763216) (lf 10268778629) (lf 10268778629)) (node (lf 15637881009) (lf 7084369463003828371480) (lf 15637881009) (lf 15637881009)) (node (lf 114912455598217) (lf 1071941932995690510) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 127554489745446) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 810737553727979550) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 8265105201110486532124) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027391120) (lf 6051171642093026263048) (lf 14027391120) (lf 14027391120)) (node (lf 134706416615604) (lf 6789194543922755797030) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836387863) (lf 1008913530995081268) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288703129) (lf 123157516910646) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430052505) (lf 8781587002582412951560) (lf 14430052505) (lf 14430052505)) (node (lf 3277077) (lf 8707800059272789360708) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 79170072313872) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 100060793241654) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 8707800032884510294036) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 1008913528579162128) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 13153894427) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 107764488110136) (lf 7315742797) (lf 7315742797))) (node (node (lf 7674638247921714299016) (lf 11678277678) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702859460757) (lf 8264925058224903012382) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672045637) (lf 1153003977105915912) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852597305) (lf 7305739412282139934768) (lf 7852597305) (lf 7852597305))) (node (node (lf 118207768879239) (lf 954873077803057219) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 14227767374) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 96766418878476) (lf 778315) (lf 778315)) (node (lf 3490079) (lf 8707908146763358076998) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 30239724199943) (lf 7084261376612771282968) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217785703672605851654) (lf 8265105220901695832128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 6789140491931134230550) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 83568118751256) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 117658213859356) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 891802896575283236) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 114362497499206) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15944596496403) (lf 1335372) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 7896107270340352737310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295802005) (lf 8707601867903835865096) (lf 14295802005) (lf 14295802005)) (node (lf 140753462083774) (lf 8707908134668730171440) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 13745439023113) (lf 117660831105102) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 819750794793762862) (lf 12685058205) (lf 12685058205)) (node (lf 794717) (lf 8781325797102559870990) (lf 794717) (lf 794717)) (node (lf 3359023) (lf 1153052362060709992) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416508069) (lf 6641611576436974796824) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 738675560435449868) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 91270471270436) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911371) (lf 107212853313564) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369129474381430800) (lf 819740899323330588) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 44535523123217) (lf 936857584546742342) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 130857722298476) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 864786796906020910) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 117659421818926) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134471) (lf 7674674271766769500168) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 8707800052675719594040) (lf 3547567) (lf 3547567))) (node (node (lf 237595) (lf 6641530507245635469328) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 963865983540887598) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 8707655914397899292686) (lf 6376054863) (lf 6376054863)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p30760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440a85dc23b217544ae38e83150d9d1f4e1fb8fee8f271f4c43a8792a253162c23451278016001c0e85125800e074a891c23d04d243ac0444463886a118a3d4c23d029207841a9826b035e1f5443587a8a24301cc233434d84ae063c1a4c34d07720d2288fc58908c5447624e911b8cd61ab26aac5c503b30ff43ae41d583b2004c0ea4d259e1a3a4c1938e2c8e4734946aa83271a811c861f485fd215d06460a881908d9f1c8c31d87208d9b1b3c31c86cca23319e412d51178dfe1c7a11bc3bd076e182411b427b87f60ffc13d511587f20dba889c15103a53df67be8f810dc23dfa888c5050a2e14446334251847600c41284235840e0fd47f88235221f05440cb510d816a040a881c0b501ad3d5e81e83cb0e0a0c6a7a9cf551eae1b847a95031840e40c42eb417d82fa440a885c24522131a7413d510787ee108a882c6c31fa141be83782348fe70ed440187f2a20717cc208421f840a087a880c20b040a035287fc0b50209437e02c90dea1833fc486050fd86aa09aa87dc0150ca543e634590f7885a117a87ac42d00ca1182879c05700ca3652878c311079543be12286990ca543b613590eb8f9e1e02874c1590b0614da518c7130e2228c2873c0870f8b1f14872c8850f051f8e43a87e2a1c7153c2eb50e18242373286fc42d08be021c408c81111061e0286ec0130032041286dc54521b3223441ec87f1079435e21984a30082114a86ac66f0d8d434e25086ac84ab08ec8288254a1a30f9c20450cf87ce102a43ec88d0e861de63bc887ca19b177c3a450cb8856110a6dbc031007236da864c8831021431e11d8250a18b01a4055474b87ae1d2a861c68d0d5943061d18190a17f10ac32b847b088542f63798eba8e031c042eb50bb8642196401a82529b6736cc09081131bd936ce6d9811b1b8d42e620185b881bb183c201875e81b3036400480dca0170fec80550afa15e185a85bc60b0e6a1d7285ac20107da067411450b384020fbc077822aa00b0f9c80250b18c3242be20690ad90ba217c3ff45b9840e08d226cc6072159134e26985b909b13fe62f486c31ff142b63b183f70ebd109e3008201033e089c0ccc57720ae1eea0cac19500160662212c427076e10923b6c04b089d1dae002876d0ed542ae35a84bca15302e406b446b80ee11aa3d5c87f0f5511ae21a85910d3611aa84fc4010ec10b6e335844c8217015402b805900a6014408e810b1bd639447578e9b05b60a24770909f0d3a3b9c39e82851d81427e1448ee1048a0a1413d8ec106da1cf4773508d8cb20942085c11d021e015402b805300a210d48468cb71bb6392472582db0d3e042c23590670c1a0fec11a508d823a047c02b805300a2427c7588ded1d3a0b6c1449067050a3bac1b68ec30e7a3bca3d0c43521191dd63ba87a08ac7162423445558aaa158c2eb50a786220dc2852c04b032d428e00c81d2a14305440eb509f80a2119621a8464a13b10cc121804d0045426e29785d6a133122c8474c9f993e175a84bc679009a1142406c8531019425644287c4a1271bfc39b44658b16123c23250918922423e3489084a11b162c2478468a117054c1e5434180920d040cb47cd8b121cda3bbc7770f991e8e3bb87a28183082c0605089817a0412843c43508c9421621a8466a1071a5c840c69f05d541d621a90748eff1f0430c877f10c141fe2fe8603178541c600c81da8f6f41c43db507d8ef61ef283dc2db055541e68308886a0ef09ec34c869d0ec141d634f8466a0e7091413d482d905a41c644a88548317062c0be8022843b17cc10e506f82ae0f2a836c43508d541ae82d8618a0d310d434f846aa0cf091434f827aa0cb0f7421150638a5e15a23c7c8750f1d41561029054a0c32254416480b82e2202c3cfc86b0f3d417e37f871ca0bb22144034843912a210a419c7af10ad1dee3bd8832a0b7222442b50599086225444350578ef2211a82ac3dd043d414e180841ea0a3203442987caa09f081c1058104a09b0bf417c8a26a0971c4c1eb874ca0931ac4364503f860240fa823c7eb10fe2232822c68f0d59410e3d9889090e31dec4385041911240ee1ea903aa07f0e8c20e4fef873e3fba81ec24704920f2a80fc3e5203d40ee2f687130e9940e61f2900ea06f405c20550358ef61e6409247db8ff21ebe44587ae8f37405c204477d8ffe04943be879a8ed31da43ed82b6a067040411b503182b208d2817c4370872175a816c5290a9140ae2948576a0530bf420650278816409680b874ea047038c7fb502187d21c4c80fc40b202e1d3280ec1ff0bda084280dc2fd143140661c5871308121d2c80bc8890ff140561ef81810821404e10f821b07be065a808c3e707ca2f72807c30b06b540362f6874ca017081c0dc8234a0131a34803c6690d5940161e9840ca00719d422950018f861f3e44187ce82130424008810a90031dfc40048638ed2218c31a486d85a621b43efc8950fbd3ffe0a880229ffb081c11b4ffb84ae0aaa7fcc6f70e9e21bc444c88b11113fde10082fd07d210341158ff58fee3fce44a87b68f7f217c3df4ff1873a3fbe1ed841c8f671df43d94fed8a023fae2fd8618843b08140c1821c9fd319243208207046a06ec0dc87368823081410e440f88220e9c2074fe783fe17841e882109fcb08042fe83e90451187617c86d90df1186e30e85b50c35) (ReplayFast.packedGroup 6 0x41a042c05322ea204404251f38ece47c63c580cca18b07c486251ef87e23fc28f6c067025202d48ac51eb806e47a61908252a3cf01841a9826aa3cb06d40ad51e380ca1a2c89a487590ea11828f0d0950702094a8efc79f0f91477616f90fc88bf00e48c782530a72117a8edc783212a431a209c76508261d8281cc7cf22b2453400c9038a0671a2c03282c709b640ca8acc68b00ca1f3c8ac8268a3b30b9c34c9072a33305448cc91128aa7156c2a941ad829207840d651d7873210728eac3f1083d474e30b91d18fba215a852c1512149473e82e90caa39b0aec32951cb8c821b1a8e4c6b7238f02dc15e51c587ea108a8e1c68d22a542fe26290bea3830ff41e551bf8776087a8dec36103ad458e0309162a3771a5c836488b80ba222a8dcc403236f183c7fe5039869e075a61ec03320712d7e330918e969f2d3c5af819d18792d3e0d0819f169d46d60d08460a36701048c351b189ee42fa8d7c3dd082146b6189815aa35730140d58be0945f28bc1c58a38a007183c11945678ace400a8d4c06d210d469e3b987d6a347131c86551878cd611428b8c7f70815450e05c90aaa26f1a0487b512380ba461a86ac68304d1423634b8468a0ef44dc8a65039898e42fa819c87521f1404e3388450912b033c011488ba3461a2c1628874910b0fec441c6091ff921fe2f883df043d21de2f8821a90eb205c222826890e71e7c002486b8d3e11a2434c69108d1219e073876a90bf015c891485d840a404a429c6852285214635890d4909f091483b484d80ae451a318c0610c61212e0329170906f08ec846421183fe0842112c201044908ae100822a849f08ec127424d84760932129c23b04a5084e0ff8212841f07fc107443f885610fa220c42b0881111e215844690530df481c422d840208b2114c2010451089e100822684db08f41364265847a0992230c42d08c109a611e826884cf08f4133480387fe40ca059c80301651f0640187c08f6b200c3da479d90061e72413c85f10b91fd642f88288f0f1fd43c3477390a61dca40ac8531029208e4398826903b21cc40e479990e61e623f5c87f0fd51f7644587dc876b222c1da481f9116208a3f2c8950fc91fb644a87ec8ee321ac3b847f190d621da25dc87509751e2644287888f1b22143c6476791061d9a31ac8690c691fa643386348b87213c2e147e790a2170a3f2c84b0b851f7642685c28a5b20dc29644bb903e12ea1dac7f107690c3e3f4830e8f131f9418747718fce0c3a15bc7dd056d02ce3c480b2800b1dc4002476f8ede00123b3c76700091dce3b98004a26719bc89951a58c921b228d1c68b00ca137487b5169840a45a28d0c69708c545d602f9174a29b01948a64377886a0dda890c435224109ee122827aa233090c88c519f8cbe0942874c43921d143e603290f89b6f00d46db50ab886e42aa859c60321651db6219876c88cb01dc23242db88660b6a3d0c0770f41056e104815a857b091c15e44bd886e12f210cc2050431086e102821a84430814110425b8486096a227c433089d1156219845488d310d4234431b84920c6a29bc4390a6d08ce10382328473081c11c4231840e08c2806c3d9201911462198450889b10cc22645918d36164285bc3fd216d419e03c9066a12f10cc84b519d878a0f041b8519b8362008a8ccc0f500450cc619883caa32f123484251958032034a403c06d0fb31a5c84245418ce2458222fc31d032d11163fa87d8888700dc21687d10fb222143fa8807102e110c222846108be150429e85ff108f12cc2e188470aed464e0048106a23f1a6c88f483b911620ea834c07920d1464611e82cd04d1463e215844484d708f41355163847a1a0c8b15143847a45d41669142a31b1a548a9518b8222021a884c075048a0db48845135847a44d28c4c5c3108f211c43f884ea30f1a0c8a3518580e641b28c1c06f03ad46068758082a25301dc89445538aa6175a2c8c43500ee164423447a980c21ea28bfc69108cf10d403684668f23220c3c8515f83e6457a8bec019021945263359148a2f711b435651798c0e18b28a4c55f22911fbe44a87ef0769434e33590d2a2af1a448ab5147847a451a8bbc667209145d634284e321ed45ce32486dea2e30d4c8a6516f83ea00f4055516d87ee3fc28b5c4350d22126423344538866114a8b4c5f30435459e31c86dea2cb0fc41b783b908391e9644187a48c6318c4317916386a609aa8b0c433008e11428afc58d06d207528aec333065a0f2a045c23d011544a63488435092a44a28adc6450c8e008a8acc2bf020d44de89b8814a2af19ac8ab4563886a1a3c24a856290cb22144328634a1fb02d40958106811b08f402b808b8d1243f2000c08b000202328abc48b0d594556215802d0889454e35886dea14307b48505149886645228a8c7af0f71439687288068acb159438e514f847a1a241ab826aa293012c8a4514d847a1a2c135514b8806183c3ae51498942114a876c23d03c60d4c876808aa28f0b141345145857e04328a1c815226e09a28a0c403227f183c2dc513d800e005c33a855d08a544ee82e8812a2731cdc34a84d8a26f214c3eb45878b0e160e2c185d6a26b0b1c13451338d92192438e507580f241d2898c6750aba435a801c433200544be044878590a61e121bbc69b00da11a21bac375077e0dda896c03b0252)) (q (ReplayFast.packedGroup 6 0x3bc64b84cd18f112361048205041630f4011896712c623cc053848d114d30f6102896511de257c05388a3091b13e40648c86866f04c482741fd99e208241058c8b19ce07f401182430c7e191c6708c3d19f21234680896518ee0cdc3e8909524461ab46854c77991631dc4af4cb3893a127c1544c77840a23bc12180c91146029c154849d09ee341a246d085091a122c1544c3d99ce090c6708c8b040a23bc32392530f86257c3e784c70192341c45183371a02421484880a705510cde10582070d16019419b41fd99e2339c64586d10416081c219843519f23404019868b00ca07f46708665218e30f43e141fd99ce10d468080650d1610cc67c80330c7a082c103825b03fa342c14d8c77023a11cc0438781187b1f3c19bd14704d2451464e41fd99ce10d468080650d1610cc67c8033079207f41e184710cae0cdc659880d102a463c8658c3d21ee11842f184c10a5217fc3ee882f09d6037c16282e9128132ce032868b0416081c3eb912304d21bcc64e82bf1a0e04c40814337886633e421a8d0108e21a846738065006631dc156811d066a0cdc0438cb31a1e1e0c82e8b5e99e30824105824500464c84645932319c209fc1418cf11a161cf468987531a214c8e2198cf9006608144b188f301924c7e9918d0b086633e43328033086a34041478c7708e64c7a991c8a7086a34042198cf908e220dc4ad87cb014e1e1463b8059010d4c863618962a63f01649234cf788664c7c4b184cd19ba0a0c3778cf6a63f31fc14186ef19114c76104820b128224fc011531b833e089a813c5df204d4c6635a85d6a62f091c12282e8a62b17849415313838a072c01153118b2614bc2d9530f8bba4b12986c3fb0c1a07342dc530b87f606e4118530989ce4c1e3bd8848a60b18340dd85b8a6070fec0e48230a603038c28192ff84561edc30d479d8f3a218297ec22b1f3b1edc30b4d9b9f3a366c2398fb2a5f711bc23e8d7c8ea3179438c875121b240b297cc6b309794bde2c085d6a53706041a442f187760edc138929a85db0bc41e082eca5eb060c8b452d987be4b62979c26f06e94b7639a92dca5e319b412d52ef88021d7a976d26125814bae4449276a5d317c480a52df87ee1d8c96f52e78bbe412a972c53502b54b8e1ee903f87e640fa970c5f107ba10441fb876303ee108296fc3db073e108295fd2bf11194b760e08372a5b70fcc182841ca5b3060410c529382ba4a4a963c3f3258d4b5e2f4874ea5ab0554969c7030a6d498e2f8926322f14b461ed8420a59f21f480651798ec645e2823c0c3259d1efe3df82d28fc3146c7e847bf8f7e1f82194d04706514b3e0ae8218a59b09bc17552cb87760edc1dc826f05d61d4c1b852c98bb6184a963c3051fdd4b1625984d4a587028c0fd52c18e221d0a95fc83d0a9109e613c9114a57b1dcc3f451d787e2475a95dc89324ed4a8e38992a2a5730e5c20e52b78a1a184a95ac77b09d520a63948828a5671e6c3a652b186164abe38c9296a55b17943a192610e994aae36184b325531d3c953c7f5099d4a9625984cea5470c2c94bc3d7252d4a8643288129c030424700529f89ee187294ec3d30d864062298c53102b54a6e07d82e890831ed4420529990022202116c60301de08b294bc32b0fd622343a6529583020d1a949c709068d4a4625984eaa34b18ec8d2528f8a223fe2946c5e520954a2e3888748a5130ce43675287a0fa13aa942c6092015499e1ff9266a507059410852818cce1b1c32086aca4ff411c195527d9112412a93dc5e50e221d3293cc5bf09a949de388900ca2e744e434a9172a4eb0634208527387ee1082938c83d0a8949be18283f3084515462a885d6a4db11642bd526b8be246ba934c1a106b5499e07e8882a4cb0e8c1838424a4c71d8c1fb85f107ba087c09b8422a4c31de444647f58fea224292fc88d0ef21d1a92ec4bd0bad496e447882309a9496633791a50e3d495e13782e8a4ab17c482a4e618be2087a6b4c077210d34e61f88399084134d67308d3900ca018c69a4d399cc235a40308d389cc3015402b80591cc1494e3328250a4a307ac889524f80a6045c041524d83ca47ac3e28000a49719b48614fff80de3ffa924c68b04d1491e128811d21cd49160a9831aa3b301c48ec43418ac20d028bec06f22fa076a921c02b023a439c91152418112042c00051cfa39e1e0a89dc5050a2244ea91fc6070eb948f603987d8a47701140a24b5f8a862d7a91cc77b0fcd48de01592358f0648ce84a8836a463190c8b9486789ba437a0d6c7810f4a1f3c3c1823d23ce0d4c0a4863304ca219c0d6522f8642093289dd0cb227643e2292c49b0a49485633c9214a45b1f5c2368785010d48ae331832701061f14129445f8cca117a914c60d1ff9489e4228572a44b011c22752238cb20942910c679009a115290fc3f11fdd487635b82bca43700b4044518b804e014c8c5521982a20cd40cb52178b1612244355215809a114a909c5850afe175a8efd1df04a548462af876ca41f1994863520d8cd612748b045678096159a905c4d510461f9a904c66304a144d63439134a40f01e484c520186464802902c077211d480e33290caa3ef1a448fb52018cc6094a8d1c665234547fe3428027023e136c86f51fd86220dca8fdc6912241477e8ef8170a3f3021c8758268a3ef124489051f58266) (ReplayFast.packedGroup 6 0x456e1c7840e83330664114514587be0872439c0ad005e21ca897c601033e08a288ec3f924ad442e0dc83fb06dd44061e9927aa1f717b41094795824a1e543cb8ff3103e49e411550e780e2442a86ac0c904250d7e022825a86bb0d7c1d7835c84f709ec2dc509d8bfe14a49848574a123015c86a445fa0ba425422f5081894a45fa828c0390cca463a804c06902a207ac0eb4ce380e6338a689c32704a531ee3388c7a9a2301bc086433780ce0cda686c66500723432687c0ab03f20a9a429c06510a534365af832704a9342e01c920e9a13005c87d4d07893a404a681ccff03ca44bc3e54c8989b6322265dc12319753406332924c99ff19948f547a58f861e940d74cfd8056400441b4cf380a6045c6794cfb800e036a67cc117010d33de3668ccc99eb4404003904e99e748dc0434cf18cae432a426c68b109933be243901299db41ac3a74ceb8e6a0de2674c69905ba454a19bc129066d339e16684e323562cf2653c2090416329a672c6950dbd338e099904e99c311b40434cdf8cc60c9c8ef4cdd858a078c1a9924f21d6099266dc7c52175336633a8c7a999f40048634ccb88e643da65dc665007232e687390c68f230b7c0844633840a03620d1c057010d03c611e87910f9e09a413280f10c66068c3b34cb5821e0422659c007021932c6038810c995f17b41ec874e995b3fd42054cab88ee47fa439c87302e132a634b915298fb000c65d8c7d02260474648806718e9327e01c8665193e494a653c63d0c7e008a652c6710082127c2284c3d987a330264fd05121951d460b48750866f026c19b4c9d8c7a192c3654c9b892248ba64cc68b21bd11068728440992b015c8c09134991f1a3c3b04c8b94220be450b4c898d0a437a1e1c3c90786082c103810d21024482642c7830105320e086813a98ff19cc8244c7b893631e62ae844c80071b340014c7380b211823c6c2090416456a2e7c667191912463e28082831f063c8cf40039976000c66643c7891e1f620fec0ad02260332001c1fd0b9e000c1e38c74891b40048cf43c7891a01046608041007a00fc2668491078e1bc465743c7899a0ef41e384a90fb22eb4656847119621a34803834b18f112463c684a90fb22eb42488c3d998a11c4665478d8136286c0908cc88923081456c803d007e0ef41e3809f054629d41a18165171112361de83c718e6010401f803d0dde3224248878d091a027c1518a7519060d0c1c68b888f1b1a342559006892331ec63f8c85077a172c1e385d3191e0d2c2b48c3c800731f400186ef1995063e3e587852481000e08e85cf03fa00941de8205078e063c125823b0cbe09443e187cb0f0a12443c68003085a0164923808308e611dc67a8d0900960d2c657832715a22e24063815f0ecd000e248865f04a21f2c3c287c70f1e1f0c11d868d023a01ec0128c9908da000c0418c8b027e48f464a4c8b804a081450d89fd114a132424680c700961d9c0af8cae8007000c02980cd0992322a64cc65f04a21f2c3c287c70f1e0474923918b00060334264848d193633fc245923c8f1b063c32f82510f961e142e781fd004a082c1039091193a491c8c5805900ae32643c68ce4993b1244346846d192a11cc34690d319fa325e315851a992b197c12887cb101a009468190d319e6133438884468923197c12887c70f1e04740128491019a000c923846d2011124632f802509921244649846d093a122c923805919fd324e2ae82da9917326c91e8cfe8bab1a3488e4491899a19a432f868d091a1ab42368491248e0164679418f8b9e1a3408e81fd004a082410585d5031e4274024866d04ae0a6463c8c8b091a323625386ac99171a345c4900708da322c6538cab1952015c32e838d239e020a645c20515b205bc0b28bb90b4a29d263cc5cb040a174c2b486c317122b645dc871902de32d20c7c02519b2015c6458ce318f21a3403d8c8d223a1c4c388804f1712063c5dc4c8b823a19a463c8c8b191b1bc47444c8b8d1a44743568cdd08da1974640d0cb21ca021a63cc68d099a132466e911d1d1117562e782830baa082c103878d85ce04322eacc81023a01ec0fe8025192631e405685d50f061e3406684cd19ba127464545d580a6009404385d5249d322e03d813b0a3d3206141828d19b531e609f8e890992286a61ec543064e2e324adc5fd25f917560f281e3194a32e4025912919ba11cc66f45cf8dca333a0fecccd0792082c10485d50486008c64b824b03fa0f0c67b82eb0b9d17560fe83c904120f0c1058c8112b617541758245004630f463c86e5191931e62668c78987b08144798c8b19c20324065931e8bab08241058207263a17542e78d0d19c20b1c164803119ce327412281030046043c98f45cfa63a082c103810d0412082c2e78245004610cc61e4c7988661b9467d45d5a63a082c1038c8d0592043463c45cf8b9e0b241628ce88b9f17542e785cb0ba632541638c9e990333bc6598c8083fb07f46778c81192e32ce104820b12b613242668ced19d610cc01182450c7e32cc2284c97990233bc104820b048642740118ceb099a258a0fec1fd0d86256a643c3d118ef0fa4205495b8412082c4af89630045123624684c9098a3212246cc87099a33d219bc20904160cdc2468c970046259c4b18c7712b5325e4b2895f12b231de2798cc8987b081c4b389631236))) (q (q (ReplayFast.packedGroup 6 0xec05545cf8d1e173a95dc3d9203a1ed495d53bd8a6e175a9ddc515024d4ee625884d4a76f01a40eb53b5870e2aba9d9c00b03ad4ec61fa8ff0a277199401c913aa75f07341b953ad833616e2998c5f326614eae2f484c90e9d4ea61f2838308154e9e3b28ebc909f183c201884ea74b0f4c3a653a38e6a1d829d0c19b04514e7e3fb840ea73b061c1a44b6b8a0a2daa636c51118d92dae99d80e316d51e5628885e30f294e6e3538746a64b043c992535fa6be43529ccc25706851b5612b8348856b0ad436a82d2824b1414092539781c23fda9c7c26f22154e260c28342a6b30f4486a534f8da21c94999493b874224ea992c4030c1e4dda8d5c1f30b7124ee9a79325062249e41ef8181068619dc9c483f9235624ec137935906e14c96087831d067a4d3c9c482fd07a64e3c9ab840d0fee3fcc992539587d24cea9a7d34f06220bf49c483d304de4454885819b03822ccc1f4840d0fee3fcc11493938c022f229c8c3d307d210343fb8ff326762f0a9a7c2fd07a62e7c1f2840d0ff24d3c5de538f87fe495c98285a889a7142c21e84d2a64b2ccc83f9324a71b09249ae538b8e9e410c87d519b836e466a9a9c3d326a610329c4c10f06120c7419e82fd176a043c2918bc309fe3ac29c2d35f20394d063fc840ca36f100c06f91b6a06b18049a04b6ba06a1ef22bed38508b217042be4b6196c22dac22c8b6ea70f06c4298538589fe116427353839fea08a29c0c3ef04554dfe444874ea6f317b41ec937904214d9e0809366a6fb1d948a552ad8e224ab29bdc0e107de4ca29bcd04320194dde9ba92d8a21b44340039102a6eb3ff405a9342a6e7183c80553719ffa02ec9a1536f8e3a0d1a9b4c17b0312008a553c38f070a2a9a9b0c3c505d54d7e3ed840ca6b70fa41c78cad225d4d065a9840ca64b2ccc9928bc296a73fd4115433d867a2d4a8b3c765268144161f383e9167d2d4e3b282fd2681213e4278071236d1cce31b91668e3706840f3433d960644149af8765067a1aac399863708021d6c977860b0c761cdc33b871b04de0aac05485ac867b1d94977860b0bee037449d84010eb60bf41e9846d067a1a3c9ad93570e6e103437f87f71fe64d8414a828926d20bcc06f822b1d9e0e145a9535b88021d6c34792ef0c16037415f83110e5e09bc88a91cd05d60bcc7848ea9052a0a8403786871d263564082802b0032217c0ee81d2867b1d9419e87339d9e3c3439f8efc867b4bbc30585f701ba24ec200875b05fa0f4c19e873326ae10343fb8ff3173e2f249ad8b32867b10043ad86ff25de182c66b82bf0e6e47341a7831107960cf419f8f091d9e3bf47498e2d0cfa42ec13787c31d524db63e78266a39b0f141dd83c923994dae55f81ab14d14da61e283bb06894d9e07f8022a6cb05dc01153638b7240c40eb4c4d954e31340cf8b529e873d0c1c78a7ca6c33d0c1c28b9e92f325d44bc8652a6bf1b4417e83d32222408e7fc8bbc927724ec811860313c9408e1e989e5204624ea9aec31300452c0e58191048f7f42cc1f787bea6b30f7c102831126b14d6e0d58228a6b31004399872f239b40f48e683caa6af0fa41f28b52a6ab0bdc5c053538ff24d464449100a64b0fa4992534f8f5e43545704dbf81c637b26d9cdb31b7e3ac408a8de4a69b047c6df4315862a0f2a9a5c63b0c6e1cda9a4c075109d4d1e3019345995a42d29a1c5b91ffa01bc083533f9fea101a991c04708a9316e00c81d696072c0c3b28c5b0a0a31be2908ef49897019c8014b6d8d863c12581c37b07a64cfc35d876505fa103c3fb87f90ffa3fcc44488710e9e16d42f685e507260e845b6925714ae2c0c58c90b50a0a4c8c5664b6d957a312c63790b50a0a2db4991d3230ded4cfe3b282fd267e4d061848ebca67f0bf415f8ebd053a0a1414f82911d523c146ac8e931dfa42443609001049d4cf605d82bca677038c99cc60304554cde8a58ce501b94cd629091111de94cce30784030ec14cc60c68220a65f1b7432951058d9a4412996c2f7200947ae2f991eaa20b1d946158505184a1484882532b89f24b12994c60104554c9e1f4822a844b03840ce8224a64b038c11553238da2037298fc3fb07954c760cd81e8a4af0f7c92b531b83564c3e3008228a5af1b0c96b530984b20aba915c3df082106b603081aca277145489d4ce3806a48aa66ec05719b90f0e67183c2a04f0f4c81353018bf64c020c7c031031d4b762ed8548a1db015c87652b78bf240aa689c6631a25332e02c8ccaa52b0ff496e475187ae1d42949c4f5261d4a0e300931aa4f30f7c94a527587aa4a0a917c035245d468e01891a2a37b055c8de5147808e035a296c05d228d0c3e218852c8407090418740b3840602ca3b8c2410ee11e261208788856f08fc15b4769847e1da225dc42f097543ee1ec90faa40700e4901524980ca4922178c30305e12d7e01b8b5ea4a301a492852578be649d290bc077242d447e21a911ea49b0fd4441501987a64062401c207100546ce1ee821c86bf19cc1af486b894a46ca03cc07910d544660269118a4830fd4982520f8bba4ada8ffc5e107aa185c4199314a3d7104410f80b50315477e1ec85ed0f5e222410892932019473e2f2816707b2084288ac26f2229076630381d8a1ab17ac86a51ab862206e41ca910b20060b9c8c0c76501b945fe2fc85e10c2d) (ReplayFast.packedGroup 6 0x2b02a49c5fd0efe089aa48c8a305ee24faa47c97301b5523618883fd06dd479618991e4a9170fa42065489a712045c08d8d4c8ab33bac778873f1d8515462ac8550a90f4ccc20185910b714d960219364a90b44045fe5483848a0a92a40c67126450c661fe872f063151fe0c2804ea8fb000c2eb547b8f6e08a29c4cde527123ac27cec5fd1f3a08a2a3cc3e916a5470618891c0a8ef4d2c82f5475a8ea371c08e8d4ca8eb04840918d14a69b3ac49a68d44a73f3fcc9cf5473862605dc0ad547181c225faa37c3df040a4d7681e935d079551b603681429d470b241628ea2a8d7405c20754698c8618dc38e53c1848609249e053ed87a64fb49d253c18ca218fc9e05467a2020f4c81b546596420bdc50454638bfa0fa4a30c6190f6e08aaa2fc3df040a192499e8314a8bb0fbc4ad545b870a2c92a2cc6870f514bf62fe83e925f94fee1a386ff26df4fec9b75457904e186aa2ac5f90ae5316e0088c5aa8a7416495b541b87de44baa02d40520954cd60879334a6d70f74a0d4c4da6d63132883c3dd220d4b461fb92d0a87f1c4ca1f4d03805a340aa28d1db0111513e2f9821ea89b0e5c1ce831a9a1350bc6848652a7ff01bc0e9410382064fc29b5d3ff26d5512e1b483a482af0dac0ab521d80124872081c0190026040aa24c713259d3426684801d02050de6124801f002a074c1bc5447854e0a9405486aca5df182c977415782ae510aa22c3a104ae027c15254438e0a0c6a820d0410f7249a2a20c1ff04022b32a08c1b328214b461ce92d0a8570594a15543f8e2230ba791c2cd1e4550f61e9874ea8771b3c78651c587ba4712a1cc3a3084950de44492d6a4b33f4492c8fd6a86b1b0c5de410580360054082543384de0e6c885541587aa5052a18c38b081d50be00d8015020550b636b86a30df150663948742a803006400981069bab0f64a004dd19ba2506460c4dd187160e0461d431986320dc268ccd191af2374408f8f5c9a33375409081231a3137566ea811d1b494a5e38c85e502d24a5a95cc3f125714d7e1e8935ea85705a458e542987ae4b5aa13d40d20864a32a12c3890fb649d2a11c243048a0a9aa10c4b309f213aa06ac03b01a94e462f69390a34f10b48d3477d8efa103a941c0e32505507e06e82df237150762f5932aa7470ff49d1541b872e107a195c16f0e2a0caaa0cc38518214f8e1fd93e2a71f09bc88e82ed078a4e3a8d3c065234e4922a0bd41722394d86113819b25e644543a99360a82f0f1488a425f84be1ec2a0ad0410ff2504e1c5840aa03b0f6480e5411862e4452a07c2df06113d0e1e583b185ca3d0a16ac0dd22963fa467242d185aa0ec41685391a72240ea80ec7af11124074192900ca81b0f542f3816f04214abe2f6816f255d502e1f2840aa8034f2c82192d6a6370fb498d53b583620c6a9d9c6690e3d4e4644887b324e94e2608c8d44a65f1b6c99752a192764ecc06b518187424a825b0c00703252a9e1a38049068924ee008800701ad0cf612b9388844b089419e91b9154e50048c082df274d0cf649d8393154e089449d83f906220c74087826f222a0dc439a846b0eca3ba49c88b5d067a2d829c8d40127222eaa581c46d24052a9e112893b060247ba49dc93b154e0c740878b02954f0e7449dcb9f281624ec3b28ecf154e4ed249dd40b12762eaaa05c22508020f6c180841ca8131b3478254078e22497aa02c5b70aed500e33686690691500617e8baaa7ff06840ce8b6ea7fb192432087368d3b4bbc3ad860b0d3a1cda9c7c753271d4fe617283caa733091c12282eaa62f182c3b04105820a4c5a9c7c2e306e14c960e481c300454a86188938ea4d30fb499d5133808601141a4497380864e62112c22512e6043c8999166a43b001c0835133873a0892811c60f26853d0e05d921c92e70e749aa47bf989602aa3cac72924d11c9e29a85d68d830f7c0c49398844b3d0c112876485631eec12fc7ab03cd0896811925707ee2e0417d82251666183c2dc82b104be098698685ac84bf2f1c53e871112e625dc4278b9f070e3b2c74b85ad0b1a162c2d9913304be09842b58ecd1d8211b4763872708c21b0435e92a08563408c5c082fb07ee08949928b32844b495c5e383df040a03841f7879514fa08943df8bc2844b0fbc15883ab079649ec1888887173e3fcc1124795a4ae2f1c96c8bbd01861b0c3ca49d593aa276401153f7910e49ea7a1d3f726aa4fe449d810f06123d0a9fdc3430cee0d1a9fcd3f717554fce1fd8370a63f0c4498f5355a6aa4fcc5f853f7a0460f7c93953f5807a064a9f9c2f71755408e8118ae08dab061436a52bd84c2097c95e53f180de0742811d02317014fbe2ff9061108613ac2e08576a7db405c20653eba02e40329d7c311275d4fa639b9332a7cf0fd47fe502385f60f645e185050db2408a9f2c16725754f8e30681cd04711efe36c87bea7c30fd47f753df8c1e40ba647c68d191d4f7617e840ea7b716343b047db8fb6102a9ecc72927af14a40ccc601033136fe2908dbea7a7179c9e953d58bce0f449e9c167042101ae033806b05d109e60de8278a7a3059c81653cf87ea10829e6c3bf08414f2e1ec90d4a7930f6480e538b88e23642625c069189539a61ec85ed271538ce71981df1cd14f1e2dc806f1ff94f1674a8de5059a3ada9e1d0d90e914f0638e8344a77f)) (q (ReplayFast.packedGroup 6 0x94626489e513b211b400b825108e611c47758d4f052e3b1421b80c3026a43ec8b787af0f6a389442b88930c36403419288be886f1324128847113ca27642368eeb08e6353c14b8ec50042005c007801d1b9200cc21b875522de43140558e251caa07740a4873d10ae186c4ea473d938a4074405873c8eab1324128847113ca27642398d4f1dd604c46f781391d66372421b80330c96191431e864f03fa1e3c404873d10ae186c4bc473d911227148068661088d10de325863d099a1b1c77b4297802e003c0fc80ab027204c414b828b1d6637bc74594ef1d3d094626489e513b211b421a8017001e3b7c770847f0cae352c21b8ec103f202ac09c813502620a5c1458eaf1b8a37ac7438e9b224640041284437899210d44ec8ee11dd210cc61e863d086e193c4f5871d0aa21cf43aa8ee693d7132421a89d91dc21cfc77249e58992279421a843313d63b4423a8ed493d711bc23d8ee093cb276426449df886a10cc76e846f1dd1276623686450c7a1ab24e3c47f2715258e4e393c891af08fc12083b48c530fbca70462385f240122fbc5ed254e32ba29ec8710de9132631484c911ae27ac31183d90bda08340ff864b0c7a008400b800f003a27542fa89e50d8e12cc96b86c3110e224466687b3205e4f242fb853d0fc9132626488e1aa1e33244e88ef491af235c2d0862911b7192c322863d0c9e25e2314c9630c4618a442b87af111243ec2668cae8c53132430d46238992188c470896307b217b4a7492d70d8616fc953462391b6543421986230c52330481748e189922382474c15d279123864f283d90bda008400b800f003a4aac4ea48db88663b4a264c8d711c213244ec88db11d12766a8984c913b127463138621205d13264d488910f6643ec264864b0c7a10cc3638ed693530f6496b499f87b6108a470c8d71cd22384474951313b123a62d089d091c339a446b89c510ae21ec29c863d0c9e1c7446d85ed27ca267c2cf88e90c2e17ec470499fa5760574388942709e217b421a843313be54644cf89ed095e1a843a3874106f61c94394834913520a0c1fe90a693bf277c30b48db8b4e4f9446d5519a84e4f9445f80a511d122fe45f8225133d545e2648ed6aa2b1c444e849df8bf617e44ef53ab87b21ebc44493ab21f5544e280850d139939a626384c51cd1271e8218cae938b1ebc44493c90a86403246bc9b911ae0f64325863d0d8e1b0ca748ccd138e27043138f049383181c81748d79382271446b9512938317fc4de48d78b3a165446b93e51381543e3158cd72a1d544e4e395118bf626f2a87c61f0c4a40baa86c4331db9542e2a18446a39718dc8e555098222020aa83c053023212040434d7780aa35da8dac7cf219246d41354cb980b200ac65c4d778056078c0444d719aee35c2a82c3dd23d5540e2638c9ea9e71974a7955018f1e20242234c618a1a140463054ff8cbe431a876c68b08ee048c876503787b240dc65751f9823a015c8fc54fd80be137489b54f3806653ca804c34f0ad64022a7dc0590052079404451a7847a469a31ac23d0df60d5c31a844504d9486e02a81e3243553e601690bea433012490c54f78cae11fc8aa40f380ae044427180f2a0ef41dc87a54f5808a04ac8814027804e047c04354f3899a432a90dc47f243553c62ce91a89ad3162c6b454ef8d1614b4a76d0011a1553ae00884bc86cb1894909427b86ca09eaa74c50d0d8633b2a73c3dd0431539634686990551538e0b3825f27a5538628b80e125fd537e1f485fd21614bfe2fe92fea9bb038c2819462a9b70e14a0554d98c120fd42dc54d7805a19748c742558cca0952a6ac067015503ce05682cd01e5534e0158086a1eb1a2c87a54d18d0a218aa67c3231f4538d61938e34a99b499c36f54cb911232baa27c3dd289d095612a8446947b144c28b8a3c9faf3a247eb83231f0d532609c842496c3004c5b054c787b652bc21054c5833a0fb47ce54c38bda184c82d900ca2a34f248a88228a98349d48a8912ea97f21f49d244bf8e2217a429485f92592215442b883b111215143a68749075a12fc3f254bd87fe183c8dc85b903624d9aa5dc6f710e2216aa5cc40b296f42b430d54b58d22118a1adc35b0e8a1ba41d48408940b14045025413879e504a943c0ef250d4afe2fc86169e8b4a3438c92be9aef35dc23f84791e890f0e91e83c2a8230e6ca0846d587421b529c3c179270d344e01a8d12a62b0f5498a54b380563a2281cc06f207103c602d80f0a33301bc8cc4ced8bbe33b23edc3d10fb54e262c593888327064c06d54b1868a159c1a141938032064a9bfc3d326fd33ee0088cfa8fb71f6c10951e582ee4792485c711121552263d791cea8bb0384a2e547b87d244ba9c0c0e127014e2603b84689eef004400380d29ee351ec30c4f4f8bfa1eb43d78ff310ae08ac08d86189e934e24a448d1d024637b26becd7b08e235f26bbcf4908e63d3a6b9cf7108e63dda6b8cd771ae211c46b95497a92e15a2a57c3bf076e0d12a56c61b215a103aa55c4cd1b8d52a605d83caa6630f7c998531f840e4c7aa53d1df10ad52961e88212a94744cc88151e58a6a4792a50d097089a1db433a8348a93f19ac229549d8bc217742ed8b12a8eb17742ed89d0a69b51d49a6549b87be4e341a3834504864da2a4cc19b1f39520e1219482a92f425c1a454958192) (ReplayFast.packedGroup 6 0x4f7202fc05f065a226444d820504424ea4817889f116a182c30d88c9117508861c78611001e08842e285f311720f4c95687250eca1d624b3c725256d25261c7891b85fa52b247fc5170c3523263db947a914f0f3c1c4840a90170f4c39046858c1a10a2325c6070eb10cb6196864584a2236a196c611065a003c3b289c4865b0cb4a88800f135a1844322863d0d5a08843b28f091dfa0f4c37386e119d9138e3728eec865b029c19644338442192a196c251065a10ca21ac3fd0ebd10ce236810f044210d42198f091dba3ba46ac8685005a322486f8ef509c6129c6fc8efd02661ba475e464b81ba0cb60078764803b037c00e431b8ae23aba00bc3f1002d0b8e1c890a6846b380c7918f6a80433a9c78382cd1bed007675193c4801f017c00788f2802f0e448fe400f801e202c29082e2801f0c1c40588db001e4c844a4863d0c9e1c7432586c9002e232478089bd23de2662007c00f07ba081417182210c960084327801d07ea53847fa860f266646e415e90b911fe0f2c1b494e7065a0c6a007c949002e0b8c00788a70c1e46e447f823529cd229e4a4880b11b60b8c278861b10aa215c7f98889114e246c4b6927b074e4cec4b349bd8bbe253ca62891a9293495c17184f11016236c30d88571112177c825894893730884999860f1cd124be835904a802f0b8c00b880b0a411d5638994c2802f0e8c051830705c618f40078017258e096c157863d0c8a323200bc3a301460c1c00b800f003a0fdc3aa94e101b6320a210c3f320a50b8e325863d0d96108440582e291ff003c00e812d01ad202e11084d88eaf11d42408d848b97179429481691e89141e8c4902a89f713ec4e68507137913ee27a84fb137115a699f947a89930f6c74f4439886610e40c18568898f270498a44379b1e13246cc442981fa10da14bc4c7098a372a110c29711b6544c1104297844210a402f829711fd0b8ea8988da8443088464e93211e09088664e82210eae0b8c3138764899311c46d44421a6423bb2171d02f26423332110c4c908520f741fb8435001e10e400e822105c616cc2d4860b0b96035c10c81ef03ee164c3a984208b970f7432586450dbe182c21a843924de4b6c3a98c3c85c710a410285f3236640bc30585b084430f74102864b0c8a088417185f3205e1d5c93786de85c7441c21483f704420b6410285ad0c1640bc1ee82050042193c18380a729c2050ca2693f90b950b6618383a329c108861ee820507ee192c00e92ab07960af4110903f003a192c15e82e523720b8c8838429086a008400b84390b5a182c16c87530b2607441cb919c85b3192c31e86cb26423f42110c42911b60074325820507ee0f7495583cb057a0b948dc892f05b2003c06b85f32366165c81782210eae05749b5841f06f6177c30a88590f56232440581e6a5574aac325864506021b7a955c3f70042193ca2694e0a20f10a41ee82050c96191421a8021002e10e436f9107205e14842f994c124de4b6c3a983a3072e4aac2d651078c96191436f83010eae441a39ec64b0c7a1b1c327871d1e0a1cf478654c18c961914a6054ab9da652ac77654bba976186aa70c3dd083921d674e868b00ca21d2a6fc3e907a240a2a60c6df1feb03f48dc49a787a64b5a491d47b1fea31da2e5c64b003a172c15e83ca9017202c4d3819f124522d62808517116950de2f083d129bd50862ef83d329bd271621989c51db928f62868a3ca80f11e46c351d1a3a218529f4c82310b520b64168612a7bf42b420553b189ea1862734d00b1cd14ea610393de91db017c476538fa4fa215a497c5fb0bfa24ba9c5c3fd0c1e16e48a5836908494b161f794c0a5770e4421052b387ee0f2a92dc4f70966496a3aac64b0c8a183c20191b9201616e407e86df0ea936062f38715205935cea0688410a9127b64f68d731b014aae0e885929e870c6c7a152a789ee4b12914c5211dd94756183916ca03b0c1c9d84e9f872247522b4c5f30ad13a2ea03910093b30f6c4ec4e878dbe4cca734c6450c9e35f639b8cc588064c12660c60f0bad30f60f9859293db35f423c847f1ed927ae1e992b293cb0f5c3cd928c93331c444cc49dfa86e215a4ecc31107220d1a4eac3d327512746188839107e20dba4e2c4351dd227642388efc938320cc30d49998e2626624bcd42120c21eb247bc05f11ed24d628c86ac88530814214490b86164aba482c3f5245123ee173810691c31a1c8f348bf87fa4e3a405c19d034224d2404c60b0bad095601c82548f1f17f41f68f708eab191432781bb27d11cf636195148993017c479443787fe3ff2128c05f0c9618f4a8782510be21b1c47f86c31dda0a5e27b890484a3017c1288297138110a62f889c0852f081447d82050c7a193c2d0890b0e3a3342128c43504a1017e21a84c900be09461288297198a11bc470429793a2277c470425188663b7466089d080bf13242368435086627944ec82511da23b4c76a84791a920a5c46d861b10ae1ebc44493c9201a017c0fc873f1d7d017e0178433086a3b442148017001e02ac09c81311d5a37a402f80ad0e7a10dc3b9815f119110de11e823b086d1cf63eb87cb2246488c21bce9905023a1214bc251086610d476884c913ca276476a84791a923b4c2368017001e43ec6e187af0f6a04d442b889322de02ac30d900d1c3e07e445f83251d7d)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c01582530f861f3c8a6808d1b8a158c6e748cb821e15942038709001a005400d80d320a612322b0c0e51bd9101e1fe84070aca042c087863f048a003432882490486006c1a7837106de232c0698dbb1b7a370438e85390ac215746da8dc31b6e199467f87c30f961f3c406914d231e37142368590923f425491748cb848a159412483710c7e0034123801500363d3c88b4407803600342b28015021e042c6e680d320a6101c76588cb12560fe4a178df5123e0e2ca388924923f247c070897a9257006c006801520a6090c7478ecb19a2091c12483cb042a38a419089449197006c006801520a6101c1218e8f1d963344122824704920fec88583cb042a38a4190898b071e232a2b2c10b021e003400d839301ae15923ddd0ad081d15f62ef92be8acb18fc328871f1b9a1236389894488d342241794407840a51d2133c0e101ca24aa113d479081d042e113810f02160e4c1cb894512a60f3c1fe826708d2245c1f4848d0fee101c17a8104891b0fa4a37446987fa259430791b90b720da43ae876105be0bf428294ad1d6218ac4ba4267844e042c1cb895307fa0e4c4a283cf021e006c49f949107ce101c3fb8ff32046254c49f83e7289a245a085c227021e042c49f826707f6245ca1780e11bcd099e085893f044e32f4087903d05f63aac18484191d9d042e12182271d06091474b864d0c7e09241a782bf07f244541b8810b0fa242548cf86c91d8d042e8a6826704ca3b04341810b0b223b1424c8d46844f193431f86c906f60914124822707fa0dc2113c37b048a09242b2910b122e07740618243298225bc300822708da02a415283fd06de066c234830112a60fa41c58229128a3fcc96c87f729be23ba234c917021e090c49f942f01c237c46f0818f1a39089e1bd82450aca53044b78647002a256423482271d3611644b2422786f6159412282492216245c11380e312c9089e1bd8249069e09142b2910b002a191ca608469091a44540cd8959122e25bc3008725044e1ef43dd877b20ae15f44b2448d922e043c121893f285e03846f88deb1bc212348a654c184924a522b2c8c706f6030c31f86510492090ca5e838d128a0f6c1a183450aca0574384821f26f223baa5ec8c7071e254aa4dc3b706dd26563888994a8eb0fc41ee903ca8df3fcca26d33b12c9509627b9290a7f3380c8dc50a784de429a9ebc6c3143527de28b850113ed1e76280850d1565049e093879d0c314e6617793991c05097e12f93c8a01f06ac1c0872907da403a656ccad04514ea62f287dca71b0ffc441497992f243529b5c19f1f394da61ff80fd04614d9e334905ea6cb0fcc1808ff0a25f0f742f88e61225e10429aecffd278e36129a0c5f92331194e398872d0ca542b68568616a39b4edc00590c4a25f53648ce924ca04b0f4c812840ca05b40b48e6912ea67f0e3ca71532f8c0e1d8c1fb875c9007182440144cfa7d2133a992c60b0eb14c861e785ed28494c4e3048883001e16e2955c3e905630ac41145287871e0f4c49152379fe642ca8f5d287216535ce2f3816f1ae547860cf93d6a39b20f43dd4ccf8056015c667826aa3471a2c6398811034523ee03888fa990300b423e80571901467605a8043001d33e67fe87a7876e087a3c4c05319f10d460399086835f3bcc6fb81191aad053e0a783510f121e9c0d7519ba5fe0e9c67651998bb6185a439d3c910e643ea818c4032061465e1e9927b202e27528c4c5290bf215d27b8c5fd1ee144960969102a20f470439b50ef8d663ffe05c84bc801f003c7ff50b9801e5412852c00f2979414e007949aa05f003c9c64feb801e4d727a7c00f28dd3d1600793649e47003c9b44ea3801e4c9274fc00f233539a6007932e9c07003c9b34dcb801e47326c2c00f23d5327600793128317003c0c54c8d801e4662641c00f21dd194e00786528047003c0114c6f80aa078c0414c61885a534261ec68300ae00ac61e826b18c20e1c0444c618cb247843c14c3d80ae196401587d10fae42543c28253071a02224e6d23711b527167708ee50e7e3b024decef70dc63baa4dcc06d232d219e08c8866935b157c0f790a4933317947a2496d8082113a4a7c02b00aa02224a0c15103d600f422f491b91221ecc98a48f78d862e22479c6670d9123b68d190e5004d236e02b94d2919311dc65c48c58e2a094a45dc69f271122e601e806903d602aa45ac15520620edc2084583840e17c42c185b8915b140c7f5489b87d20f442f082130f5e3d3c9a0489585fa145c858473d87ee4c5a31ec3c507760d0a289c00f01a22252220c02d0882021a27dc00b22490cb62898c6084a33dfc39d8fce80bf3b5c2a18f00801f18f402f800f11d9017e12888db0bfa0cb41f4805f09f617841e892fd113642bca6d840b01be066c17a837b0e7a2504a0b894e8e7b0cb412888db0bc20fa42fe83d105f242ba27dc00f11e5017e12888db0bfa017c3ff88270c36185c39e85a509f5227e1f483d30815226e12888db065a22661f48f9c8e7b0944a3a88da8c9f0e2c9ef464587a2536a31ec9b900bd10e641e8824865b0cb4007c43904a2003c3b2873c8873495c02f863d0c9e1c7c21c405f80be1912196c00f11ed017e007805f065a22b4219c5170c221d9463742218a2e246a02fc05f0c220cb421988b50c3621844008221118a0bf4a104221871e) (ReplayFast.packedGroup 6 0x14a491c4d0f9df61a2c17a824b04ba11b423c847508e2355c7798edb006224ec0208d0f2446019c3e18df70f9e14b249dcefb05ea092c12e8dcf109a11b423c8d57006200ec49d8d0e909b373c32c868b00ca43ac6ab802b22161f3c42690911bee0afc09680b5020e01bc72d91b528a1442e0158659218f1f0c86350eba1d61f0c3778f03194a342c76d50eb8f9e47b48918df69117222c856c6f31df5222e4458df7215a373c8f687c31a163b6c25285411e060a8c32f94ff1d9a00d41278e2b0646159c78550ada0663c1ca818edb094a42b2860d0071e1542b63798efb0d1a540c88d8eda80631a2c09a81311b9e37dc018852d29de1f4476d909510d620dc77d5009928238ac67f87c30f96432440690f520a215ac29c81f10b5d2506345806512821f44409826b201243d2853cee70546396c76694ed1095414e84a8d0aa07b236c8758f1e91db23b46818dcf206346747155021800e421a43ec5df0e2621f482547a7846608c42e287a68f27002c00381d681e70b3407987932491405e1e890ae9e7f183c8184dfd87da37f26c0c16f1b013cf601b950a938f11ec4e34f1f80ae44d2171c3f105c507b60f692189c9311d4a7e4dcb8cd2445a403c3c11b950f0e03983c28927124c4034df3847a4af26edd3c726c51a76200869c9b7b316c9504379848a0de23cac3870f291c6e1c3871a99a300c49234b538c1e521a19ec3a10679260e30586530eb926063b290b692ff4f7c30b496fa46e21524acc2f519a238541628f3a929b091c12492b2926b4dfc3fc41878742061a465c6470c7e24d2085c2f511e6254c323863f0216508c4b788c722f62562085c8cb05ea23cc4a9824712fe25341c9810b1b7a228c4c0911d197a037c48b896507d231dc3018b5293030bd44798d1c92ff25fc46388cb05ea23cc4a98245002a007c00d834f07ca0e944c0893f1306245c0e8819d1c920b140868dda9307003412380150036100c6db8f4f079a2594477840b01561ffc2f68975104e3fb24c0c8c711960bd4479895307ca00341238015003610046928f4f197a37cc48b934712c925fe17a88f312a60914123839b074225346de83e529b61fdc7f9897f1a3a32f448b840105d2037c99c896492ff0bd44798d2491970bd4479895306f60e144bf894d118e042c46588a292ff0e3c4798952923b0f8c200840307fa25fc4be83d3123a536c1c287ff28ce209c4c18595130e177c7f68980923b25f448e8015003e076c4c281ab1cb937ce1e888ee803b00749e28df3058e378a6ddc6470c7e091412180a30b4e36ea788c6470c7e508c78f948292571934323892a822b0f441f485fd286e103408a8b5293c324dc85989e09d730f5486a4cab8c0e1d7a4b4c53724b902ae4778cab0156165446393e512d132ae2ce80aa92df191c31f824504860bd4a2340ab815623bc4b78cab07d20f944a69285122d32ae4af903692df0dec1c2838b1956191c31f82450486511c17a893f12de25144a683e7200a523494287f70336245c7f9930e995709144b78945129a52348c08cab0336245c45183e90c024e0ca6f4cab8c8e18fc12282430606511a055c8c711de3ae41c78db70bda0f442028647002a007c328824307c232ac692840f0ff21ebc44493c90e9a0574384834901560c241c9873703ae4ccc16f90028157101469280aa9957100c3268647002a19449338907299a44fc8dc906d1a3a1cdc1b48eab1d823b240958133025e37047618cab1a8d3ae675c838f118d3ae61e888c712de248c48b4db58726429a0c3c2490486061a488c7251b6924362f28711297d241e326864724ce3a1a0c3c343030e4f02480c5df11eb0f4c1c590208697177c746830da0b64afa055c0ab07260924121815d06960f3418688f50bda25344ba83e5215e17ec4b248f5922223d42ef83e5120217ec857430d848602ac1d0839306f60c747408eb9081e00d468987f70f921fb43cf88c71e2223d41f29197120e05cc2ca830d0f2a2432788c1670c8e19444a689690b2a1cdc4b787291d7502ae323863f2846520c78880ab1e3f029c35640aba906508c0068015095a02aa788c2430c8e18fc12294468acb15941d792969d1f0c2c94b4e8d8bbe4e9271bd3eb081536de1038db69bfb06ac9ec4de18bfa37362ef8616920f519c4834cbd848a091c1ff8cbc9b7b0f3c4a24dbb8d5a0aa26dbc40320792566a41942311e609141218959071e029c2528499095634944518f3d1e7e3c4478f913b1e8136d620592990e8934964a982fd1145347649f82f912a534562fe938099a31b4411a82c9058e37f2479c3f711e52646389899091e723cc4afc6c312bd26563898994997b03f417448f399ee23cc81e498b9c6e39141918e2e91e70f6c4c588f32845262e1ee83db001a007c20b90c1128a18fc328871f04863492479c64d11e619441218ec71d1a4ecc4a283231e0122ae38988aa92f7091400a801f0492074c9f981d68ac73a4c76783210ac524ae7fa86df01b9232e0519482824b038c0924105880204122b2d28d202e229a2b1c32326f1101e300819f2555042e0878245001a005412482430036042c2b284070e12158c1fe836f11960d14829834907b6034c0f594bd1b81232e4a28713080d099e133891d01c626022b1c243048a15941558407021600541a788cb1b7636f46e08d150cc6)) (q (ReplayFast.packedGroup 6 0x3c0a26eccef1e0601c477d8e2b006a20dc3e187cf04d20afc26e86e11e0d137634b86df0c721142148c04d05223aea265c6ed1de5127e3738ef286431a0c13f428585223a4213fc2851d4d06b60978ef31c9237da0c7d0751d4d0216083822f295101360388efb009a3a443748f07031e19e4824404d809a37dc038808503463c0c6ab80311d4e3bec0d68ee708f21bcc02c8ef324861ba46e78f07016a04b447d41ad80623a9c77d867b0d3e0b9c8a940859df6063c6529008809b01c477d8085009a355c24f9008809b0214236804d1d2201c477d8e2b006a33ca0d1c6ef1df502160268e9100e23bec0d18d5700a61bbc78185411b9e490c04286e908f2001c78387d91dcd068e02080858dde404c781404d80e23bec7158679009a00bc0148dcf1aae0a0475391230fae20540428ee71c923bcc24f9160831f1bbc781404d809a355c140804d1aae01c477d8ea722461f5c40a80851dce3924779849f212d02160388efb13721a5c33d404d8cf201340388efb1c56045c04281e51d9a09fc75391230fae1e140d1846d08a1021684b808509123b9a042d09708da045c33c86ef010a1ea2038ce2b00e237dc0c78ebb035a3b9c8408d570052481c75380311d22426403b8e5b19ba23220d6c18f1d7638ac0d68ef3241a12746e783211d4e425c4348e908643127401890971d2106b60c78ebb035a0a3c753803105363a420d6ce2b031e3aec0388df7023613746ab802908ee3264753828d1d9a53ec42f87830c5e425414682831d9a47a4748418f899638ac038818f1de637dc08c802900a60a7c14a82891d9a3a4475389cd0642020c3c181ad212a396c12991290c5e3b9c42fc47710cd063e906829f1b9e3b3401782a11aae273414a8e910642063a265c2a11aad063e6fb8053241a373ca848783212a0932038ce2b031e01bc033807300e2396c6ab8ee71d4e217c748848b0996232614c8ecc899700a487684cb1de5063e3358e2b031e3a441418ea709420a5475d829b0532355c7668029139a132c7798123192a24ea265c9cd241a373c08e8c950995122e14a8eba831f38ac0c78ea705123aec2458ef3241a47dc6e78ee710d300d41478d57023a01641468ecd139a326a245ce2b031e3a9c1448ebb0cd6122c250828f1aae048c1468ecd139a31e47158ecd0642355c1258f0b0692338c4fa805903f644a4773448b8512122a3d4cf0720923c0a245c10f09e212841478d57028a15049038f031dce197c464418f80623aec0c78ee7091621a491e856b1e0e1a1c14f8ecd0f52327e2c58e5a831f00c475d8035031e3bcc644c49d0266147a0c7c0311d760a846ab818f08ee043c09588db1912373c3c18f07212a0b7c8e1919f1e05217e0188ebb0542355c015866b000e01bc72d84a1229244f42298e2b1e1614e40ef85678292337a0c7c0311d761e8477d82a11aae0a7c766818f08da11dc7738869247a45242c5856b1e0e38aca2c8e5a831f1e8477d80311d760a846ab829f1d9a2734015805701121e0c3c090950f9e43249008f0b10be38ac2b3848b1dce456492490f9016a063a42fc7a11df600c475d829f1d9a0a846ab802b00ae2734044878121921e0c84a832104a618bc32f885f1e060afc8ab8ee721f2136c68749cd83ca4524715418f857e136c6e78f07031e470c78147a180623aec3d08dcf016a04ac8a3488b8dda3c0a3d0c7a11aae120408f89cc8f4300c475d829d1d9a121e89880f18e7e3c2a018c0311dce03c46ab84871db6420477d900901e2355c0188ee7090e3b6c84087a08933124c33d4487890e222c7794487890e37dc0788d5700623b9c3758f07247a1264856488b890e37dc0788d5700623b9c8fb87a189263bec33dc6e91e0d121e0788d5700623b9c03684871de61bcc8b58efa890f03c46ab805d00623b9c2498f0729da44d2078c0311dce00ac2438edb11163bec3488c9f08fa3bcc3d091f71cb637dc33d811701e2373a64fc88b1df6121c76d86650056015c0188ee719a2373c33d8df723ee32ec779488b80623b9c377888b0dd23c0c15f8ca91e0d121e02b80311dce327c77d8cfd226a448c7838df7247a121c804c6f31de5327e01891571dcd19ee0188ee70cf6342a445ccfd212119ee162805719aa1f0c3e587cf0f0a44d413487891e0e19ec236847d1de6450c23183650a3503c601c82c524a602b407887c289971754783403180ca132c44580311aae11dc2398ef31db648346e785d51e0e44d437287d11e06425463d92091e1500c6445846d09961a2c0328c9f1db611bc779803105463b34a7682690a5a479c15f8df71cb6019c8c990c4993f21ac265493ba1863c1a445c4cb0d16019449d8d5711163bcc01884ab193e3b6c652920d1e06373c8cf8a190f861f3c17d8268993f132c49d8d5711163bcc2558457214e40241518ecc9277132c34580650056327c779893b1b9e334408e91f90cbe40f415f8f031a1f470c7834c9f8056132c34580652066048c78388db0d1a1e0c3c090950f9e53fc1348f03057e454a49dc02b0996483476d8665218e1a2c03287cf04d214b415f8df7025a02d40849159109b01bc8a044cb80ca3bec32c8d0f0996355c3798cd1109a3bca265cefb1a1e1ba4669888b1de624ec91187c30f961bbc3e790c9101a3c0c89190f921ea32942ff8edb193e414426584c1284a) (ReplayFast.packedGroup 6 0x53dc6788c730bc614a4290920b018604ea0d1c0210345063e02a8c9f20d900c60108efb00623a443748f070dde31fc7814085810a3aec03880211df61bcc0c7408580423bec0428f03099612a4038408580e2063c1498e9104fa3c1c1438ea7010a008477d804d1db601c44288f0b1a1a38ac24b8ee71c9225046fb812f22821e4213ec0211df601c4373818f89523bca083c0211df61a0c0c7407180423bec0268edb00e2355c016810720ba53dc84a865704fa3bcc37390bf1e0e3c0c35888510d963c2c339871504a63a4213ecc971e1d06b602b827e820f1e0c0268edb00e2355c0168f0f020e0774044805700aa01647538e5b11763b9a083c783009a3b6c0388d57005a008477d86a3020e3b9c0d68f070dce3bcc31585b10b16396c02a827d010d06b60268edb00e2355c01680211df648f46fb80532a0e021c1488ef2820f204c3c1804d1db601c46ab802d00b2332c63980870ad614142d8862b1de5040e3158f0e80e301c475381031d76008477d86ef1e060a2c766873f1e1619bc083410380e20a1c753407180e23a440108efb02063c0c14986731d76041e37490491e0d040e0388e9100423bec37782931d7501c60108efb00623aec0388ee701e21f4414e8ecd22c60972078c04d1db600e401092331df502160268edb0072008477d9233102501c60188ebb009a3b6c01c80211df6195c14e8ecd00e2204c40b9095088a094c1c0914c80e300c475d80211df601c409c81ac80e343d42b580211df6019489b80311d76013476d829d1d9a00e403887d120ba46c428f8ef280e3008477d914d22c60d3c72d81f1239900860108d5700e203c4753402180423b340388ea7010a3a44018829f1d750216464802180e23a9c02b804d1db600b466983211d22021401087d10fae41743c28815011207740f281e31c56396c0a8912906823b9c78590f521f219842ff90cb22aa12cc2f1853b0a0d02161908e91009a3b6c01680711d4e11cc23e8ee71de644a48fb8295010a396a010c0711d4e015c0268edb005a0084402880f21921e1c044808703ba078c08781031cb644a477390f50ad640e2010c0211dce041c8948e5a820f008477383211d2201c47538057009a3b6c016835323ce18c4132868721960afc78391c31e061314779829523ee021675d8cdd1bed00861908e9100e23a9c02b804d1db600b466a884b2492453472d82bf069e008440b8787020e02240438e2b03ba043c024815106823c2c33091550a72065c197833b010a040e1908e911bee045c245408580de0214081402180e23a9c8a6834f24920afc4258e5b21ea43e42b5841b1e06470c010933322f9106e2ff804d1db600b4669865d29ae432c29485e3108d0c860268edb05ba01c47538057009a3b6c1908d031c560dec016807b1aee02240438e5b03ba043c0a891291dce0f1c77981af11da00344bd845f0ad6204c87a43c7894e147a190c04d1db600b4236847308fa3b9c77986912252396c8038f0b24021f2c3c28f0f18de0a46315827d821e148a038c04d1db61a4c147828305120a346ab8e911d763b34016807108da11cc23e8ee71de644a48fb8e5b1bee078c9278783212a4804860407180e238ac0268edb05063a44332828f1aae0a3476682891d7609141488ee700b233446e7827d0f064254190427d809a3b6c01687891aee09f2190c04d1db60a0c6858e908523013476d82831d220a4416ed0530f050a460388e2b009a3b6c1478d57005a0a3476682891d760a0c74882450f1235dc6fb8e5b23ee467477995031b9d01c60268edb051e355c016828d1d9a0a2475d82831d22079467f87cb0f0a493c6fb81071dce47dc779807108fa3402083c47329f501c67798d57024601c2078c2a105363aec0188e90809b01346ab84a301e101c61448eba809b013403891491df501c6078849b1de601c47538107217901c6078804d0abe122424d92211dce3bcc0388e9084fb396c8ce8df6820f03c40838f0709363bcc3768ce91e05041e14880f1a4220132038c683005618ba026c1071d9a01c477d80f104fa013477381071d9a01c477d8e2b226215746ab921508f253ec66d8e9084fb013477381071d9a01c477d8e2b08da128c24d8d571de60164a7d8781219244dc39f84db1e163c1c428888a809b041c76680711df612240268e91242a1574078425d9ad2396a026c1071d9a01c477d804d090e355a026c04d020e3b340388efb04fa3a9c12e8c3c84fb122483a404d820e3b340268ebb00e23bec71586810d0619f47738ea71e0e122413e921700f20a1c16e8e911cb615ac6ab9067217601540ef8149069e1e92083c04d1d7601c477d8321009a3aec083827e8523126c24f41079c560a4474883c709ba355c02b841b0012001c0238dcf08aa3c2c68987c30f961f3c3c2826911b6462c15f810f020e37da22ac41b008e373c1488e91078e13746ab805708aa009c66c8ef288ab01c477d8e2b006a48d220dc2911d220f1c26e8d5700ae013475d8e2b08aa3c2c68987c30f961f3c3c2826911b60afc0878f0f08360c2222ac6750aba1152317c7a110be37da26ec04d053a3aea1e3c2911d22013475d825d053a355a12ec46d00e23bec12e804d1d76015c23c84811dce3bcc26e8009000e011c1e38dcf0c5e1f0c3e78269057e47d4010462f9c56344c8cf8f0b18f6))) (q (q (ReplayFast.packedGroup 6 0x20ec2a345f78e2217dc8e746738bda10ac21892770cdf1c4486d465789962112329c38f113d152e1008431085e18043ee88450a95194617e864d8bd21b0c812464787d20f4c1158ff3071e45c231fc71127d918c63f293f68c5f17a447e45f7a4e21ec22e1c6c30bed159e21584310e22179486d91008ac708042cd85a10b4e158c47288e30c0215762f2855c8ac7166c2d085631076159c30085c30c5e17a44e7462f840210c421793a88b87180410084ca8acf10ac21889e70acb1c442f285448ac716842cd88450ac616d42a585e513cd158e2d0859b0ac6180c30089dc8ac72114100854b13ce15762158431085e1c442a6d2710b85152e218842d033e15d229ec3db21e1144e2a585b70a99141e1ab8cce85e71d4c1794239827208e2270ce331af1137e26f8fab08e63f0226fc47f08f23e6a26ec38b0ac9132e21784310fb9127e1ec8cec89370e141c38381152512661e9901e84fb0a448df80c0835f06bc13e448d8c12090c2dc42dd85ba253a245c31d0e261b3c7654487840a22d42eb445f9382473a22ad33307fa4c5c27d4445847a19845af88052192318436990f8883714f44474415882a106c528816f1561106e0b28169161d10565798a9502ce30721bcc2c500ba0992006c00d13050d06006919c86770034329432f801a4c4a190c00d27f10a9e006935c852f00348974291801a144a007c00d001d09fe00690b884cf00348524247801a3d12122c00d1e45090e0068ea2835b003474f418b801a39a209cc00d1c0504be0068d848217003464e4105801a062a055c00d1919008e0068022810b01848a7401f8432086c1db801b8b8a16e200ac0350acd003609c800d0216021430880ab274d003608589750272005404280ab1b6e45041ef800d1e22241c1b4827e801b04e400a80851b6e0f7c11181ad080618fc328871f0c9a02ac3648609001a091c00f801b12be4d0c7b3939911562644368928e80e31d947b440158c7e193405586c9002a257c75a401580e204e400a8085025d005605582470486041404286470c7e09140068015003617c43038d1d08020bac7a782e91e220e9414882a90d5a232c316859b04cd0a4630385f1001a007c094813110ba18b42ca82678ea60de2082c0851a4a02ac082942f1bca099c458889d01de22a2082c0ab020901c609c8291010a02ac31f86510eca01c438f85a3132a0a5c6dd8d24852f18fc32686c90156257c7b3429181560a4209cc0ab11e604e2148c10b1d7904e609c812f815604ba142c689004109fe3078403015632f432686470ca23c4436f83a51afa1d82124c5ef0b5d04be08593a6820704bc8dc40ab82060c1c4a98285118e02ac17a83d3122e0fa420687f70ff23fcc444947b02064b5c4e48603216642d4114819b06060914124897d130a0ff467540ab81563fd408140ab8c9a191c36f80dd050a1d94307820702061934006801f003602ac8dc85f104fd0a1614882850522040c17a8297126e0fa41e9840d0fee3fcc4f08303130d0a5e48b82f5284214044b242918c9a18fc32880ab25d2168c38f86c9132a257c780428582061d94495427f825621dc42e84bd0aa509f614b8dc284bb1b0c81b41afa9560a5ca8b41ad879a0f4c6db89248347177c45641878bbe41ac9464107a1d2175a081c1030612041c0c382bf001a091c00a801b034624747a741a38c7e194438f848d1e19063e2008caa830f040c3b2810702060c2417a8187001a091c00a801b08023d3c4a2848d031e035c43b418f82ba257c1c583d320321d2c1d7927e830f040c4a941078206228c0838765027302ac4a9410792a602ac99a410382060f741ed8419082a090c47785631289040e4a68207122e0c04451893f0ca218fc32682230c8e34240708c91129903c63b28f04810b0f74102894c80e30f7c0c3404d871627aa01fc5df204900c6156803f054d009e0a4805b0ecd00860108efb009a3b6c013847f1aae11ec77984711dce124c78380711d220a4c018407180e23b34013846d009a3b6c0108efb08f63bcc2388ee7020e11fc6ab806d010a3aec83a81391d4e45bc71590bb0f861f3c8f3825c810b008477d804d1db6009c23f8d5708f63bcc23884991dcd01c60108efb009a3b6c013847f1aae11ec77984711dce124c783829d00631ba475d4027809a3b6c0108efb010a355c0818ef3004e1e0c82e94f90d9a3c0a013c021009a02140388103095e3bcc76d8d57005a3beca838df700e6009c02b8ea70d3e063a013c02100e201340428103095e355c0188ecd1db63bec90d8e5b0b1600b477995071bee022401381dd03ca373c4bd9030806302146ab8021020600c475d81ad1de63bec3738f0703461e0c078828483470084038804d010a040c2578ef300623aec76d8d57005a021c01381af1b9e01cc8ee4103810a355c13e8ee700b2013476d802d0346021c08781030a41068e0108efb04fa3b9c340804d010a13c40188ebb1db6355c0168cd30f061e0482e90c929ee33c40d18c730bc612cc29485ff0fce3c3c438862b0a4204cc09b8df71b9e45d4a7986f684fb123c03841a38d02332a018c0311d4e008477d86e91e0e1a640d18f030d6209f417386de84fb008477d80710de63bcc2478ee70d023c3c31581a305ea013476d80851aae00b46698df70f12045c3c1878121be417486484e109be) (ReplayFast.packedGroup 6 0x10c44988999124119d6100842f0862177c8e945638bca1e222a6c42b086210bc2f287190a99135e0d6914083c3078421c88e70bbe135a277c38b0441135e21c88e7085a10c426b872528aa415c42c85f90c26140446f44d78ad6135c46885630336075420184ee8ac710e447385f9086210b433a85750356158a26bc43911ce17e41fe84ef09ae13fc4614675886210bc42287dd0402158e8a088c289df10e447385f9086210b421785750ac62124100877b1186183c9998ffd0da2037c27788de8af3142c1fd85f304623ff40e185cd052209f42ae450b81f24c0a27fc431085e08048e941e18af2067c0f084d711d513ce2ef83b387a60eca0f0c579033e15cc2fc84f30ad6142c33a842b086210bc2ef83d323a60ecc27f8cbf03c2157c650467583364504493430d8bbe0c3482543b3886210bc4bf83b323a519ce28989308a17067c2fc842b085e135c49889290be6177482a80c30a1617aa2fbc42b085e177428785eb8c2e4fa426845ab8c1e152a2bcc573085a10c42fc857520ae21646e64573887225da2aec10522d1152e1ee83f5054d13fe21c842b085a330c27f8cbe8a270fd400d91ae8a1710e449c84f5125913fe24485aa89e714e42b584390b59135e0cd9140899705a428944399082135c29c84390aba13cc26584ff121d132e42084d70a7210e42ae84ff1082136436884cb265e1c942b9890309e713cc2a584d70bce10ac21886750a15152e42084d70872059c0b788e525be266a285c50b09e610e442084d90da2132c41789dd085a10bc274860301be46e4499450b89e610e442084d90da207fc26584d7086210b421793a9105e13944ee44f389e6180426b85e703fe17ac42044f3899621042798841249a037c26b842d099610bca6c819b213a179c2158431265e1c942bc88451076151c0b3816f11be4b7c4c944f389b24cbc36887250ae624b2265c84109e2132c2ec9178899710e42ae84f3138613c4420932f22f21c942f888f903fe1e8426544f389e221048bc85f10a162104279854b0bfe17ae99787250995152e28489ca89e710e44e984f313b9142e0ff88fd09e6204a26bc84109ae17ac2f78439086210b4217860709b24cbc3b186d10e4a18b427885a30a1608042fb854b0c0615cc272890f105e17b43ee45f78402239446086010bda132a2a5c7630bde181c316850b0872277448185ed0a95142e26c86d10872157428589c31266493406f87d713b9142e278932f0e4a1364368850b0ae710c4216842f0bfe139498385728a174cbc392892d0aba10c421694d9033615e4424881d137613c428544cb886210b426545eba65e1c9426b89090bda0fdc0ff85eb25be265c21c89e7086210b436787130bee24c430084ca8bef1574303842d0f524a144d291ab07023de22f5c55d087216ba26bc4390aba135c27fd2e10b5d135e2f891790907187c2f891af24aa081435884d88873120c26b8595087224c42ca859d11c6120c216932f0ec642dc2c68589134a067472844398ce610e226bd4d9090b163499744398aba10e424288f909fa240a242c48324c6135c24288ae89af10e424185950aba13fc2f89255235e030c0ae84d70a1226fa26bc42b086210bc2f18547107e208c36184d689ff10e42ae88f909e6240a21cc5950aba13fc21c890911f2159441f881d0a1510e624284830b2a10ac218842f0be249548d780c302ba17ac45b85e309a210e42a345eba4c6120a285c42b085a1cfa27fc55d085610b427f883f103a1cfc4db44ff8b2a13fc2b2890889ff16544e784830be246bc0ae842b086217942a344858b3a165427f850b090a273c33d88d8890b142c27f84830b3a1654215842f0bee238c242881b103e17ac4849255018617a426845eb885610bc06485eb09a117de2f185f7107e15922fbc50b09fe120c2ce842b085e2074411848509a2030c06492551181142e27f84830b3a16542ae842b085e26dc46a89bf0bc617dc2b288f9107e205c92a44ff8aba13fc41b89b689ff142c27f89ca8cf7121440d883b0acb10ac21885648907120c33d855d135613f44d944838cf626cc33d8483124e15744d584030f5245042c6914b0d4e1e92241c67b0b3a234c2ae89ab0c0a180c216842f090620647f99061216a13944d086d12745210633d8954906f13e44dd48179046030c268481383fe240a2b1c431085a158a289c7150a2519ee33d89608fcf323c35647a58c0e10ac216862b1f261e947d947d7885a10bc27e848309d2418440c47a9a37248f45a947a5991e434a3d0c5ff13751e569a784e4890710ac21686a709fa120a3c8c463210e18dc00384508f1310ac218928d0e32436a265c4cb244d1216215842d010212123a5c2050822087c358d1430aa519ee358842b085e19ea39fc6a709051b4e810844e8d63157428486b08d9710ac21785c28d6313dc4dd46a385fa4d7a34fc2f907a61a6627b86988abb16842ae856712d51a6636c8ff88cf70f4c2f4867a8cfb1c546b943a987521e5233dc6c32551195e18883952529158e26588450ae915762b1867b0bda15744aa85a129b2066c0ff8431085a276c997859b0e4a279c2bc85ff0cad158e388867b0bce10ac2188545107a223493b455d8cf607fc2b185a10b3624c4499855d0bfe24b233dc5631232255414b88f08bef17b421584310bed19e642093d28ceb)) (q (ReplayFast.packedGroup 6 0x9c3cd8869114622a617a87d6914f0fe496648a385fa2ea23ebc76328711e9e7bb90fe8f371e9c3cd8869004e288426c92df0da20f649478c23284e168c63447a795be21a43cd92e1004d1e6e434802714421e6c3eb8ba88f372ea43d392850f362c5462192e907ca228c611479ba50a1e6c1f28b9c8f370f4c94288a716024b5c1c2879a914f4ba44518b8e914b0e1486748a3a53a2eea44ec7130e2230b240ec3e710391a6e2fe869a91374b4c2eb488b8ee61fa2439c8ad0f6e49a23bfc5fd0efe3452434ca2110d2148436688671dd921b632186491d0d21a628b8c6c90cf1b0c5dd4027804e29ea3ebc3d316620fa417e840d0fee3fcc99d8bc0804f1f5c51082fd07a6009c96b8bba804f0e3ca35401f803e009a432c01f10e518d600f863490c7007c6f9476f803e1dba002c01f00091d9e00f87668fd3007c3f4485d803e2192428c01f10c51dce00f87728ed7007c3b5483f81ca1b6442047d7907e1f5a424c081277506be0d794aa908f180c071897890831b0c28882fb1ff21bdc1d583a710d920fe0908483175120e6912876d10ed20de3158edc904b0f7c2464121824210b4510481d87ca2f9240dd25718d120662fd8b16902f17ec55c41218242183c3eb88138a9616b23ebcadf14421e9e6ea8bba862b0c5488346cba722308a314c3d729d10486510862902422afc62f8b6f044a30c41f488a70fee3fcc99d8c70824318a451085df024217f436583e90f4b0f4c44a478987064d12365ca210c5204842fe851718b2038c8cd86c318a504865ad812114cd1a6e2fd8b688243145c4a4411591360454089812128c518a65e486290f1229ec51083010bbe1e941f994e10d961a6c5ce47a594f60c042ef85fd15be145c30c885510ae3fcc3d790b524ea2e748f78b8e8f13288431485df0a2e186c9b2885724fa2d22314ca210c522cc23bdc31123bd1a6e1c8869a8e3309bc38c473f84de0e5c38cc8bf01be4d82314c62916fd1b2e0ce85170f1d1a6e5c7867b8bbe4e3c6f046758e22497c93b404d8e260132241d26b24aa17c4102860709b24cbc8bc914309064b542eb467387fe4e342dc81b1027112362f88e610822010c1fd848d016a220a317c3f1072e53822fbc6030db203bc859907d284917ae1c794ac8b770e3c4bf45b5a4f6416c8cc457385f20f9c858456787b60c441c894a68acb0be4207456380b6039e07384ff8f5e222427f454d87de140407792fe89ff007c1ec85ed2792084c96b8149005e47ca235c3d305f23fe2218c6a709fa1872217c69b08d5007e2b9801f0bc210c421781ff23a615cc2fd89cb0ae6007c28686ca88d741b42358073200513ce3588ffc899f0f44a05449987a206ac3008cac89170ff4397876089130c2c1c092ae87c74ccc297860f07c6400a216c765266910ae49a88a684630f3ca6d41e1843a4bd41dc83b701a2033c11841cb86fa126200fc1e1003e072a1f1c5930b2e48f20e5c9710ae612242b983e3123222946629141039a072c0e291b9052203d4358855d0bbe10aca73821907be0e9421688e3132e0e34245442d8ace1e244c6442b885610b40ae804b03121b3c26787110b163e5a267c8e3134a265c1c692a287c715cc1f184cf0a2e13cc490925712621594388883d111a4334361892889e7177c82584d7a8ae2242267c5df099e412c448882711fd133e201860b0bbe10ac21784d709e60f741538517139e186c36184ce89e726344da93311366030c2fd85f71361135e2b2883b10ae23fa21cc4030e6a4eba1f1c60b0ae6159c27783e306f60e141c784390e6a0ff426b91fd1242402c46644d7839a070446144399312495c4d243e389e617ec1f187ff104e186c28789ca87c70f4c202860b29b6102c1f184390e6a268a21cc4390eca1d72268c535038a05ec8d641e18c5e10e448981e111d617f427f44898bfa19d20f0c90303c210e4280891283c310e4489861b10aa41848dc80df03c2240a1d9c3d329b50786216842f0bf6139a00fc8f103c2007c24485730a9a25542fc8431085a37341d9885510ae210c44494550e763a32244c4890a9a10e4215842f29ce030c26b88bd13ae16d42b184d08b6b10e48d9877b13d1135e24494e7236615342dd84d7115e12fc27a88b289af153426b85b50a06272a2dac5f9086210bc2f585b5125117ae8d785c5085a10bc28983f51ffa066c06f909d1395135e2fc84d729cd16ee2fc80c3085610c4216842f116e273c28784d11042210c3f285750402066c339456389f2278a244c181030610e42b1818302fe15342158431085a10bc2fc91d3197e122466145638ac627a22dac20123a1135e287842b085e030c2f5401f83c2007c97a84d70a9b10e42ef85e913ad135e21c89770bf213fc26b4547a58606f60d981bd052108c69c386b1035a08c200fc1e10e7e007c2ec85b50b76177c80a854c803f007c0ba817f02ba10ac21887190a8e20e442184d7030210e433d85638ac6267233dc18102ea05fc0ae842d2312066c33d87a18d621e9a38cc9310d6246e200fc96b0ae617e4218842d09ae4b6438c88450aea066c00f856312411c6621584311076151438c894689af034406784d712311dee412883d0ac91cfe39f81e089131224227473f8c0210e439f90150bb213fc4bb473f8c02080433a854d887227a42a6899c8d6303e407a80228cf7) (q (ReplayFast.packedGroup 6 0x2592164c6b70c22146c0a6830707ee182c49287611d623bbc16382c921ce37b235bc14d060e186c42b888912b109de1ce83db039e249c18882770dbe1adc8e0820b291e000a4b5c3d715850b1e7588eef058e3a724b2cb231582131c52c49619352292a4afc387164925661fb8ff1123b17744d4891c92ab0c1c7f849538c22146c77a493387de24ca4a7c6110b65251635c83ca916f17ec49a48af916e22ba24cc3ed093124d62ee93b08c6b145c4a2406180c218d2031c063126924b617e892c92131bc448448d18b162342471c51711c5196632c82528a7b0fc429e494d87f236d2330c6611e79251e1e88e36928b17f48cd45838c0a160a31ac6890c6924d634591b492230e1ca0c4035806a337a219d25714c905360a6843306591fce1c783e90d7f177c49a44338d7e24443f98b6308662fec559838f0bfa0be420787ff104e46642cb8c62926b0f4c4bf49118d7e10cc0a68611126a2fec559838f07ce409c1e9876522961bb448849358d7e10cc0a689350f3925061e985df0b7524d62fd8935074e0f9c1f28bdf0b6a07345fe49358bbe17ec1e985ba8fe714040a646c58bc20f444bf46bf8a1a0532267c383099d194e0b291508bd703bc4ad4433829a0eb6280850d189d0b3e361943c858317842ee8aea829f43ec65780cb018e1afc362888a829b0eb40a6814f14d60fa44a0414f8bbe0eb40a6814f0bfa186443088010ca5053e1d6814d0ad60fa42fe861910aa3fcc11488611002215c444946301da0804a1083d30e9a227c48082c10fe61c2c0a7414d875a05341678b3b0bd62982167c3ad029a0b3c1e994e90bf62cf201fc6c3007d0b3e1d6860b029a15ac21993a3126a1b441a785eb0bba186442d887110aa41843ef83e714c612cc94f84e505f215cc35383ab20ee0b3a219c433126b17ec2f58a62886717742f5861910c220042198a5c875b05342ef83ad15062cdc2fe861910aa3fcc85a88cb17b514ee2fe85df0c3221547f98a71216a2e4a22fc79f00090eb646585df029a1e8c30c88551fe6117c49a90b516aa2d5c259861910ae222440f86c325ae26a43149293254a43341d68ac71682030c3ee93310a762d6249acb4d216630da3d1c5fb0bfa2d5a22fcaa91556297c2ee83ef12050c3ea5b840c829b0534187845f0bbe2a1c5fd85fb0c32215c4308889100227545ef81cd2909117e0a6830f0bd62acc2ef85fb07a615ca0a6c30f029a29ac5bd85dd0bf64ec442a886120c220043d1845e829b0c3c0a683e7128229dc2ee85fb27622154430906110021e8c5378231265a29b406089f288bf27545b9414d829a24d45768a8908be300c0e688f917c20e0c12e49358bd624d24a0c3d3071e52e249ac3e714aa135c55b81cd15460e1412e48e5935229320a6c5dd0bf64ec442a90610f4621844008857111215ac472814d13522754572414d829a2932472c5eb0bba17ec9d8885520c21e8c430880111c917ae17c85ea91cb10cc4728a4e88670e142b2430f926a10cc30d885711124b9c1878c14926b10cc6278b071167186c1ec89de88672e8c2ef84328f4718349d193e30da22502219c5fb0c221d9406e93b10da2215483091b712690c3e0608432829b07fc25985fb0bba135c9d8885510ae1f943d7888921f64f24825900d019605340b8870b0f460c3a3d0c10b0b711346880905b1165030630684d10182034406786b1021608ca060c60d09a206243d0810b0d6203024a0c0df126906261ef8189043124b617d8b74915f22bc51b40c19ffa0f040608cf887c7182c9d18735125907360e6873507c524fe1ec94e892770fc495d493980aa077c67145078d12141a49bcedf21be353211ac959046924d62fd929092671844988819b1ee124c61918e348b27182c3a98592925b0b9c1ba492ba0964334494c711168d249e39a82e2924b182c9d14921855a323c475491da0962b8a475c2ad11d60a9248cc2ad24960a9248bc4731da5244e8258c20921f3d4c4848fc70dd23f32484c6e50dde3f22483c209211523be4778efc920703bc46a42398c1a06ec11c48ff92de3fb247ec1091bda23b647e88ed16ad23f607180e5166d239e473914a886710cc30887650c2214844718ef491f70cec99245bd8b7a466247cc3e507ce2f82479c5fb096613d427344d789ae49da478c73506e904562f0811491df11c477448ed81c22faa475c66d0d5923462c488d091cf16348a0472784121c9a472c3d10ae5105620a8e2c91c714042868a3e91bf0fa4a0948d98bf6509246ac5fd28c1234e34486650a0d2346999923d2005232635a88c1817a12f224dc8c909362302464c49b119123362fe8b62919718444c048c9871e0e2c54848c78e223082461c5fb0b69230654f838d181922fe3898711182d15263888548917b366c4e394071f2508e61ff823889bf3dcc6c184731ef510de26f84368b9322aca0088bc8183172406048bda326065a45dc0190a6a49720dfc8611002504a0dac1bf0369193e1e7864f0c3122de281850f189d06d60da80228b7f14342ee87110d864334446888f112220f441188270c2616fc2de84d5208e4b7245ac0c3277122ce2fd84f5259122c62fd84f5030d22be27a8a3886ff0dfc74748ab8026001c0cb48a3871e0e2c54d422781c6089a381c70302b214da0c8c1911c3921a62fd80e50f371b64a1240279442) (ReplayFast.packedGroup 6 0x18442ef83b30a422edc98685fb1fda215c3d78517029a2e5c1ed838706020e747a08ad90f5e530c13b90fb0e120d348ef8113062604e470243b38d0a286a164c10d1656043416485fd11c60ecc16488e3021617f430d88551fe60fcc35242c9821a0b242808bb68593042c164810d165617f42ab83b38c3621547f9874a8593131c08682c90bbe53143bd810d0bbe0b242fe861710ae22242808b1120760ecc60f44c7821a2cac08685fd0bbe186442a88571fe642d45cb84c707670e441ed83b2898f22242ef84c720962bd2263c4c717111dee2808c3e8e972cac85a8b968e7f280c93a8a2c8d6f303c98a8afc8c6b2b2493a8b42829b053456c43b391122b64973877b171104361d9810d11c517d61f28650876704341d9459393fa49d45094525919217d425e410d821a1834214810a89ab215c45b41c787a653a2086c1c7021a29620f6c1ed2525071e0e384b18a1a0ece30886cd07571b0c91441c7821a071c3ce85dd0bfa186442b8889059e29c20e3c79d0bfa042c2ee861910ae22244b083dd0b260eaa0c6c3b314dd043631a810d031a143c4a48b26831b18442588635021a143c2ee861b10aa215c830881f11121adc4af86cd0d8613540e387490e121c441ce8b2f1efe17cc0c6852520c51ade28789250da22cb436194bb11b2044c9494635821a17f42ee850f0c32216c438885711121adc2fe85dd0a1e186442a8ff3216a1b0c31a80e317311ade28785dd0e6a249436886cd0d861bd478187390e91043625888e309620432352d0b706021cfa329d3d71dd914ee13782aa89ab412c59144b787f243c2258c4b110c2200425b84d50a76275459244b7896e14ec59345f585760baa2e4c0f701f6008a29dc5dd0bfa185c42b88890bba0b3c26a84b70a1a14ea2b0c6291709135646584b7896e158408585930b9218441f9830529c20f7410285dd0a1a1b0c2fa85fb0966184c42b881f09aa030ca73915d0572091407d81410276024c28d45c9821612dc2b0859307ba177428686c30bea17ec2e486128beb16fc5b345eb8bba1434361861b0b93215c444892a8ac3042c25b83dd0bba155c2b09257298a16fc5cd4561821612dc2ab85610bba53145c14593860a081429785f3289e05f440480cf04e203ec85582ec8ac317f43144557860a18ba0bec3dd289e05f41484535833a0fb432944e58a1a22ca25bc10b060a12c442a88571fe6222497389a915822b442fe90b523de2b4a258c50d0c35127e92f904a875716fc53c412781360aa2085c10b16f2177c093427795b24f945dc414da4ea2e22093c10b14ea053408582770756238c3088521096218341fa8207024e4f9c2a5937526864c34a7380bb0b9245747618387172d049e471856b176e286c07285fb0c32216c438879910ae222442a906112ba2b6417d86d910921be4a16849f201a049c27686a518e61af438588150fd112c60848b630ac228321d5c27702160b4e1f788e311aa1dfc0778a3e84ef042c5bc85df029a042c13b8bb7165614042fd861710aa418448280df07ea184436c84eb09da12c425b84e5060e185c42c877910ae222442a87df0a6a1c442da874907560e9c1e682d3083a1bbc1bd87468a6b3fc448944e5a61a213c30682070a5e20242cb82070a363a742a985510aae08f43458e231de23b4c385870f0cc220343f4427787de09dc3ce8903156509de1f785eb1bc253147ce8857187e066c444873504ed0b262808b62854f2f4493a8aea84ef005c9738c1e8217143408541ed8186513a085c1ed021605345088dd50d862b3c30d885711124b9c8668b710e121c445be839d0a5e17cc0c68597292d07b60a6810b021a07b41fa860d27ce037c2dc88410da24f6a0f6c61b10aa41842ee877f10d22cb20e3cdd51581043636693d7199a177430d8857103e222486689a925ce1c444fe8a13143e14bc2f99331116a2022085c10b060e0532085c10d029a09dc16483dd038e0fd4306890501ea16e415394e102160274068884f29ce05140f684a70551071e0a681c7021a0fdc2cb861b10ae22242ee86c31fe224aa254c5fb126a1b6442a906111b10b260e3810d029a184430583f70592081c48280f50b72165c2fa858d0b0e42ac39e42c98c36215c444916d039d09de0a6862f029a4c340e3861b10ae22248f781cf8d6e4b5a0e3c14d060e0b242ee85fd0c3221547f9814d038e45b42fe81cf216a18a45e541cf8c5229fa0e3c14d0592249436885dd0bfa186442b888910aa4184086874b0966236427280df08ae14d40e781c704ee0a4409d84a9028109de492814d04ee247229ad0b70e6a249400b8593123a165c2e3853507ba087c8d788ab05211d2e31491ef17a50b260a6830707ee3fc42ee85fd0c3221547f990b310ae222416446dfa0962d1235bc3d912d50b269738b8a821b254c086814d07ba184430582c90b6617cc3a542c9829a0c1c31783f71fe20f7430586110ec208142d985810be605f4404821f288602e40e6c945097904364a7852f0c36215c444885520c2053430883f70c16043c183810d040e073428d89050f5216e47f8884f01be03d476f891d058e3a74085868b0da22324012809b11b2175c49b8d4d0aae245a086c14d060e253c29786110c16177428d86b705921d4c8ea810d01221f6436f410d828a050c05a923d021a01bc2c946df9266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4afc4308801172e27545d1407d8272044c0a6811d00fa46e48a08c5b0f26003c6de94e680fb053c56c814f029a044c308813902422e5c1c385df257e215c444900d195e196c3d793c902be43ec01781a110b21de43d588550fda07a49eb87290e161d14062807d0d7a0d74341895d111504760a7814d0c2204e40898121087e07540758b97073a0e1c726411381d605340a781390226047409781630806183c8a091b91fea4f1c62d87931e9e079e22a82bc82c7177c0b1412f9886314c8cb881a8227043c0a6814f0272047409782a7070e06842ef92bf10c2200442c87790f56215c444885510861fb42fc81e703d200a448881ed0e522c144d7857b0e8a0d74657870b0e1e044a153c14f029a2e5a0b1c5f907660f4c35285ba825f310c58a8c53070e0f942bc86c4823b475407541138d16019423c80870f061af442e40eb829e03ac08e8139004e05342fc87bb061a044c607411d823a1a6c307877a823b053c075814d0272184409085df257e215c3d7873f0bbe4afc42c87790f56215c44487af10aa210c3f687df0bf215548ff8c0f131e06841c387290e36244465790fb03d20d742bd815f02c6196c38580c5023a044403e868b0ee6469c3f483eb056903ae0a68139025e03ac8a08c5b054d1106394887c86cf0af48e488b2854f46e43078403029a04e43a785f31bb6232445984bc81d704bc307814d029e04e42ef810f06ce17e495f885510ae216483087ed10861ebc44487ab0ef2155493a8c0f03421c6c3948387122232bc0f4816302be0d742bb857b0e8a196c38584790852170434090df054e140436c84eb01d61af4431443f8342067c5a843b387662d52097c12f029a04e40ea814f0c2219ec2f5819f08821eec21f874e888317e43f9443f8be614e4087817d235e01442af85b11c9e11b404984411a6504be0a6814f0272177c09792bf10ae1ebc31a94c50d6d04be6218b1516ca04bc61143678d962c5205bc0b701ad05360a6845b06cd06268a0850b2372070c14881890d610d9e3ca86df029e04e430887ad004e1eec3b280dd22961cbc40482bf0316238c290842f0caa3ef42d685b10a7211242368fa7087e20143e786b91f0e49241b38f34901317e4186894107ce2f423ddc30d18251eb636f814d020a1d3a3cac6df0c1e05343bdc54b0e9f04e430885ac8dbf053434d845b8272116a35cc38d071e304a34dc139029e19ec2ef92bf10ae22242f5936b074e1d3c18688f68cf72d9433d8c228bd70c345a145798bf631922b3c56715ea05a4589456782ca059c610414d829e2b642ef8139029e05345dd92bf0bf215e442c877910ae22243088caf17460e3c2b3876522961c9437787448af3177c09c814f029a2eec95f88551fe62e8ca3d8b2a8acf0e3c3dd414d8bbe04e40a78567029a2b64188839107b6529c95f414d8bbe04e40a78567257e215c3d7814c8acf177c58a8c65272217ec30b8567184506661f68729033114d629a87ac8aab0c3457a41938086064a29ac843205514ae1ee926e89cb30dc22c8c32825f17f429a41058a1615e407a812f0aba04141dc80d10522090c29844c3925a322a0e3d25716f9053e0a785dd0272071c2fc86170753215c44482ce838f2f042fd81c683db0f941d494da829f07b40a744a98c1e100c9b843ab8272009a0f6c6cd021e143c30883aa839f0e9c86a41af818615720a7c139039e06bc0f68ba9029e116e30884e4829f17742fc861710ae22243d78855108641844a88ad503fe32bc9e490fb2756130c0af91d3174a14ac254814f0f2a15ea0a7c45d08b6053a254c19b0ada400c06f88f283db06bc09c8ba90bba17e44248b26835f073c25481390c2213940f685f9027206bc26ac5dd0c2e215c44489a913f906be307820707b60fdc7fa91b922824f1c07a81af0f263fac99e8455876222ca0d7d1b901ea1b348a08ff50c1e081c1ed831107224c7c8f78243291e4cf41d88133154e115431c86b9035e155482f44a9839e135425445938342067c50544d58272184426a84e5a4ae16b2210c3f706021c6421044d590d2139456044a9839e07b609c91d51441073e09c81cf03da2ea42fc856083db04e430881ed0c1e204a0f6c4a90bba17e430b88571112207c43485eb0d8607b436f44a982721a6c907885711121dea0e7c5dd0272073c51085f90c2e215c3d78592839f073c2ee81391fea46e406f84a90bf2185c42b87af111221d440444a9a372037c7fa84a909aa2f0243ad27511ee32ba0e7c139039e21d42fe920f10ae22244d48ade9013215442b90611112202448e48b3a7fa4cca420c4a70a35073e2ee85f91092073a404d4290f362bda0e7c5dd0bf2185c42b8889039d12a62ee87af11122024254884090eb2b2c5a4891b039d21a62fc85dd10934dac1d394e8908326a4577481584864502404cb1724ea30a218ac695062912de15c84b68f330f141dd83468c5f0c1c317477ba5ce2e3a3a5c3ef26d504e609c810d14e9155e2fd88cc8a5f14bc40444c7879e2e2209cc10d0aae131c09c46a587ca0fa45a84557821604345d144c78216232a1d9c5df298a30d2164c501162109de1e88ad882732edc5cb85fb02270f944a0410b821a29d408582c90d0a18341f982bf0ad61844089854b27ce238c29085b90b6616342c5846d213e3b7c17388748227042c08682c90d0a) (ReplayFast.packedGroup 6 0x2b3c49e8a1107b2145c30c885510ae3fcc3d791df06222dcc1f6878f025e08aa26bcb7d1422145c34d84d7159d1a6e1ed85bf16f104be02d812f042115ce07582d10ae60484590810f0bfa177c30b88570f5e2dd4567893d07a64bf444c821300b618fe05684fe8ae72c842fe914516ea0f4c2da8b7c8ab306ac0cc450187a616d2085c5df101503ae2ac8573228203ac085863f179a49045eb937317961ca40cd8bd30bf614042ef861310aa210c815926d17aa16945e7463fa03a0b222b9c0eb021615645b88b750ae618565088dd516f115ce1fa8fef073e0f6c10393732372142c42783cb159e495c0c092d90e9e53d4896912b28060aaa2acc10b05a30b4409c85df00fa2a1c54681c70f3a12fc3098a8b10ae495c44488e485a329fc0a78bd08217042c8dc80df171614042fd85df17121b6441688d884c7098c16844d181922e22217c71115f105de1fa94e08217042c0bb84d0835b10bc8dd933282ef0e840bb84032372213c8a080f5035a183c04c944502561a6a285d1b90c1e100c99e83b11fd24cca268c10b198a18fc01384031fde45040cd91b901be0bd49b9839f0c1e081c9bb9343017a134430885a50a4628f42a8939d052a1562268c5df0bf215cc2688a150e52142c30985010f12290a268c5df0bf2145c30a885b10e21e5436c84d10df21ce4a61479589ae2efa2b9c5df0bf227f428b8ad30c2621544218729205615cc36c8bbe8c7f042c07584c306123314307840326ee009c3088765229610bc5d2863f1ea211642d28ba08c7f2b541ec8ba711862e92085c0eb0c7e042a3c4d45324ed18fe03e840312aa29c21a3c39d068d12a628b84d6821704843078403040e46e40859141278e12a4a00853d03ad134642a8843256e13445df457390864fbc95b8bbe8a17215442192b7143d134628180e527dd048630884c322cd044e93b8aa481d7044c5b884050c2218c408980eb02422a5a235cc2108730e143c4435b870a2e0a0adc5fb07a217842b941218d3e2a62089c121022610e4235815b02ee0b045758ae507ca0e1466291b922822bbc57680df033617e439484f50c26215442c88610fda4fbc3bc880106b511ae21c807d150e293492b8a8b09a22a2221cc5e1087205dc662846b10c220043228b7288d74afc5ff88b7180910e603e8a6a8593184431841e7a46223249de4113822604820c4c50d0591044e0898611080a18c2089c139022601f420286110eca037436881e70bf206220f3c13908722ad20c4c3e70c7d044e8dc80f50c1e100c9e3811314960624122860f08064f1c8a08793205e46e41ef925728be079c9b74177a6160e540dc850b02ed10e6286846a838f17e440b41a3872610e20add01525b20344067815a824304845b881a3024228420d1c12103460f4c5bd85fb0b6a071a0d1cacf07a62dec0d188570f5e43545bc47898e5224322b9c5010ae518fe17c841687574874881412182420be41e985df07ce10343ff88270c7e4afc01383ab0b32287a1d5c5df257e0eaa090c12105ee0f9c1e9840d0ffe209c2ef81a30c7e2efc17b83e707a610343ff88270ef7177c95f8599004d048617b83e70c2204e409085f90bbe0f4c857474fa9464b6220bc5e1202d079e10391bd03ce0f2a1b0c3f5040e0d841b4841707960ec4999456987d215a23a4c7130e8621e443d884311125012116c3ef0459196e97a81830cb51cfe40382ea8ac70fa480287f70ff23fcc115856304511c6e114822b01d303a402d84fe8deb179422d46df8016001c0ed45c7826646e21f0c3e10795091e1838246878301bc8518d10848f50d436680f0813b00246594093813a024c011412b825646e2119c3c1078a0e6c1b740a583f602942d4415b835a171c2e285b904660efc07c86b1048e056a365c38f21a10c5e1dc949a82f30c5c0bc85308d730c1c95c46b7833a0e1ca7146a587ca1e2234dcffb04ae323c869947e891748c42454683874207ea203c38f080d1a062598c0682ef03d4051817703f517d61ca85f48af30c0c2bc467b82fe086a32dc1bd03f518d63cd907928510cae1ea832a8c631d9416ac60f08060b522fad145062240540c083df27f635522f5c60301de1e6a2ddc38b219d06163b58c8482ef05dc0c280228af30e6ca0b4577870a1262120c5290cf908fe11f82410fdd15569c1840c8a9329240d58a4e89a717bc8bc448da4ce136499787630d2a48c439b83072715120e294854888b714a431844558bfe440482c902a8893232499943b38bd21c4426987f50e910d7628486a70de90af617c8a70856b1d7c3ae92310d2a339439b858126310a9e30687a082c7058c23141ed87be48ac0bd8291043d07a6181911c831b4214890946c82c70d4434b907505d903160628a7c82bf1b3c78040c594ea0314366876316d90536997860709b208142f892550906450c97b40c594fa031453a412f82922192062ca71018a04bc0af814d02c60f9c535415f87d2057c0b1c5e90d86409417c8a6a82bf0fa42f483d325ae221c7f988f514da09bc1c98a77291a180c9d0412f94e20f4c09792d6829b499c52c412f912620040c640c5818a29d208ec801113d0316062811d13e60f4c96b8893100222443d9935905fa292c52c840f091a0e2c1ef8a6c823b27cc2fa8a6e818b0fa432889f280fb053c089807d0c2204e4090814d0bbe)) (q (ReplayFast.packedGroup 6 0x15ac3d088570f5e0b441f785e11f3a066c108810d0c2223a4052c39f014908461068211063a042c07587ac84230c74085803f05a2178410687a128ba215c9758a1e834f0fbca2e8f9d03562852085c211021a069c08591451582084c086833b0422042c59681e90bf60f44a2d8b2528161ffc413893516550cee1098405034e04342d286110eca10ca109c21109ad04be7f98201045608fc0974211821a069c19d9145258e043c1f681e90842177c108821283d30c0c1d0831104de504413c9445004603dc15c81e888432e4c0cc8ba887db04342cc81a68677069c19d842107d90cee19d885488431664086433b9fe604340d3833b04ae17f421083e90b32009c98d8a150bbe1e92210c10d034e0cec12b91b3142e177c25b433b867604343bd81a687db15f4013433b821a069c308833b080a1d942d284328677215c3d788551fe604341d085fd06760f6c21088570f5e21547f981a7021a1664013931b15a628549e58b9686772b5450b93cb1745069e08681a707da1404202833b021618443b282cf0742516c76745f58dde3bf21f6c10d034e06041ef83a107da17d2305cb2f28b6519a2fac10b067617d4280425787420f7c188941104ae09e436080228beb2824a2d82208a030cec26bc10b26ca2c9a19fd49903f50cee19f8405067617f40d3810d0c22177c3b2861710aa215c7f988890bea12a498d9101178912a68808b9a87db0c449fd894c867f0cec08681a707be0fb42fe85df0c2e215c444885510863fcc0868027067e0e849b28731174d0cee25484050c16043420085fd034e18442ef87650c2e4bbc3ae88570db6222419d93a50e120e8412c929a8953043432b85fd034e0f7c2ef861710aa215c7f98889067e0fb69638ba70b7e2e8a19fd365067d0b3e1ca84d684272b7c0cc8ad2834f042c0d38b2f02160b3c085877f1581069e2fe83ed021a069c4fe8add258e140456a41a787da177c0d3821187d20f642fe82010c2e4bf47ce885700b61ebc46b863f0425069e1ec85fd07da177c086861710ae1ebc44482110e9a057438481a7258e1e520d3c8a1142e069c4ec8a1487db177c25485fd0c2e215c44483ed15ba49ec1d3930115b50fb618e810d0f6e12a42ef85fd0c2e21547f9885711120f6c1d081dd0f360fb42fe861710ae08041ec85b511ae1e223cdc5fd08421e6a3ddcac107b20b3c2da47b78f6e177c2fe861710ae22243ca83d3022a16d456e47b782161eb616785df0c2e215c4448b2f24ee2b02398c311129a1cc488a47a1a2fe4d0456e479b973649dc5694795974e49dc56a44a9821612a23a7d495165512de5c9887317490cfe5d28a17260249a41d3927b1871095e10584b68217042c086823983e24502085c10d26e618449b2937d0c1e0ffc08691ab237208e413386d50dfe1cdc647810a8473166411c82570daa417c9b3907b26110cc619f83308473479411c474b8042394c2b88ede8e63066c4b342cf8bf62cb2086c07d0bbe1cc495f88571112043453882cf14e91cc603e813914f516de36e87310e79152686e93fe8a8f1b0c95344d58bc2177452944bfa1064612219c6110a4628f477a42d39c5a07946ac42bb85760bba0dac725259d044e30793e6821b0c749b28016821709cc7fd407780ee06b2073c2450431005e01f85df002e1edc95f40178ae600fc085807d022603ac00b810d0f3614e41f790b314aa237421940178c5e0e4418883db0bf206d442a88571fe6005c16983ef26f608a4994889713de06a407342d3a3be292200bc39106220f6c102801723824cc44b980b6802f0e4418883db0bf215f442a88571fe620ec16983ef26f608a42ef89f90336120c00b815d27f5044e03e810b07b600fc2b980eb0bbe04341f781130a72495c26a81ab1f39044e2ef81131f3a06ac55285bf154104362fc8a6129d214341ec84bf0219066698d81ab1fe6215495f85b7033113564678a4f0867177c3c441138afa177c7ce88570a9206ac444811285a727c4532854714c106d64fb861a829f0f6c49d410d88662922085c03f0ae603ac0a782bd021a042c538414f821a177c3a5410d8bbe1a6c95f886110024014593403f81d600fc0868b310bfa0b4c0a786cd004e1434907885711121b0c4d483f71dda2b7c7f7813725b1053e0a78a7a821b15cc16985dd036a1d3c2fe803f07ee04344aa84d4836b00fc16980eb021a47545608dd51411043601f82d3021a0e7c0da84b085a700fc8ea82d2836b47940c092d9019e034414881b5011e07ea169c7950ae6177c169479b87de17f42ef895b0c2e03bc42b8adb14ee52245df479581d62caa254cac109522cba3c7c07d15691e261ec85fd12b63e7430b8833025d1dfe1ec85b48e9f143c3bf46838bfa177c97e861701de215c9a88bbe824301f4556403f8ae600fc09086830e9e0be4085474f8bfa15cc3a785e111fe0f64a748c4e8e9f15345834739a8061ab201fc0eb0ae60484341873907ce0be43a7815b007e2d8a3a7c03f15911ce656383d916aa1e8ca7446838c221a0c3b286cd10ce3c122b2c8010ac91a0e09c91e503024b6406880cf052206d404786828d370be4593457385a22dc22a3c50f097d069e1f685fd0bbe185c7ce895b10ae069c3d784ff015a43ea26bc1810a8e4b62168c57323aa03ac1688573164217f41cf83db0bbe077426b85392366) (ReplayFast.packedGroup 6 0x16c04c85fd01be0fa41158ff30fee1784a31803f28262e2427a8b8a818f46645c640998376016c097803f164604fc08785e101be04bc0ee82bf01ee03ec5968fed10aa215c43090610f5e20047f394a5281a08c40b58161165624545978b2511e6236406381790da2008c492809916620e2c22e91a7030a0e6c1378d6682f306cc0bc41bb837617f402d80df07d208ac7f987f7007e504c568405b825e016c11088af0f462b542f0861910ae1ebc50b81fd1d722e8a110c05b044204bc13e811507da0fa42fe85e111c6193a13ec5e114121d3ca5287af10ae22b45964221837627f428b8adb0c2236fa0fec03f170906e645b8b2c80b706e42fe805b007e15845d141b980b6056e0978b2682af483c7f68bb6827f2c840ad8b2c80b7088409f815700b617842ee82c10a9a2c4202dc3e90bfa14e40ee92fd0c2e3e7442b88610f5e2004a09805a82af04bc13e803f025e2c8c1e78b2b164214341f3830e827f088401f8325027e17842ee8af502ae062430d413f864a17f430b88570f5e0fa47ce92fd0a72077430881fd00b614340dc9437294a0bd406185a50a36028c09f4325825e0c942f085dd15910c960978b2b0a1a0ea430d4157879e0fa442a88611fe620047f2823102ae10320fec5fd0c2e218440088570f5e0fa47ce819b25fa077402d83cf037208c43908fe7294a05ac05681fd0f16007c2bc894a80b7016c01f8ad112863f9ca52802f029205c4056845e82af066c0ab42cb9fda2cb213ec69b16410886110949d025e00fc59385fd0c2e215c3d7827d05932e9ca068b8484fb2b54110d49d044217f41f486171f3a21844009413033600fc1a584170d8a0be42b9857906b50886a4e812f04fa06ec11086170c3614342ab427d807e2c8a110c8570f5e503459741bb825e2b020dcc3e90bfa0f3c3908f9d12fe066c1be8157821615e4569412f840e04bc0ab860f2372100c0dc9343017a184429088e3228203ac8d581ef0aa23bc471183251d8506e60dc91410362055c09791b301b24dcc01f861104ce148447181bb0442027c9a642218d9a194a0ddd1b90806081ca0f841905be0b5c7ab93328373055c09785a50c1e100c8d582392372184428e860f040e00fc47186cd0eca06e47e880dd01fe4f5c47b940f119234642a880d7008a3f5a0dcc3090986148c3b28f5c836f06e49da415782ae4dcc0978599173a04bc0ab8ff501d645040cd91b901be16640f0830b070206dc1f58adf03fe0f54973888720c21fb43f7835905962eec46c8bc0836f3fd4097859916fe055e0978ff501d616942ef832d0bf224ba097c157198a04bc167415782ae00fc5c6412f825e45040d891b90d6205fc201860f278e0a44a7381b70591055e0979373198a06ec285832b004e45040cd91b901be100c3078207007e4dd411083dd29ce0f2c922815710d9088613e8220865718440dd812f228206c48dc86b102fe100c30793c70522539c318427d8bf203ac2ed832b04fa2e941e982f711f242ba13ec5f904f90cae5bd85f901d609f62818186844317e42ed8a1b067628720ddc12f2282066c6628ff5004e4b8c308937d0e4a4adc82b8859268106de214936901fa17142e681b703620a4413e867b004504be0dd812f007e08845d38b8d24820b3e1868026844306ec097803f143e13bc5c641bb859e0e7c0dd83af067d06ee1cf81bb075e03aa0ddc39f059e06ec09791b9065608841d7d40d0f5e215c2de867c84430f442ed803f171617ec44a822107ca0dec1f18b8286570f441f6940d0f621ebc3f587f90716102c1d7832a87db00fc509439f859e490456a812f13fa0bf409789fd0696145c1c594ac869700fc56842cf825e0b3c013934125d6215a167c12f059e009a168c71505a10cfe01f92411709084e1cd92f2825f3314097833f178a33147fa8212867f04bc7fa80eb198a0c3458d412f9fea03aca1385db198a3fd40978ade842703ac19f93730bf20d2c1098c46869713d43aa433fa6e631a41098c40825f04bc8a0819b2372037c0759373067e0cec1098afe867f4dcc1098afc867713d4259861310aa418442184eb269e4ada167c2cf0bf200fc0c38ad085a30e04a0c42cf8a2e2812109c381088108461c092b0834f48c47a1412f8bf22062085c2f9159d03be36f8cfb20e2036a052cb2f0b7e2caa01fc0a5025e0c7408580eb01de177c56080ef063a042c075803f257e215c44489a9165504be8a2810c81df177c052810d228a0c74085803f0bf2185c42b87af05a20fbc7ce885512b603bc052853907de0c7408681dd15b60f6409740a5863a042c01f85f901d60b440868211014a177c30b886110022b040d38b2707ce4014a3282cf0c15069e8ea831d021603ac05284b1165502962ef81a7014a0c7408582d107de084401f85f9021a185c7ce88570356222410982cf09522e4a109cadd22022b520d3c5df063a043408582d1007e02940d3839506220844a2e89fd142e49e4384834a814b084c18e810d0bbe042c16883ef042200fc2fc856b0c22185c7ce8857033620ec052815d0302120c56e42138bbe0c74086839f02160b441f78211007e15ac308945d13fa060419f80a90b51069e0d385db03322e6a108c31d021600fc075821122fe215c4449277165d084618e810b05a20fbc2f0895b01de08443418ba48423083418e810b007e))) (q (q (ReplayFast.packedGroup 6 0x17e02f80d7016e0f7c81f40d780be4ba405b825707be087421682f680bf03840a682d101ae038405b86cd11ee2e14509851f0b4620e4367805f16464a14133817f10ee030c091846b181d048e2f4943d111e208c9958c270766306a02fc3e905e63bb476b8f0100be14fc71381f51aa2048c81242f387d2194461042d18b4e038213cc6090ce5035e06b814d01c1035e07085a301c2035c13c82d1143e0bf4164901907ca2e6a168c38b07ae181c05b8439121a1c9484f86d1142a0bf49478b9684f3035c5d383d724f622343bc82d11725035e38980e101ae168ca1d40d781c2168c0708607016e0fe494285f10ad60814a08826f07360c6429b85d701ae0ee41dd837104f21d4c23440d78be2398420880b902fe035a16ec60104021bd2119c0df03360fe4137821304660bca070c0b725c6005c070842d1465038605b92e30e26005c3b2933514821b0c522852109ee496202dc76500b502de05b814d01c202dc195856b25d22f3451282dd166a0fa4974865117a10cae05b814d016e15ac16e80b725d20384195833d07a601f4591433f861e440219ec0b701c24ba45c2432b816e4ba40708a12861f436411840b7802e038405b8157044a28aa17bc01714760cac52340b7816e46e417b83ab25b10bde00b80e1172102de00b80e1016e0bdc8d98bc685ef005c17b4225802e089217bc2f7044a005c92b8a4685ef005c60c801707a628cc03e8b4a816f038418780e1040a0bdc19683dd06760c4429e92d9067a02da19dc01717210bde29c820505ee0f7c0c0831123820e549b78649238e4b62196c01717550cae00b843914690bde00b83e714660bdc9a9430f861e005c1128a0f1bfa28d2187c017182237f45a542c98d862ee2070c56b01c20b7400b82c917010b2e00b8b9e85930b241f382ca8593005c070831d040a4dcc8a0840303620b2421683dd061e142ca1a86cd0796510c3948f02861f005c622883f18910b2600b9373147628d439491b307020b249768a4685bb45040d88403237217c4304820526ea4d0c97a80bd059f175c969886d0a6d038607082cf061e2c8417e82dc864b1de49cd42dd87ce01342f48b2a859f0b3c2d1830f01c20fa430083d711ea0b749cb85e917f90c3e50480e1080a130c1f493d720310b761c5840509862792167c01701c24414165c017080a1d9499a8a2b05f201342f48a4081c30b2c0a68b750596053459382cb029a0b3c07082dd25ea0c2426186cd221a37fc186c6c317450b7616780e1063a22fc36784c306123802167c2cb029a285a165c01705962fc459f91b3040218046058529251a179444387e50d023002165c017057a2ccc18e93350eca46cc367871301c204246fa42c9802e0b06825928d0bd231aa15ec017144501f6300939680b7005c99a8a3a807f22244d34017802e016c03e803e82730c041cb92cb2571016e02d8139059d00fe01f805b14d907f63498374838f01a40e941b99192175a0c3c1ef2805056e31b9184827f46a4843812180e604ea086d30709d903ae79f8536802f016c03e8139002e17f407581fd021a18a454d40eb80b6043403e830d14d9005e02d801700fa04e453385f914c204343148a5a802f3fd409080170c1e152c0c3401780b601f407580168243016c086813900fa04fc7fa807d00b6005c090805b00fa005c09c83cf02b6071c0dc82c107ce0af4858413f94c2299c09f8a5a82432aa409f8120858318a454341b3a37204ac07a80f90ab9061e02d818700fa005c53281b314c1061e7fa805b00fa061c00b41b39162298a0c3c07d037204e40e3818714f103ae02d807d037204e40e381b3125d005e00b80eb14b5003697786db001909f617c8562824304e409042318bca120a110c5e52561084630191ea83fb04e43c741bf8bce4f420ddc3cf0b7506e63ce80c4836701f426a418987ba4b6a0bcc5fd2725056e2ef80c482af15cc5ec4017863a005a03ec1dd00f904be2008718818f043c47e40a588e60b7204cc2091175016e0ad85fd0132016c8d9803f014a24fc3148ad0814b056c2fe809900b646cc052803f1712412c448882702ad02962f085dd15b1026601f8099171a177c8258891104e3fb45df4099825e02942fe809911c6061a04cc0a50bfa04bc01f8a13018e16d442a8857074e3fcc444933b013104be0bc80a5025e509c05285fd0312061a097c5fd007e1dfc56840a580b604bc0d983dd014906ce09787ba83331b7c0fd4185a52a0ee435c418382de08420bcc05b011f0fdc16c405b80b600fc5c292e71122209c0978b270bfa483c5d1405b8306016c0ad85fd0bba023c0bc83e9037d023e2ee805b011e056a0c1c05b02b60fa401f8a1b1712504c3fb8ff326762eda0bcc8b70c32143c50e408f807e284ca6e8b8a80b7056c02d8901007e0f4c1f485fd0b6a2e340c191690b322e3c0cc8b830d7e05e41bd8291011e196a0adc12f007e2cac59192e71122209c0dc413f8bf218a208ac39b0a75031e01f80c681332e2c9468bbe80b704542f081ff0132016c06f812f007e1e8c09f83ad0c32524c42a885720c21ebc5d282c9174612cc47985990fba15b45d4413f8132056a08acad5013306ec09f85fd00b6037c1f4822b1fe61fdc08a8099007e504c509413f825e02640dd85e1027e1ffc41382ca827f04bc50482fd007e50c459140998376) (ReplayFast.packedGroup 6 0x18342a583f5278e24149868501096e0e1c388837f00761064a73839d225a072201dc20502ba048c01d82451f1e02ec198417b852e05de28b86cd021e14848888eec8077081412280bb22b9006e01e803b29cd003e1fa800f004e017c0bf801b2282316c811401b803605fc007802700be46e48a0806f05ae072c0eb401b82fe0fd41ee817702f6087c00d85c5278d05ee1198043040605ec1904203840608ce0bf800f004e017c6de85128407003c013805f008616ac887914082ff45040bf91b883933b1c6a881e51c4d05fe0e4827f001e009c02f82970b59003e1fa83dd001e080c119821f0b8a4f9c2dc813302ee0d848e2400fa372003c07e80d1019e1ac41b381ca801f0fd41ee8219043e17149f385b901ea003c0bf879284670fd414b83dd0406086410f85c520164f9c2dc80ab007a091c0a2420381a2033c40a401b8432087c850801a83970fd41ee820520de0fd41ee85c5120e46ba0bcc561018902de2b080b70af210ca06bc775040502de02d857d02f2035c05b856281af195c112802701ae0ea20bcc05b0afa0f442da81790e6a072c110c2250579072e013805b0afa072c2dd933507d218049cb857320521fdc7f99329046608a20bcc5b500b60f442be837b04ae25340e585bb04de084c1f48221033640a40bc938284af16d402d83d10afa0ff41bd801704ae195c11291fd004e13e4220819b0c020be42aa45bb871611a22dad3730afb143c2be822509d915f62878385044a14022bcc35b0716089420b45738716055a2b1c38b075915861c7832c8aaf3ba46ac84731db91546484890f0dd61bcc7ec44a5894a0104229454d8e4a4cba29fc29702d5005e00b91048a7b005ca154247802e091a062c017018914ee00b8c4c8a4f005ca1f451d802e510228bc0172869143e00b8dd08a1b005c9ab450b802e29a2281c01714f9140600b8a3489f3005c51544f5802e2e02277c017151d13b600b8a3a89b7005c63344d7802e304226ac017187512de00b8a468963005c55e44a9802e317224ec0171791120e00b8c5e88d7005c5664469802e2d2a22fc01716b9110600b8a0e8867005c5574431802e3152210c0171849106600b8a32882f005c54e43f9802e30ba1f7c01718610fb600b8c1887d7005c55f43e3802e295a1ebc01716650f5600b8bc2878f005c5de43b3802e2f1a1d7c01716110eb600b8afa8757005c58e43a9802e281a1cfc01716310e5600b8a4486b7005c4fd4359802e2bc21a5c01717e10cae00b8aba85ef005c61542f3802e2ed216fd469200d0b4e31584ae848703fc121426384c612ba158c2d31d9d098e2d09220849335640ef8e2c8253181c124862c81ab02d409480d482d717c480a8266823f15d4392852703724cca079c601033e4784816873b05610396200923e811317fc29484590ae9018e6a38e8300563a5c15282ab0d16018c75f808901ca379c0b580f321bd03967418d4701ca322476140e58d1600ac23b90df021e047c6e080b5228d02266a38e831d2e0a9415580631d7e1a2c01580f301ca05ac6f3808919120b7c76184db1d9105ae42f81111d8648346e040f38556351c7418e97054a018c75f866b08da11dc761920d191205ac6e08de701e6412476440e58d16351c02c8e830056021c3c18781212a1f3c13482bf01ca379c6448ec309b63b248e194ff1d8d03963458d471d0600ac429885f1d923b0c8e1849d02d502260878d47243a04240448dc1023e3b0c24e8d0702d5022642690fc80c71a2c02c802b08e603946f382632406201440787cf21921e1c134914d21ea236c04482bf069e15ac08781dd00c650048c18e4c84c711cc3328263219232e43458ccb021e13e41e38ec281cb0394131c7c31a15039633284730d1601643e790c904d2332c0728cb882d73a0c763865f047648346e0919f0f86324c765866b0d5a17543478ec900421abc37d8c6082c312cc91c942481db17c491540af8bda0f4c64387db128e40dc3fb87f90e1a1c5c35e86c30fbe08fc3d793c902c205ac18f87ef015e03343c587670ed2214407682f90dae098a074c0e9045109f65fd926716c501ce03991ba809b005c13e838b0656013458f903b05ee224c5b78801190d013613e832b06b2499c942881d07160d2c2f6804d05f2168c179434b95de0be41a5435987162b7c81d88931002321c598434b809a17a458a432b84fa0cac17b801707160cf481d88931002321c599433d802e2b82195c27d065640ec443888d11261fb441e88011b0206ec19e928524ce45040cd88290b462f8a19ec38b2076224c4008c870b462cba195c27d0696499c389838b0b4e0cf41f3832a8697168c560838b07d2169c1a5871307161a9c3a3887b11124a34a148b128697519c5874325864a223219ecae915d61a9c92f89a686570be40dd90190ffa1b0c4388b1108622c2a17bcff50c6109f65c7801717222b4413e92850b462e3421c8b8284fb0f4c08785a30d9e250c5918b8d07d218042bb871124f609f45c1946726a63c344438b7106f60bd47f9812e85e730244858be48583005c1608b9085a31c4c49442278c06089a133c0b700be16740134257885a072a110c1c111e1087600b93548397005c519838b1475048e00b8a33146a088452340e197ee2f3c1108bdc816f10b400b8a330e26017c0138981146a28ec52085e90395)) (q (ReplayFast.packedGroup 6 0x389a13fce5503be38920cec43f033a2d9213ec3e904650916361925b135108e627b8ff884670f4c9c2421f917a087c23e846f1b25087e6c484771f29086e88f91a10c95080e02688be83cf4ba406241c58ec642da0d8c3df1cc203b48dc8341228105ee19682f909e9058609891b8829f016404141338266183c2018ff526e6213c11c91ab048e2482099d1b901ea331493386090b4604b431382d4825b45040d891b90806081c09681e7266504b61038fe925a6497208fc2f301822e845d782f300ee1a7c5d641078ff2038644489a717590306a6c84850919022693d8bc4809f04b40998131009e0a64315842480ef012c3b18077009617bc92686090b2a18b409992672716043203bd26716fa022402580770d9a499c0bd800f29b2041c07080c1090a2ffa060c4f709660302070c48515dd03067e885c30a3210f45bb4089a4ce01dc025817b011203142b5875101c203045e940e1a4ce01dc025817b011203143a8924d01be003c2ff85290ad6179407084d9021a1b440a7816103fe2b8a086c4d922e64cba070cbd101831364997814f22e501de3b1804b8182012c9338609237245040cd80e100ee2fb45f58bef0bde16845f384fd08b217fc06f820717d212cc273883120ae047c2bd40e18112031203bd267021a03842d080c117f22fd42ff8203071e45040cd91b901be01dc31581c526661c948848749179e495c57492cf04be1c2c5f9827d09ee12cc76f8e9d088a170a0e2c5ff2372037c0e24203a4ce16845fa91b901be100c304875f038b1b4413e410d818203841c786090bde450403b91b90806499c103810d0ebe452c99b862d24621a5439b931902620da42a784de821b499c0608b7f01820384353838f0b4218248a080770806012c315810709fa11647ba8fb3191e434c80386ad05323e4c7dc86671d121c4c10f86c304a9041e9338b7a81c3012c9338b7c8183012c933859516f9012e083810d0112080c02585390b5d012e086810704060224933930d00962a04542838522021c44192404ba61a043408382032282066c29c808924ce08cc0258ae915ca1a9c1c18e8a809718249338403261a46e407a82a7228207143d493c70be20304148849b074a086c0ae804b007a03844f68c8f0d5a18e425e858284670f4499f42038b36182420193c7228202249338a8d00ee0e3c48691010e221c9444688912296029c41e87790f661d1c9ea86a115de0b4c2f881ed0876132c5eb4107821a022493381071512172c12291010e222f4c4468825107a06fc5764107821a45040cd81070da2080a083c10d228246e4044926701be17fc29c80c5020e509411985cb22021c445e8888d104a20f40df8aea820f066c2ff8539105e20c43d7888920ae4f548158725266648c44648107134e2baa083c609040e17c4083427d97e6095ea12803f105d080e999872508a90436933820317d64c345f785ff021a17642f88be915ce12cc0ff83d908b50436101860907f616e40e1930d0a72499c5f78beb091614dc44180f5040e175c5f484bd11921acc06e862b0219080e8a092670406452c99b858d27f9080e101926717b60224541860908064f1c1c387110c4e07b457392cf0cea1ca43538bef0b362f9a101d26717b62f34044926706fe2a0a044c5a724ce02245bb410d8d861794294810d110e4a2a086c5ff09ee12cc68287e481133314101810d011109165f5843917c10436933822304fa11645ff4089840645040cd91b901be33149338223048a168c06e827d17fe2ff436884fd0bfe04340444245840633143b185a324ce2ffc942926704672f7c5f4843917f9080e284914124ce331403b92850c121b0c16a8203043e2dfc22c8b7a843f18ac7da42038806472c8a993331fd24d2c36341cb87d240d20d3c33d034e1d8c119833d03961684101833d034e4cbc3928add0bca4b04930904a8407042c560833d071a0e04525928515a5072e10f81a795aa080c4fe82fd034e292c1c781cb081d080e0858ac1067a2b6c9338acf15aa1a7c56c41a782162b0419e928515a60e141f283d3039622942048acf05fa499c4fe410b867a091408589fd0ec6069c56a83e905fa080c20641a7867a1d8c1e98ad48217069c525833d0216169c56b410b848a0cf43b18ad50c0e069c52586a70b462b7488087110bca221c446888f108620f43bc88710e821d1c392837b07160e145688ad30cae0ff40f48adf0ec247f408586010a521b440cd85450df211bc2ba424595b21b345b642038fee3fcc9ca8ada834f080c56a81a7043d08ce9688ad0843f2b5c19e84d90da21d8c56c85e90d860d74437888925a2412c56841a784062b5419e932f0e4a1d8c2cd85a115be2b74300819f20562114444927b074e069a101c38f113e072e3fc8889134e2b620d3c33d23c237f439281d915a505fe18084f506020c1c0a68615159d05ee3618b788247014c02c8e0681771b0c595401b860233dc00d80bb18fa4f5a05dccf500370c0400d8209077a081c2e480fb066e000c95c804327e203146518c7503be32da024d34b265d00ee319800280370ef481f400f82f6003c1fa860d0b7207142a593c7120a4c3414b83dd040a145c366803b0d0a03043588291048e006c10c81450092146c0d3846d2692149c3678f1b1ece3f846d5903d1e6d00ee00786cd052e145c0bd9241018a) (q (ReplayFast.packedGroup 6 0x435a15bc45900f908961128dd5084108ce0b28167171908a61ae92fb1af611dc7b6421f895e087c03e40e1887a01f603e80e1174106be29a93d281c30bcc3b186cd01c23c1208fc0c92839041e2fa8ebc81c31b0c5d6407d81c2047c03e40e98fee1fe47f980e881c3041c1f380e1209a19345d6410781c2289c20282f3020e2a140b58ad7035e2ce4a6f87f71fe64e545fa41af81c2289c20282f3020e2a140b58ad7209a4a14808935f17e5041e070904d22b61fe444489a717e503fe3158ebc81c303fc03ecb2900fa0bcc08380e081d3180c1f480e9264d03fe1799267143203fc56b8dd5175903fe1799267080a05ac5398803271a06c45d780df01fe406c5c38505071213743be81af1761078635d86e1137904b68dc80f50c1210a466285f103c204b20e5c9ff066e2bd20d4c4d11425069619b8bb882df421c008801312d104be09783e3082e05bc258412f8a7a0cf41d6410ba42a52c2070c3e907a6188c44f840d16ee0dec56b82f5175a1b344d386c31e0a221c7f980e1025e2e52070c37d13aa079c5c3407d87d20f4c070807d08190386085810f12ae0fa43fb87f91fe62ebc301871a80fb0be45bb82f5041a227c1bd80e10f720e145ca807d216e04be0978603175d042e1f483d32036286420687f71fe64e545d7407d869e0aec5948bb300fa0bac80d800480fb2ecc202804d02160d3c00282f903d22dda002c5ed0c020fa410083d3039619342068233204a4fb43fb87f90d7a3fcc11f87af045243ec0d481a5015a00bc00284ff0ee61dbc03e80e3056e12ec1da87dd0dfa0c7c3b842eb8c020f4c5008ff701c62c3215dcb29018a0f4c1c78923176508462598210851712f435a82ba82ff1654227415781b6051209cd33502fe0a2c0ab813906b1055e99a82eb272204e40ab42eb827213ba16ac46907ea11aa145d37307ad05fe0bf826d834e0cec9c8850282ff05fc99a810f0732069c19d84f5284e40ec1d988870b323fcc0138601025d08de11281a706760b2c82083d480cf17c443b8411277e019c11b425f8bd2151c3fa89a683a30f4c19641ada28201bc8dc4191851e0bb205fc0bf0795062e1eb800f034d06060ee820d02ca06420b1c18107be4b641a1863d03f6033c06883bf00ea3d3a080c40103161cfa07ec0fd057e04040bf937302724cd4264914b07520d6c20c8725071a5122080c42d020203f498681ad072a0ea49b99141048645040cd835b0bda13b41e881ff004e0d3c15f80b726fa538c392836d06d212dc74b8ec104be52fc22e868b08b216c4387826d0896110c75f4127844a0c9207bc6eb09c5013e3b1804e810f026c91d404f860a10941d1816308360c141f982ef08460eec4cf842520ca499c15f810f018a013c23680a70a32166c0a1814503aa168407b84bf0d9e036c2578025008a0a343668d35052e23dc391842b010e1e043e792491d4a386c1938e7e809f0c141f9842307761094093804f051604c4174404f860a0fcc21183bb08360bc4093830102c60bbc1de899f084a4194933804f03aa449c0e885950032036c09d82d5086e105216ac28d0a4a0d82027c3f3060a049c36680c505de108c1dd83b9084a189430f82d5051a013c17582e90b92232429887270b5d0b5617782d48603420c84242d5860a0a5c18082d4809f058c18283f305de108c1dd8425051a013c17443018dde1382093c16307e60c14211841b05e20bbc1dd899f084a41941c18127211e134c2ab8414824f051418080f701b601149339127018a049c83a821f0d9a0a5c21d8b4f0b2a105221dce4b0dde39521c1c30507e6109421183bb08360c0417783b924ce026c2e483830b2a0754298438387e6108c1dc84250b5e4b948af932e86030ba4145814282c70fcc182906502c6029c28c8143028a03dc02380da82c7058c20d8451089e18ec31b85950e6e4cba0b1c41b060a0fcc1778423077a109493380090136449c02381450276031436686250c3e10ec2ca854f02c6175c4648525051a0c041c18b4f1cb910ee182841b07e6026c02382ef24ce449c06286cd0276267c88c906505b6049c8ec9075060210541c1c38308f210ae72881df1c4106760ce843f18850bbe1f9830520ca267c21183bd077610940c786070856232417482ef0516450c09d442b8aa6065220dc397060a4ae4965842487f33d7c3718f6087eb4e4428543af8d0e46421c1cdad0dc236c21b3c6e31d6d018e0318ec086c318942c3435d9ede3dd42398d7e867b059c1fc43378192069a198c5e908550c961f683af09aa1224254432180b609160658ff502f601c628b86cd048e01c20b0c16512c5032e00783f5040e183c7fa91410196213c1b6930d26e6122c1cb876112aa1ccc641871f0d6a069c19d849d0a061c4c2e5838d02ca0ecc2a98e388197003c0d383f512aa09149998307064246e406f85170d9a0f5436c80cb1eca445c6e585510cee0584154424587ea255419091b901be3fd400786d10e6648c4824871f034e032e28b83c707aa12cc27b85ed021e32bc1228325110e0cec06586a720c21c4c31a82f309d23cdc2ff80a7234636aa192c41b195d0c867fa84f4860339ec6d481df1c850b5e7be82d71f1a1bb47c542d79efa0b5c3738f8885af1b8c7be42d58c563bf2169c49723510a9e00c84bc843f087c45e89c70ead0a5e72b8d5103be) (ReplayFast.packedGroup 6 0x5ec1eb85030ad2127215cc32b073e4e4417b412f8d9e04bc0ca85271c510ade7a58f5107c635e2140cedf1da60f7c77542419b4a0f8c7de4237848a0af20e5c5812695062e9699318830304742184139a43a0602018c42d00620bd40c582fb07e60f5c1d18fef29c204e41d194e1046d00ee087803b0b3e0ab42d285a7021e009c1d981a70442090419d403b80760a0408782f50442072c2cc818b07e60cec1d983a329c2069c24482cb057207048b241cb80760e8c0e5810f05ea00ec156828100620adc8eb83f107720dc415cc26f03150ade11b83d683970bd401d8425021e0a0415b934b27fa1d4c82286c90a46072a15bc2f50076475c1dd83b9056e09bc88a88a703e2246215bc28103150ab602f8026850322a401d42799b1a0f2c6cb42779f4a3eec1f18da284e73bac03e8ed281a70c3c06942139b2a0f2c6d041b7a696411205bc30f1ab100ee21683ab007600c405b4127855a0abc03c8360816f0bd4087851f016d046e6f584151bdd034e6a48d4f07be352a05bc10f269a1e9c7a4403b821e00ec08d80b701a5046e2cc81f102361cd4109821c8237043c11083a905fa049a069c1f903ea38740f88e4d029200ec087822103ba009c06985a90a720ddc76082b702363b1414d868f1d0600d48038eca82370f7c75f91311d961c4c17b40d3804215c48d4803b021e07e405b8ec0807709cc01d862b021e167401385a303f207c401894f11dd237e417a82fd056e23b462b8b57282e14a42ac84e48077043c13984c3021e025417a803b1b660eac2ce85a3013e07e40f881f5282e100406982e90502046c36781b70ba202e4a39802281a70ae406941b78c0e51dc07286270bae1c048ca853682370d240db8df502363bc2139c59d0b4602540fc81f50062043c17a8cb504ee00ec84490ff21ba0bd4303827304f2175c29b863b0c86469435682f284f3189c0c786cd0dba1ce41794277806202542d1859d196a043c312862b0c3e100491f9089209e437444d42738d9e06dc8708ef0806300c408784c3115200c40c5c2fb09e900c611182f500620bf4190924127c2062c13b833b207e0ee4a1982cb0e521c4c1c092ce836f0bf445f403185ea1f5c1d682f50b4e09cc1ff82790c1206dc018427387fe4c1413c938d250a081c13982e705c24ccc84987370daa1c141f04031a35600c20dbc3ff0c1216e49828279271a4a141038c8f0d5a18ec9a5866926661b5417281b6861f0c3c76a83e31dc10c3e20a807d1da10b766e284151b9106de0db83e084ef043c013423f8eca3c4a113d1a906a2050a0ddc42d057904761e983c7023a286c0dd87f9111249ec5dc8227165608fc1c787fb0f5616848a080812639089e11f838f023a286c17e8227176d08fe0628405023a286c1e383ab04ee06ec3fc8889061d06ee1e3811d14360bf4202840f071e0e140628b9707564a1413b948b1655047608e804b018904760dd811d16f106ee11f81bb172d08fe7fa8b2b07d208fc0ee83c705ba079c0d394670932102c5dc42dd878e077411f8ff516560fa416e8b890e261d1c2d3834285bb21ec440880105b906ee1e3804b018a04745bc823f072a2e2438985a31772440444681bb0ef20d0c3a3439583d2031211fc38507162e5c0f48b888377169c1e3411d809603141e3811d16564dcc201930502662e5c5dd85a108722ee208ec11d0fee3fcc8598bb6823b0be41f3804b078e06ec5c481e704ee1032025c04b047e0e3c1ca85651125012e11f838f080a012c5958395023a224a11fc38f04ee069c11f87f90886069c1c7823f0ff21ebc9ea8bb90ffa21c41e385a1176e11161a184230c39110e3d793d517720f1c202804b16564d6c205c595177508fe0d38277080a433c643823e872b0f1c20283d324f62ee492b85a117120d0c389874711022004867804b11be2caa16ec2dd11120f1c06281e7098e0c3e93d85a317710b7613b840a847f012c595422b9d92354c0f18e588403059c187416d99f604f2058c72506861d0200fc6010bda0fa410083d324ee0c3c16e8529110e22440b683951fe608fc3d9930f045643ec058801f098247c2187c30f24f5110619682cb093a0f5c24c81a6887f145ca04443d87b2069a1cac66f220106e68a080dd229646e41ca81b8862b0c543af443b8ca22c420e7c1cf26750b0619d903b058246cc0d3443788da463a215c46d08c100062368000885311b487b407d88fe01f2211c4fd00f9108628a807c883311f403e441788f601f203fc07f00f9105623c807c87f311dc03e43f588ea01f21f1c47300f90f7e238807c879711bc03e43bd890201f21d7c00f08590b6e25082da81cf0f7c073404d880a013202ec05d075d012e0258244875b043c29f43ab821e05aa1d4c10f04cd0e562c78702871319ac25240c18182091203bc07704890e0e234850b264211aa1b6c5e50bda0eaa1b0d215043d04666a78eeb023237ba1aed33505790b6e06285a305b507360e685d68103020403e41cb8aa2243c1fc890f0dce1bb47b241a98352072a1adc09b0122008a034c069276e22140e94359a1de12f405e813a86871a9c03e433d817a0502114c22900f90c96284807c85e70bcc18fceb51dda1bcc77b42f386020bca182ceb51d6e1b8c75843018dda1bbc75842f39d660bc63788eea85df01f44778edc85d735c403e42bb8ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f02025c1b1029a2ea4451807705f20f4c86887f90ffa22244388bc1088a1684044403f81da0134025803f05ea2cc41f4864d177503b6025804d060e2ea2031cd49082e353a026c2470b3603b4026829f02ea0a5414482a10686018c8ab816d1a8e106475f4175848e18ac767412b87c63f02026c2470b3616540ba818706860134095876d1dd609fc1fc858b1dc1062e20c8ed4830f091c31581e882eb091c2cd834301da3b1414e82470b360d0c6a7416d9d860a7c77540ed809a0c1c1c7838d170a01341c7804b060e2ea4076804d070e0c1c1c78b9281db0ff4076413d87c610647db412b9daa106413940ed86220c0c026838f06f600fc18382470e6a0dc48fe827503362c9c5ba812b087a03b44438ff3045a2e92095c5f103d903b618392d71745012e076813d01da012c026803f05ea0e3c05d81a7081e532c3fc40ed809a0bd40b6804d01da0c1c1818211195e221c7f9941b16e903b60d3804b809603b4026830705ea04ac5c2816d871e4e7ca3d412b809601341c68247060e4a1c38985cb174e16841a1874710f62224a148ba2809703b4123804d007e04f41c78b230e26172c59785a106861d1c43d88892852012a076c03f048e495c0958b2f01da057419f813d807e0c1c593412b8256091c076815d24ae0134203813d0e2208c42f293c2827b0c1c5d3412b807e02ec12380ed02ba01342038210814b04ac7dc8da107c63e8a026c0a5048e0314051839b009a079c2d385a3294204f40b6821f0512169c303948d07fa061c3f3416d848e18ac09e839b0b46169ca5080a304a104f612385a7014616741cd807902da119488f8374809b02941238607027a10d40ec80c50b46028c2ce839b0606066402682050be206dc0fd8ce502ea062a0ccc247018a169c052813d03b2181c21a85a301461674181821b231a1ccc2268211036504f612380c50146167418386cd027a08442d385a30c561b3c45f81991f9e36ac16d83bd1fb504f612380c50b4e091c05280c5009a168c2f8820507fa181c1cd80a3027a0a243f383190c7206dc0fd836f02ea0ee429b8e610bae033c25e41b783de06f443b413d848e031402685a3107217c430380a30c5604f410f416f9f8e10646d34137882e01f46ce40a5826e031405282470b3a168c2d3829f07420d0c11c4137826e031412385a7014a0a7c36683431ded04de06282470b4e167405281f703ce07e443b81370b4620e40cc85f108220f341bd803f05ea0ae405d88f707ca10243fb87ed201e219a0b6d08706a205b2052c247018a169c14080c502de02920ccc6cf0d9a0c1c10888bf046505be0b7821b048d05be12380a30b4618ac0b740a5814a00fc06282470502028c2d1819905ea0ad410f8295036e094431082df0406084405d81a7009a0d240ae827c8407028c10f82df060e0a5436682e10ec252bc10182c285c3028c10f830305ab1ccc86142c382563f3a15ac03f018a091c14080a30b46066431582519ab23b7410ec3e31dd106ce6d68fc307c63eba052c247060608142f880a5026e187c3158e61076e0ad2099cf391c223f8c7e18ce71cf9029612381e7007e031414080a30b460664183810f043e0a5414481b725020b7c12881ef05863a241098133043a06cc1918e6b1afe3dd40528f6e84a3087c16f9281060e0b0c744827704a20ae410888f712620df47c142c3825622fc192811c85731b0c5cb4281818a1674123425d8d862eda05fc0bf0bad0916169802e8473013418386cd04061b3c1088fda84673eb46d584191f9d05be3108627027b4084843835108c6004409e86430c82036c102816e8333113c3b68198843b197c3328f9e84273a24a5980391b0d06ce69a82530f861f2c3e78785010634ec6b58d91109635fa099ce771b423ee40528fa2825704ac7cb83f91b1504ae20c821282070e4c1a440e798b61e4c06d403f848e171c0819141025600fc09981b3034e1ea48dc80f5080606b430480e70aba21dc4d685af043e16342c18c8f0ec21ad4a6641b3836601dc1f3821d071e0974025421d807e04cc062403f848e06cc2d380c50096091c2d380c503660f4c03b82f50d9600fc3fc41b38366087418383d900ee0bd45d18699174906ce1238307036206cc36788bf0d9a0844780421d860e01dc17a843d160e1b6411c8b0484230c1c18641ff862a1d720f4c3431df906ee1398d4c82d3059c0b48ac2830308cc0d341719f6a4e2473a414b9dba3bd41e58ee881d30c1c90f40d793a21644171402f850200bc76a83cb1dc100be20b83f51da1005e26480d6800b0014196937301d200bc00b81a707a210341eb87f71fe613d485983d4805f00149b9832d01d2005c0ee834f034e06041eb84f507aa505485987b9005e4eac161821081d30cb421682bd000a26040f4804c81af145c366817b1ed100be1ec81ff0f5e22241da93c921f6403493b802f029605c438580d6800b00140dd405b86861d12002c17900b600140d3810f1fea0b543b282b904de3aa411e80e908664e441f640e981d2321a02dc17900b505961eb92870939016e3b283931d9d00160bc81a7000a091402d8245057a087420787f90f5e4f2406281650449001617081a71302001422f8017070500162f6834f05ee13d417c800504fa0fac0b283ee85ef10cc1a583ed258a120a170c1a704422604122832d07b2) (ReplayFast.packedGroup 6 0x1fc00894b5240a18dc8428ccd0c7214e42a180851c3207dc4558b610b660ccc1b28fff1cc1021603f85430a72195435586690cce19b415180310022481401a80150c6e42140418085022e38bc88f80e503ee22ac781839306ae2f7a042c7c30f9e02140a4d11f1e05045e01686551189020e6af8d3d1b5600e488f8f03010a1f4482e9095118a111a008c03700fe00c411c828d054619b40088d411a86342c80080828023005433686ab0022325c7494011806e08e408b805300fe00b468580e10f861f2c0ee87cf101a00dc03f8031002a08e414680831d5218ac00840838c6e18ec29683790d120d3c3e68020806f0054018808323ee08e414680371bc5020e8fb86671be100de37280310d56481401b807f002a47dc336911f01ca1ccc6fd8ddf11a6384a01bc07f002a00c48fb8239051a0a8c33686690d5618dc6908d1f1a46342c3e187cb0f9e2034842803500a2198489a8d1b01ca00da03fc015006247dc3358de9010601fc11c828d0cda19ac3338ed71d0a3a6401594ff0dca1f0c76c87cf0ea60a1429640e180561244a7f4083854619ac6a4407f8cd63b72018c6ab0062325c00a403180620a8c3358d8f1f36199c33580311f5e00c4336866b1e2e1aac3358239002a00c403f802b29fe1f0c3e792491e3e0afc3998fb080ff0a3464b8f28806300c435583e3002a325c7744031854619b403f8d5d1a161f2c4068039006200540fb80110c563662008c0150d561954008407f8062005414682a30cda1aac32a808300fe356c0fb80391a161f2c406801105460a3400a862b1add00462d985390a46004422340838f86005433686ab1a160a8c28d862b1ac901fe33682a30472019401887cf249244d415f87331ac200de01c801505461aac32a873303ee342c3e5880d006a111c29c85b30c5636c2018c239051a0a8c33686670cd21aac03f8037006205d46ca8d6d1b5653fc87987c30f9e492489a82bf0e6636ba03fcd2b1a52349c6978065007253fc3e187cf249244d415f87331a6100c603f8543002a0a8c33686ab1aba0c9c018825480ff150c01b8239051a0a8c3368655006a111c402880f0f9e1ddc6898d5b00ca492489a82bf0e66358201ac6ab002a00c6008851e802b08e414682a3011219b433586670d563a24109801503de53fc3e187cf036e1aac335808905460a3411c866d1d1201fc00a8669014a084c33381ef29fe1f0c3e780350f9620341f18e3d0a86198413980e10062084201acd871e4e3e4c78f9249048e3e8200ac07f0cda02247448239051a0a8c33586690d56195489480151b0e3c9c7d18e3b1cda0524283893903be00d47d2803b0a7216242d74015a252115c03f866d01123a2433386690d5618dc0b980831f9e05c400a8e3e81070224146912902e609fc03f866d054619ac1098e89047219a4355865529fe1f2c3c2880d04fa020c0ee80e1088e14e42d785890502150c11842819c62385c2838e4081c3004407082bc84ff015c02a8e6284fb00ec108c081018905ce03f866d01120a8c33582131d12199c3348d9d1b4234b469d94ff064e150c0a487c904aa1e7c00880e102e6089415e407f83ee084403f42738cda022474482a30cd6084c355866703de53fc3e5880d0caa0384223407f8cda022474482a30cd6084c355866703de53fc3e187cf00fe03120f7c1ef1f3d01fe11c828d0546022433586ab036e1aac04482a30cd608e4146807f04ea3c7c09e8733057e09a4344827304ed09d679383e31e5509ce78f813d0e661d4c15f92491f7904f609e8fa0836f361c6c88d6b036e097e9248247857e1cca108c0890d56091c10880891991084635586390c6e0842123c1f70ab616cc3138ef484730a3414f82a3011219b433586ab1d0208e47a38f211aea080c8948e671e8e447c4698f5a802b150c0ef801484731aac11c94b5223e16140728733048e18ac20942478d5608e40728733223e4c94a5a40e581ca146a11cc29f054619ac35582330c560ada119c6ab0a350396315911f01c908c60ef8e7681c3004414f82a301121aac0704211a96a4214a759212836f06dc6c88d6b23c6367a0dbc3e3027a3c7c79540e18a3e038433386370d8606da101cd7507c63d320dbcf551b3a07bca5a91210b2a382408b8a1e82db18dc0c640118112004435582a30cce05b436181ee82db0044355829f054618dc0b640499dde1b94182401180921aac33386390c6e06dc361851b210a004425e8ccd06c906de36182a30cd6199c35581b38366146a024c0490546022433586670d5606dc36194b503de06ce31581b283df3ed41f18d9c83cf35341f18ede837b18ac0c341b78112199c35587650d861f82024c6ab074616c41cb804883331c4c24f41878c96039439941759e320f8c6b1416da242050a0afcd4907f23b42096ced707963b8a044c0890d560c94076c11d1745022604486ab08460c9433686670cd2030407684db04ba1654278814d025a05b42ce815e82db52bc4aa415f818a06542b38e451316231a096c03f05460e741cb83a3028a050c0ca80c5016a0a5c89380da81db1aac211832509b6022427886ab0ec6499409440898d5601362118325084228fa025c14d1752012c0448867009a03145988bbb07d20cc2026c04d0d9a168c433889d02bd012e096804a81132e3c026c14d10fe030c5d48bbb04be)) (q (ReplayFast.packedGroup 6 0x40320b8c14907ae1a94165416b807e3af202fc03f0136017a0a4c177046d04f619d837f076504e61c6838709ad04ae36685171e0102162cf80848233082c104802281cb34e42128287062d02162ce90b7010a04643b281850a45021604290b681bb410c10740858b3a046404280a301ca16742cc8119010a07d43b289d901ba149c778411987321d92042c59d0eca16740958599038202144e882ab06ea44642c4821e810b021483a826f043e4854157803f057a04241a181188257020c492411781fa07f435641058842108c51740fd80224112072c5990cae1b3a06ec4210579017e023814480b702340088401208a0b543ac401f857a007c510805f142e03744f9816b034e0f4c02d8a1f24f6509c4498a131002195c3228a1481bb017c50b801f144203742ca82bc81bb0f4c1c78a1f24f6224c400919709ba31dc50a8a130346282202fc01f1442016c50f805f14120af406e81c5142903762f282bd029a069c21e86b713e64b7c0c18a1280bf0af4007930d248210f450a89f3070e1534956405b857a007c2ca8a20803f007c50b805f14260f6c2b582bd0c0e0fdc3b184d900b6081c92683b103fd016e00f8a17057a017c50992df13e60f6c504819f00b5023600887e680b74cbc3b1808d22be397200fc2bd080a016c504928713e605ac0d3801f01f9016e06e8a1300b60f4c15e81b1034e27cc08291b901be450415e81b1034e080450f838f0806223444987791002039426790cf0e122854508824307260d3202dc2bd250a28541c287290872287c08b888d0ef2169402d4117857a037450981b1034e04169eb8cae81bb0f3c02f8a1707160af438980dd02d6181c4f989231412100c7fe80df01ca21ec44492d71435039615e86070e861c943b08a1b143a1b442ff825681bb0af4303805f142e069c06e903b142a221c2bb87ed141220a420193ac80bf0af407289f300be069c81d888d107a360407ec5a3143d03961c68713057a053499781b5034d03760d380dd272227ca06ec2bd250a28241f4941481af0cdc5db40cb9ea20f7c7a540bf826a0862042c085072e032c05f82bd001e069c9b980c5044a183c9f39141071a0af41108139044902fe042800f0c1e03f49f34085817e00140828084817f4dcc130408d8ec649ca03cc07901ad022e05f81cc81133eac0958da8810b0ebc15e406180c212ac041c68d00ff004435640618926029c01cced71dee0f7c7714037807e051201ac02b19c100567d88fc507c636c2008c089002a19ac355803720ea0a3c33381ef0512039401a801104ee1d4c372803880bb079c7694039827a367a008c089002a19a433586ab006e41d414780a500221cec03f4037806a19b404480151d12004433586670cd21aac31b80371efe3e7c7e78f2d007248043e187cf00c2119c8908d9d1c12023402e87531e0501860088089002a199c01b8f7f0cd23f3c3368e890cd63e7c01c92010f861f3c79686ab03de3ed41508065249205d489a8116806f00d400a8011011219b433586690d56037403087330ea60afc04580370106021201bcf411ede3dd41508036810705240b882a1010609dc3e183550d124db20b8c73b1eb505267ac82a10149022e0308733057e00d43a9866d0112005474480110cd619a435586370caa119ca5a9085240a084c2b5805102e2022c3e887d5212a1fc412981731f0639ac7c286890df60d5c395408b84ca09a43448f8506a639e2030c0dd0cda022400a8e89002219ac33486ab0c6e19540458467224248141098061029201747028e0b11c237720a4cf251e62447c0a4405d80ba367c7c0808d223e3f4a030c7d1212a094c0b98f831e4a3e047028e6b0d5e0b34030911f1f0905ce1918ef0811719b40448e89002219ac33486ab01161f4484a80830542342c7a3408b8022022433586ab02ea0a840b9808b00fd05ce13a8d6a8117022c6c88fb700ae0234343826b04ee479c1a781731cdd022e032884b229a022c1a782772696163469d83e31cd905d67a08f211e9a0194425914d0116399c1a78f5b02e716349a541719e4a3cc40a4c73b1e65037632a86690cd6022400880150cda3a2417a80dd0f861f3c31b86ab054a119c01a8149058e1b947db92491e5d05263998753057e3a749248fbb1eea1cec7dc40dd9a16093ca678f6e806b19b404480151d12004433586670d5618dc01a803f01ba0a942338fd11f4e3cd47ae8fbd1a161f0c37287cf04be3f5208bc2bf0e663f3206ec089002a19ac35580dc806b022400a866b0d560d7401a80dd851e41d406e40e584063d1a06ec2411f4d00d600a801101121aac01a40859e4209d41508d6a81073a2410980a5240201fe7b78f75006f0f8c6bf40358cda3a2433586690caa3e9c79a8fd70072094c3e187cf030e00d439982bf2492447c7de4035831e03747ea810900ba3832018c6e51f8a3cec78e8fb129de385200ac0150d56147a00ac0150d5600c43b1851a806300543158764802b0054008803129921b0c07640318d56199c28d862b1e09005611986ab002a19ac315883720ea08746ac40158c6e004435588eb007e147a008c0370472004416280148023199c008828d1d410056334866700223c0403f86550d5619a4333866d054600c40089205006a08e401b8083005a005422388050f9e14b43448148802b1aac33380150062) (ReplayFast.packedGroup 6 0x73407780e900b507360e685d3038a04d407780e901a6484c0cc41cf846a01da044c6ef011107362eb80e919ad071e03e8edc838b03bc8b09225008e18e40908fff027a153c2eb820519f6329a094c139025e014409441c39dee3bb41fa8ee280d307c42eb858702b201a435881c683830fec0e184f2837b00fc877833d25f103ae2e891a501d506de02f9012836b03c421241b18d2201fa08fc11f104220ac7f987b5039d00060de8000830f061c000404b809600020cdc2db000101a6034800082ff05fc000406780ce0002027c04f0001066610d8000821b0434000418f83620002094c129000106161318000830720e4000417d906e00020bdc64b000105e6997800082ef0cbc0004175a4d600020b9d4d9000105c60ec800082cb4ba400041639cc200020b0c8770001054689c8000829f1364000414d8c0a00020a4c621000104f630f80008273168c000412f8b420002095c59d0001048e2cd8000824317bc00041018b4e000207fc609000103c63b1800081df146400040e98c560002070c627000103763128000819f17c400040bf8d660d62058c001007e03fa057c6070001023e75a83011d6501c6000860700e1021658190e5006901c6200808c80db3bdc6e484cd1da9014e00083431dee18ac08340518b2a000200bc14d0001003634b8005a10a00fc03681208003000400b8177057a05d420d81a70a2e32bc4438ff3000a05241eb907f216a0b2a000c177057a145c00b800503ba05240ba841b0d9a07040bb82bd02ea005c1f9803f0a2e33dc00680cf000205f42f9852f01f60a2a000c177057a1b3401f85171d6a05dc15e8175002e00342b5803f07e6538400091af251204ac1ce852680031b3428b80011dee05d40bb82bd002e14ac10b80d10d9a0f7428b86e900a2146c89280bf1c4e145c0bb8eff1be235443a9848f00a600a47818ee319c219fc408842a80a3145c038400d82ea513c028800c80e300040bb82bd007e0c7a006c177001a0cb400282bd027a18bc165405182ee00340c2832c802f13d41ea814907ae17dc1e3400d880a00140a483d703a2003483f8170801b101400281dd13020592002c6cd0a2e03c40bb8005057a023c0624005818a05dc15e803f000a1f4c0d38149000a05dc15e800d08360f5c165833b05820c2c1c08887255e1fb41d9900f0b321272006c00502ee0af4000803f001a028c1d182af04960fdc20e83cd05960cec160830b0e260e04194400d800a05dc15e803f23ae0ee404283f1073213d40d3814907ae127419d82c10e26221c4468ff3107a1de46c083b3001a066c11683d4801b0dcc2d280b0800b00140bb81a702921474006850f065a14341eb80af067500360388183001a00040bb82bd007e028c1d093088003040414682830292005c00080e903aa14ec07080dd018a04e472f828f1a6e00ac0bb82bd007e39941fb94e1034e1a4c03f840501de1f1c3e587e30f0a0bfc67082bf00a241ca077d4ff02c20932074c1010d2601fc06e80e1051a00040bb82bd007e0fdca708597025d03860c780dd82020a340008178802f05dc15e803f01ba47bc06e810104de05dc15e803f0eca005a06ec10104de01c40bb82bd0c5e09b4000c1010d26037403f826f01ba00040bb82bd01d213d40a483d70582221c83083c70bd60f52000c17b020205dc15e8765050606640ee8693007e08fc6bc80010f06425468590d31e9503760bb82bd02020a3c349803f00221ab406e84a70289037606e81010d2600443568177057a03841fb82d90b3e052407740dd82021a4c00886ad01c205dc15e83f705b20a3401f8fef051e07ec0ae84a70b4a051429380c3034e0db406e40e182020a3c0bb82bd051a0a0c0da876501c23c542878163030503860da814f00e210040808011051e07740bb9069024634fc738805901c205cc73e414f82920f5c16581ab0939048e080828f0246053c28b8dac829f01c420081b5002205ca091c101036a01c48348401051a00440ee817702463dec02c80e102e63e42091c149020201c413881b503b60544200801103ba05dc0918059029e03847238173a2ee05cc3644123820206d40389069038a10040ee81b702460b9c3ad8fc50dca1bac7e185cf1f7906de080817701c206dc7e1414f805607740bb814f123e1e0a0e2c10100e206d414781dd02ee0af401f876520d23d446bc8177057a00fc08082831d0200ac0a78783038a4254a7f8f68838b04040dbd177234a1a720dac10100221a4c2cf86ac801b1d940064101820205dc15e81990022029c35680fd0c821a342d888fb0e7a1d920ccc17701460af20b2c50302ca0cb20c1c14908820cb41c282ca82031a840c18101033217a41e34199873a0dec0cc833a820301c40c18177057a00fc21f876508024d9420d83a306760b2c2819391027a069c0be80fb0a2e0404174400d88020032080c011030605dc15e8765074606dc356803f02024d941e281b50a661cb438385970d9d06d60c181b502ee0af43b283a3083605240e0c53b03aa395a0dbc6a90b6e16c20dac667239605dc15e803f234a0402038c17b02ee01c415e418382ee0af401f81830549068e78286e51e1105e63b281791d9d063e0bb8185a3aa0af20c1c66d02ee0af401f817507ee10741ed825b1082021a0bac765087d05ce9fe875a82cb05240b240dd81ba))) (q (q (ReplayFast.packedGroup 6 0x4ac026819901a5013601580f1020201fc3488250805707740cd812b009a033409c8101019603c406080dd0d9e00ac06d9225242a013490881fb1ad2042402740dd87b6042a027cd59009e531c16e811b022228c206dc0f10196013409581f101ca043202dc05b0362018a066d3730219032e026839902560432015c3a300550136095804d055a05d40fb8188809f3be477284151ab101360278101009a04e436680d901963bb46e393d7034a1c441a18ef105be3baa065c1010a3d03061dc93cc80cf1c4c217404b8096009a01ec067007a22e4a6a9002816f5204097854080eb02dc0918023264600fc31b825926120aa41c9807503aa3fd483940b7800216bc2c59225043d02b6056802080bb081c0dc405b80b60172058c1010256004ca5a8062806f00fc01b814102c2058c04d80f5076e05da036c06d143614145db406d89ee144450e4063837601b403140ad8636392a04ec169165d022e1fd81c10b7102267288e5507ea394a043c3431dd63b841fc8d4e80ef11248dc40739ad2087a036c1bb077a062a023c121040a45a42eb8047215101ae05781fe8007000c03583f91b5101ae1fa800280d3000401f8eb11d5e0f2c756406180a2089a02dc15f079610646a540098002002202bc001007e049a02ac00100be114a015c03f0369008e05380230056000401f8d4d00931bc46a2402b8246000401f802b010e00ce01f800102864bc412d815b030900ae011803f00663a0432f802b007e00040a18123021e0c140398eaf00b2476c6704033807e00040a180370046048c080810f0066010c05586f10dde3a2401a805500b239cc24a8e6e8067040406280230246016c01f80010286043c37886ef00663a240248eeb006a0a34039805700b23a6a02dc03f0002050c08786f11d12012401a807300b238f201ac02b29fe1f1401a40539c4600ce0f28ec28047008c01940078002043c24a8006806700fc75a40239e0a008c080812f115606540538001006e0a440a98155042a033c666814901e200cc1d283fd011500ce080812f004606540538001006e00fc0a18ccd029222ac1488155019e175c46480310246010c0558eed0dd608aa011c031014e000401b803300a6029c6668101000200fc0a181c9052e02d41d2944b00de008c1b181591e0a03840a485d711921d82029c0a7000200fc0ba8143007302d406d403381a2029c0918101007203040194039825e1b3c05381230202060472288bf05f201dc019c4fb052d00c608080c4800f3b8c02c8029000e00c46708007018a048c0ae803f0f021f3c01b81431d6a0a5c0e48eed051a1bac7508eff249223248a682bf069e0f0407f822f1bb6033c07340318202001e00380311aa20fe47764007800e3b8a018c0e91e09001e00381b1006203a46d6807d01d23f72018c1b1000e04dc0b74007800e3b5a00ac0010a3d001e3c8817f000e421431b80510899004e09c812b0da50036251896c80130524094400584ee09e420c83f91f31000e7e083bd1b310006000805b01de00fc0018051027d000e00280ef000621ac01f8ca500a500160748003026203bc01f80050012003401c807f0d26073c0778001007e00e400182a3026a024404d807f0c8204f409c8cf700a204c4090801303a60a9c034401380fe1a4c31b81170265003607791cb00fe03bc1774009800a000c3668060800b000c098800903a20012004c6bb000214e402d810f016e375c7078fab015a1334019865d2a020332002c003026203bc01f801300fe0a6c34980310161000e02d80ef007e04ec0068003000a03a400482b70dca0052004c03f01de000c02d813b000a002403f91cb03650016000805b01de00fc002813f0786190446081c48013000c0e680008007003401f80030cd619c407480388007003402d803f0276000407784510012001c001806d11824be432080e900fe00e601c801300d501b6090813d21c500360778083001a016c01f813b01de01b417382a9212e31fc044406d801a016c01f813b01de1ccc8248089212e1144a72800700da0272044c0ef007e0bac05b80e90111000607780010106032c8e580ef00fe0002065c0e9034605aa000c03f01961b3400080e9001a00e2000c6cd019603bc000844d007e03a406e803901da02260448da71f520f8c7df40ed81d203bc000844d0d9a00fc083806081bb03a4065803f1ec5032e0778001089a1b3405bc0ef01ba032c03080e9001a02da065c0ef007e1bbc074800d0195037601f80dd01d2004a06ec03f01d201ae7f186e91ed100e67ee801380261b843778f6a80273f7c3728f628003016c057800101d200fc07781870022004c21a814f0c72072c0c8844f0d9a00e4076401381de447a000c0e901ba00fc399800101f6061c0098401015e18ec02d813b00d60f141dd83c90116160429b400181de020c3ec80e905de02bc02d80ef007e113c00480072156000c00080dd0bad0006077844f001618ec29b8581000107460778082801b016c077800c80db03fc15482af04f641ca002c05b01de001201cc05b00da03bc01f803903a20f7c75686e51db107466e284cd1da1073602d803f01de014409f80e9016d07160a681212135064609e80dd0012001c25e947c826b00fc098819080b704f406e80ef00b63ffc32080e900fe071409a80ef038f3bf40e38d5880b7) (ReplayFast.packedGroup 6 0x1b6040801e80d300040d440678e9e007a032c0c7003d018e328801e804f00040134061908e007a02fc6a3003d016e092801e80b3375400f405796d6007a02ad33b003d014e86a801e80933fdc00f404781c6007a022c0c9003d010e00080d8807f0bf400f403d8a0a007a01bc00100d9007e000801e801300040044035824600ce0578343011a108c77e80e91dd500c60788072804715ac0114005800a4fd2017c0f125a100ae0158ba2805b00040b2802b04cd00a605780010a9e157c0234025a7220c7403386cf01e23c32011c0011cba06740d08593033e3754562402187b60d1a00ec0030b5d006600181d51cba01cc0978b2f033e06ac552400b80020422004c1230079001e300819f02ce179c07983a700b6538c39d81ae80031b34000803f05e6002401f8495004a001c00580611d69002e01f86f106cd001e01f8009095a1254012800700923542003c03f000200242568143028a02d400580210032125401284a1000e00743788eac803b00fc0008143028a02d40058021021e1bc432e8c811d29001e01f8001001212b40a2814309421254018810f000d00660048495004a00fc00084ad028a050c25080310246043c00c801d000f3b5c7508ee3000e00b40328e2719c20d043c080571cad00760128009000600fc08784c51da23ab474c8059006a3a1402282991d7e43b40f28e4f0156387a00ccd51098a3522005c6cd007e000400580e1010e051400c801d008a050c8a083410012008c08180090032002c097803f000203840438143003a017c0919469230a087c9b38170803300fc000800b01c2021c0a291410012048c001802901cd002e004800b0066008a005c03700160064014803f000200bc0ab403780020024091812f000600fc01b81ad228246e403b81d701ea1ac446083690e5e024c31c871d2266051201bc00902463fd409780ff040e0b3a019c0010012048c09781bd040e03ac660402981fe0024000803f019e00dc06880a7028603e435881ed090e02fc0114025804a00bc0008d4c804b01540048003000200fc03d8033025e05140128029043e02dc03a40298012048c1468299000201ec01f814502863a74345823d00de030c06f80590012000c08794b319c200a43c18781069e1f3c86481d7249210ac21481470bfe1dac25c82b3016620d427586d1058d009601280011ca500a602c8009021e00a2019c003018a00940008e5300f6000401f8143028a0d0402940258002009403181e31d8500a6916914c804b00040218025296600a403d8009024600240008e23066a00ca021c04300c7000c062404380f6000401f80430289015e86487cf0d1601f2021c1df00aa000471180c3001204bc0918059021e33843c1909520ba000c000804300ae008c0ca81970d7652041af804b028e331c7698e890ade15b43328085047610dc2f1876b096a482a02bc00900020c7419c83351d12196412986650cc63f2c2508fa280ab000476f402f814e002602a808701c2024404d802f0012000401f8227031a15fc3c685d700c60d6c05e805680c7000401f8055010e00bc0c68641044e0384004809880ab01540008063005e00fc00091fb028500be045802f00fe472c0418055000201a43788088811700bc03f91cb00aa00040968eec811303dc77740618dd63bfa017c055000200ba02bc0b90281015602a8001036d015602a8089000200fc02b40098006053400485ae80ab000401f8061000200fc0b680548113000402f9186810f029c039407d84d60684215407380e61a840f44073809a3bf2038c2491cb901460578434807b239c001803d01d201440a68403011a23440c1821e808301043df405b8cf206fa02bc1c306020bc4047404f8dfe054201dc02f01d20bba010c2e71961007607f808a802718040719283084e1ef42e092b48023000450f8dd517710036000812f0a3d00160f5800c8007000c0808139025600740028013010603f4a4f93330dbd00160018101002203a401d81f30272008407e81b105be0014114873b014900860018101002203a401d8072803b00440748149007604041fe808d00c600ac09c800303e60404095801102920ff4046803b00ae485408a8309055d0046008803b02020084080804c8023000c0808d688007004c080807f0d2606c400880fd010600ec09c804f009a01c48a080e90212000c00e829f03f5013e000805500b5004e01d8101009e03a403e81c70202004a03ec04f01d200ec080802180423562027c101007604e409580870da6018a01dc1f10019008677e84151dd1000e080812b000603a402d80b12292021a001c1011ab2000c908817d04a201f4a5a8efc8007040402d8ef501624524001400d81464504006812b02720404074814901c246a4010802f00fe027c04a86430f1a00ec84490dd277900ee08080a3025646a400680e9004200bc14780fd0542020c00ec2ed0256009c08080ad0e96007401d84231451008609581012352028c00680e903f207d409c838922620aec04491a9071200ac01381c3242a0d2402780210ea60b5c0f081051ddd013e2b889c4801b02a400680a30a3d003609580a905a600340a5404d81fa020c0bd400d82720032015c12b0202032c07884250056013402d82a10489013601580cb01e21094080804d05420bbc0268493029d013601580f10202)) (q (ReplayFast.packedGroup 5 0x78c6e94015803a157c013804d00120f6c1ce93cf003a14e401d80790031003e0918072800300340918000800b03c40044001800e000400a800d012e028408c8009001e001400d82d11c52001c0048001001e003404b80a10232001400d8017002a027200dc3db00420e743cc83bf01e201aa002c009002e005400781dd0036065400283db06260d1407883f70526107a00dc015001207741ce801703290056097800c801f003c009c1230019003e006812f0012003c02783f10d9e0f6c00989d1072203c4143841e8027002400786cf07b6013c37f800106d649441b4936e801f05e4004400d80620022000c00902e6044c00781dd02f2163400080d500170094017800a800304bc000400b81e2003c36688f700d23762004c009001a002c201812f005201dc3d4803a8003100c03b8001189600ec8468377266500360038b27001200fc097800c8013001c0048b2f00262c9a004c0370016002401386cd019e063c02e86cf01d200541648eec802b1b3438885cb11ee3f3a005c00b034d0036037806d071e005400682a305423aaa009c38f2202224c400807e801b010c6ac400b801601645d1400b87b20e3c03f87f90f5e014c08e4007800e03c40158049003e2e8a003c0130056012400f8007007a002c77a93e5001a3142005c14f07ee007c015801304464f949c8802d0016006c17288c917122ee41ed81c500d500b600380471bf100ae0098007008e180c02080c50056007e0098007008a020401686e500b6015c3cb83a7003d00b60098007008e180c0309425074e20d43e080548027069c01680330096017c0cf806300ca004c0038047044600d403a805080cb00f400340638066012c003805f033e00b411181d51cba00f401a405f805a0312028c0e91bd900d60748e52806700b40628007007a005c1118049006a048c0328401006500d60038047006a03a46fc4035800e088c00584010069012600380470c06191a009c007216e05c4028804b0e4a1b44009404381d2353200ac3431dfa03a40414011825e01ca003c007034e005c5d28015005a29dc1e9803f29161ff443883e926a6018c00a935b071e009c01b801118c500560038b0707d201ea008c02d24ae097436686f71d8e1b4449283a4800f001c1f4805f176d001e0248015000e048c0134007802a010c0628007025e0042021c043041a01f401b8dc6808708340214015802a0834021807d00de371a041c34300de3baa024c059005501061e88048803f1ebc02940138026007a000c0010081020608f801e80bb02bc02e407fa7ba007a03ec0d7003d01ee21d801e80ef02bc046407580021522037c421003d) (q (ReplayFast.packedGroup 2 0x5d40054001802600140038001001207740ea80f100e10016003800100120e5c00282b0800f0024078800703ba003c0088194801f005c00440078012005c0078015025e003c003802700120e440ee8b61214205cc011400780120f6c9e7800f002a07740978b610326444c003800100ce02ec3668db91a2e) (ReplayFast.packedGroup 1 0x180c5000a0024003817503ba00040898173001a048c3c98039001a04bc0048001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30760 : (runProg 6 (evenMask 217) (s30760,get4 s30760 0) p30760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h60 h62 h64 h80 h84 h86 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4758,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5554 u102 102),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2395 45),Z7115,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R u84 Z1018 84),Z4967,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,Z6054,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,(R Z4158 u103 103),Z343,Z343⟩,⟨(R u84 Z1232 84),Z5132,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 Z2038 56),Z6582,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2927 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,(R Z4390 u103 103),Z497,Z497⟩,⟨(R u60 Z1417 60),(R (R Z5426 u22 22) u86 86),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2218 108),Z6833,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3351,Z7708,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z722,(R (R Z4807 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1655 u80 80),(R Z5618 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2467 108),(R (R Z7193 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z3989 u22 22) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1034 84),(R Z4993 u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u108 Z1858 108),(R (R Z6173 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2628,(R (R Z7418 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z369,Z4203,Z369,Z369⟩,⟨Z1321,(R (R Z5208 u22 22) u86 86),Z1321,Z1321⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6735,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7570,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z522,Z4471,Z522,Z522⟩,⟨(R u84 Z1453 84),(R (R Z5454 u22 22) u86 86),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2279 108),Z6860,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3418,Z7744,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4871 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,(R Z5673 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z7270,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z4051,Z244,Z244⟩,⟨Z1151,(R (R Z5058 u22 22) u86 86),Z1151,Z1151⟩,⟨Z1931,(R (R Z6310 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7435 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4316 u22 22) u86 86),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1353,Z5236,Z1353,Z1353⟩,⟨Z2154,(R (R Z6779 u16 16) u80 80),Z2154,Z2154⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7635,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z548,Z4564,Z548,Z548⟩,⟨(R u93 Z1490 93),(R (R (R Z5482 u22 22) u86 86) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3467,(R Z7786 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z954,(R Z4928 u102 102),Z954,Z954⟩,⟨Z1789,(R (R Z5753 u102 102) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z7323,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z308,(R Z4092 u103 103),Z308,Z308⟩,⟨Z1186,(R (R Z5097 u22 22) u86 86),Z1186,Z1186⟩,⟨Z1995,Z6382,Z1995,Z1995⟩,⟨(R u56 Z2841 56),(R (R Z7455 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z465,(R (R (R Z4335 u22 22) u86 86) u102 102),Z465,Z465⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨(R u108 Z2178 108),Z6802,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7674,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z568,(R Z4630 u103 103),Z568,Z568⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5524 u103 103),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u45 Z2333 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3542,Z7843,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4769 u22 22) u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1628 u64 64),Z5566,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2412 109),Z7147,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3874,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1022 84),(R Z4971 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 Z1846 108),Z6078,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2590 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4163,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1251 u86 86) u120 120),Z5143,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2042 56),Z6618,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z502,Z4423,Z502,Z502⟩,⟨Z1425,(R (R (R Z5434 u22 22) u86 86) u102 102),Z1425,Z1425⟩,⟨(R u108 Z2223 108),Z6842,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3370,Z7718,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),(R Z4818 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,(R Z5626 u103 103),Z1659,Z1659⟩,⟨Z2475,(R (R Z7199 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u84 Z187 84),Z3994,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1038 84),(R Z5003 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u108 Z1862 108),Z6190,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2664 84),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z380,(R Z4219 u102 102),Z380,Z380⟩,⟨Z1329,(R (R Z5212 u22 22) u86 86),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z6751,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3009 60),(R Z7596 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z530,Z4496,Z530,Z530⟩,⟨(R u29 Z1469 29),(R (R Z5458 u22 22) u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z6873 u64 64),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3427,Z7754,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4904,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,(R Z5682 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2515 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z262,(R (R Z4064 u22 22) u86 86),Z262,Z262⟩,⟨Z1158,(R Z5064 u102 102),Z1158,Z1158⟩,⟨Z1940,(R (R Z6318 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z7440 u16 16) u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4320 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5241,Z1357,Z1357⟩,⟨(R Z2159 u44 44),(R (R Z6783 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7646,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4590 u102 102) u103 103),Z555,Z555⟩,⟨(R u93 Z1496 93),(R (R Z5494 u22 22) u86 86),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3493,Z7804,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z959 u20 20),Z4932,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,(R Z5796 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R Z7342 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z315,Z4104,Z315,Z315⟩,⟨Z1195,Z5105,Z1195,Z1195⟩,⟨Z2000,Z6434,Z2000,Z2000⟩,⟨(R u56 Z2847 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z475,(R (R Z4342 u22 22) u86 86),Z475,Z475⟩,⟨Z1396,(R Z5286 u103 103),Z1396,Z1396⟩,⟨Z2187,Z6809,Z2187,Z2187⟩,⟨Z3318,(R Z7681 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4655,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1556 29),(R Z5533 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7072 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),(R (R Z4799 u22 22) u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5593,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2435,(R Z7166 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z173 84),Z3878,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1026 84),Z4979,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1850,(R (R Z6110 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z4170,Z354,Z354⟩,⟨(R u93 Z1281 93),(R (R Z5157 u102 102) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2046 56),Z6682,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7501,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z506,(R Z4434 u102 102),Z506,Z506⟩,⟨Z1440,(R (R Z5438 u22 22) u86 86),Z1440,Z1440⟩,⟨Z2235,Z6848,Z2235,Z2235⟩,⟨Z3382,(R Z7726 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4831,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),Z7219,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4018 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1042,Z5014,Z1042,Z1042⟩,⟨Z1871,Z6210,Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z4227,Z386,Z386⟩,⟨Z1343,(R (R Z5216 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z6760,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3042 127),Z7609,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z539,(R Z4519 u102 102),Z539,Z539⟩,⟨(R u29 Z1474 29),(R (R Z5466 u22 22) u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z6880 u64 64),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3454,(R Z7765 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨(R (R Z906 u20 20) u22 22),Z4911,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R Z1761 u102 102),(R Z5718 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2519 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z284,Z4075,Z284,Z284⟩,⟨Z1171,(R (R Z5089 u22 22) u86 86),Z1171,Z1171⟩,⟨Z1946,(R (R Z6338 u16 16) u80 80),Z1946,Z1946⟩,⟨Z2787,(R (R Z7444 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4325 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,(R Z5249 u102 102),Z1363,Z1363⟩,⟨(R u108 Z2165 108),(R (R Z6788 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7659 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z559,(R Z4596 u102 102),Z559,Z559⟩,⟨(R u29 Z1503 29),(R Z5512 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),(R Z6981 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3500,(R Z7811 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z968 84),(R (R Z4955 u22 22) u86 86),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1821,(R Z5823 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R Z7369 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z321,(R (R Z4131 u22 22) u86 86),Z321,Z321⟩,⟨Z1199,Z5110,Z1199,Z1199⟩,⟨Z2030,Z6514,Z2030,Z2030⟩,⟨(R u56 Z2856 56),(R (R Z7465 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z483,(R (R Z4347 u22 22) u86 86),Z483,Z483⟩,⟨Z1408,(R (R Z5418 u22 22) u86 86),Z1408,Z1408⟩,⟨Z2209,Z6819,Z2209,Z2209⟩,⟨Z3323,Z7691,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z600 108),Z4734,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1580 93),Z5537,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R (R Z4803 u22 22) u86 86),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1647,Z5603,Z1647,Z1647⟩,⟨(R (R Z2459 u16 16) u64 64),Z7183,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3976,Z178,Z178⟩,⟨(R u84 Z1030 84),(R Z4983 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,Z6134,Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,(R (R Z4195 u22 22) u86 86),Z360,Z360⟩,⟨(R u93 Z1293 93),(R Z5167 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2074,(R Z6730 u64 64),Z2074,Z2074⟩,⟨(R u62 Z2965 62),Z7536,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z511,Z4444,Z511,Z511⟩,⟨Z1445,(R (R (R Z5446 u22 22) u86 86) u103 103),Z1445,Z1445⟩,⟨(R u108 Z2272 108),(R Z6855 u64 64),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3395,Z7739,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,(R Z4851 u103 103),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z7245,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4024,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),(R Z5030 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1886 45),Z6238,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2726 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,Z4235,Z398,Z398⟩,⟨Z1349,Z5225,Z1349,Z1349⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,⟨(R u60 Z3054 60),(R Z7626 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z544,(R Z4556 u102 102),Z544,Z544⟩,⟨(R u93 Z1485 93),(R (R (R Z5474 u22 22) u86 86) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6927,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3462,Z7773,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z924 84),(R (R Z4922 u22 22) u86 86),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1770,(R Z5726 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4087 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1178,(R (R (R Z5093 u22 22) u86 86) u102 102),Z1178,Z1178⟩,⟨Z1950,Z6350,Z1950,Z1950⟩,⟨(R u56 Z2797 56),(R (R Z7449 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4330 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5261,Z1381,Z1381⟩,⟨(R u108 Z2174 108),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7664,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z563,(R Z4604 u102 102),Z563,Z563⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5516,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2329,(R Z7030 u64 64),Z2329,Z2329⟩,⟨Z3506,Z7833,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R (R Z4959 u22 22) u86 86),Z979,Z979⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z7375,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z4151,Z331,Z331⟩,⟨(R u56 Z1210 56),Z5120,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2034,Z6550,Z2034,Z2034⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4352 u22 22) u86 86),Z489,Z489⟩,⟨Z1412,(R (R (R Z5422 u22 22) u86 86) u102 102),Z1412,Z1412⟩,⟨(R Z2213 u44 44),(R Z6828 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,Z7702,Z3333,Z3333⟩⟩,⟨⟨(R u108 Z611 108),Z4744,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1590 93),Z5545,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4759 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5559 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2397 45),(R Z7117 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1019 84),Z4968,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1839 u44 44),Z6058,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2579 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z347,(R Z4159 u103 103),Z347,Z347⟩,⟨(R u84 Z1233 84),Z5133,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2039,Z6590,Z2039,Z2039⟩,⟨(R u113 Z2933 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z498,Z4394,Z498,Z498⟩,⟨Z1419,(R (R Z5431 u22 22) u86 86),Z1419,Z1419⟩,⟨(R u108 Z2219 108),(R Z6838 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3352,Z7709,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z724,(R (R Z4808 u22 22) u86 86),Z724,Z724⟩,⟨(R Z1656 u80 80),(R Z5619 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2469,(R (R Z7194 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z3990 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1035 84),(R Z4994 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u108 Z1859 108),(R (R Z6174 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7419 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z372,Z4208,Z372,Z372⟩,⟨Z1322,(R (R Z5209 u22 22) u86 86),Z1322,Z1322⟩,⟨(R (R Z2081 u103 103) u120 120),Z6745,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7577 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z524,(R Z4483 u103 103),Z524,Z524⟩,⟨(R u84 Z1456 84),(R (R (R Z5455 u22 22) u86 86) u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2281 108),Z6861,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3420,Z7745,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4876 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z5674 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R Z7282 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z4055,Z247,Z247⟩,⟨Z1152,Z5060,Z1152,Z1152⟩,⟨Z1934,(R (R Z6313 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7436 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4317 u22 22) u86 86),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1354,(R Z5238 u102 102),Z1354,Z1354⟩,⟨Z2156,(R (R Z6780 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7642 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z550,Z4567,Z550,Z550⟩,⟨(R u93 Z1491 93),(R (R (R Z5483 u22 22) u86 86) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6936 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3488,(R Z7790 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z955,(R Z4929 u103 103),Z955,Z955⟩,⟨(R Z1812 u103 103),(R (R Z5789 u102 102) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z7324,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,Z4095,Z309,Z309⟩,⟨Z1187,Z5102,Z1187,Z1187⟩,⟨Z1996,Z6390,Z1996,Z1996⟩,⟨(R u56 Z2843 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z470,(R (R (R Z4336 u22 22) u86 86) u102 102),Z470,Z470⟩,⟨Z1392,(R (R Z5277 u102 102) u103 103),Z1392,Z1392⟩,⟨Z2179,Z6803,Z2179,Z2179⟩,⟨(R u127 Z3300 127),(R Z7677 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z573,(R Z4631 u103 103),Z573,Z573⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3547,(R Z7845 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4772,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5567,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7148,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z166 u20 20),Z3875,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1023 84),Z4972,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1847,Z6082,Z1847,Z1847⟩,⟨(R u49 Z2591 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4164,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5148 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,Z6654,Z2043,Z2043⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7486 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z503,Z4426,Z503,Z503⟩,⟨(R u60 Z1426 60),(R (R (R Z5435 u22 22) u86 86) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2224 108),Z6845,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3372,Z7719,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4821,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2478 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z189,Z3998,Z189,Z189⟩,⟨(R u84 Z1039 84),(R Z5004 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1863,Z6194,Z1863,Z1863⟩,⟨(R u84 Z2670 84),(R (R Z7423 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z382,(R Z4222 u103 103),Z382,Z382⟩,⟨Z1330,(R (R (R Z5213 u22 22) u86 86) u102 102),Z1330,Z1330⟩,⟨(R u45 Z2095 45),Z6755,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3025 u63 63),Z7597,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z531,Z4515,Z531,Z531⟩,⟨(R u29 Z1470 29),(R (R Z5459 u22 22) u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2290 108),Z6875,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3434,(R Z7758 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,(R (R Z4906 u22 22) u86 86),Z883,Z883⟩,⟨Z1753,Z5688,Z1753,Z1753⟩,⟨(R u113 Z2516 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z265,Z4070,Z265,Z265⟩,⟨Z1161,Z5067,Z1161,Z1161⟩,⟨Z1942,(R (R Z6326 u16 16) u80 80),Z1942,Z1942⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R Z7441 u16 16) u80 80),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4321 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,Z5242,Z1358,Z1358⟩,⟨(R Z2160 u44 44),(R (R Z6784 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7651 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z556,(R (R Z4591 u102 102) u103 103),Z556,Z556⟩,⟨(R (R u93 Z1499 93) u125 125),Z5509,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2317 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,Z7805,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z960 u20 20),(R (R Z4952 u22 22) u86 86),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5797 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z7345,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z316,Z4123,Z316,Z316⟩,⟨Z1196,(R Z5106 u102 102),Z1196,Z1196⟩,⟨Z2001,Z6454,Z2001,Z2001⟩,⟨(R u56 Z2850 56),(R (R Z7462 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z476,(R (R Z4343 u22 22) u86 86),Z476,Z476⟩,⟨Z1402,(R Z5287 u103 103),Z1402,Z1402⟩,⟨Z2189,Z6810,Z2189,Z2189⟩,⟨Z3319,(R Z7684 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z593,Z4656,Z593,Z593⟩,⟨(R u29 Z1564 29),(R Z5534 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),(R (R Z4800 u22 22) u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1639,(R Z5599 u102 102),Z1639,Z1639⟩,⟨(R (R Z2456 u44 44) u64 64),Z7168,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z174,Z3879,Z174,Z174⟩,⟨(R u84 Z1027 84),Z4980,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1851,Z6114,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z4171,Z356,Z356⟩,⟨(R u93 Z1286 93),(R Z5158 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2047 56),(R Z6686 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7511 u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z507,(R Z4439 u103 103),Z507,Z507⟩,⟨(R u84 Z1441 84),(R (R Z5443 u22 22) u86 86),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2241,Z6850,Z2241,Z2241⟩,⟨Z3385,Z7733,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4833,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5653,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),(R Z7237 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z218,(R Z4019 u103 103),Z218,Z218⟩,⟨(R u29 Z1056 29),(R (R Z5021 u102 102) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z1873 45),Z6214,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z389,Z4231,Z389,Z389⟩,⟨Z1345,(R (R Z5217 u22 22) u86 86),Z1345,Z1345⟩,⟨(R u109 Z2121 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3043 127),Z7610,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z541,(R Z4523 u103 103),Z541,Z541⟩,⟨(R u29 Z1475 29),(R (R Z5467 u22 22) u86 86),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u108 Z2294 108) u124 124),(R (R Z6886 u16 16) u80 80),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3456,Z7770,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z907 u20 20),(R Z4912 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1762,(R Z5719 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2521 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4079,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1172,(R (R Z5090 u22 22) u86 86),Z1172,Z1172⟩,⟨Z1947,(R (R Z6341 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u56 Z2790 56),(R (R Z7445 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4326 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5253,Z1368,Z1368⟩,⟨(R u108 Z2166 108),(R (R Z6789 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3242 127),Z7661,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z560,(R Z4599 u102 102),Z560,Z560⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5513 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2324 109),Z6987,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3501,Z7813,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z969 84),(R (R Z4956 u22 22) u86 86),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z7371,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z323,(R (R Z4132 u22 22) u86 86),Z323,Z323⟩,⟨Z1200,Z5117,Z1200,Z1200⟩,⟨Z2031,Z6534,Z2031,Z2031⟩,⟨(R u56 Z2859 56),(R (R Z7466 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z484,(R (R Z4349 u22 22) u86 86),Z484,Z484⟩,⟨Z1409,(R (R Z5419 u22 22) u86 86),Z1409,Z1409⟩,⟨(R Z2210 u44 44),Z6820,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,(R Z7696 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4736 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1581 93),(R Z5542 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),(R (R (R Z4804 u22 22) u86 86) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1650,(R Z5609 u103 103),Z1650,Z1650⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7189 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3980,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1031 84),Z4985,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u108 Z1855 108),Z6138,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2615 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,(R (R Z4196 u22 22) u86 86),Z363,Z363⟩,⟨Z1304,Z5172,Z1304,Z1304⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6731,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2992,Z7558,Z2992,Z2992⟩⟩,⟨⟨Z512,Z4447,Z512,Z512⟩,⟨(R u84 Z1447 84),(R (R Z5447 u22 22) u86 86),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2273 108),Z6857,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3397,(R Z7740 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z7249,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4028,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R Z5031 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1894,(R (R Z6302 u16 16) u80 80),Z1894,Z1894⟩,⟨Z2734,(R (R Z7432 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z4236,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1350,(R Z5226 u102 102),Z1350,Z1350⟩,⟨Z2144,Z6771,Z2144,Z2144⟩,⟨(R u60 Z3056 60),(R Z7629 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z545,(R Z4559 u103 103),Z545,Z545⟩,⟨(R u93 Z1486 93),(R (R (R Z5475 u22 22) u86 86) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3463,Z7774,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z934 u86 86),Z4924,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1782,(R Z5727 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4088 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1180,(R (R (R Z5094 u22 22) u86 86) u103 103),Z1180,Z1180⟩,⟨Z1983,Z6358,Z1983,Z1983⟩,⟨(R u127 Z2828 127),(R (R Z7451 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z455,(R (R Z4332 u22 22) u86 86),Z455,Z455⟩,⟨Z1383,Z5262,Z1383,Z1383⟩,⟨(R u108 Z2175 108),Z6793,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7665,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z564,(R Z4623 u103 103),Z564,Z564⟩,⟨(R u93 Z1527 93),Z5521,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3517,Z7834,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z988,(R (R Z4960 u22 22) u86 86),Z988,Z988⟩,⟨Z1830,Z6034,Z1830,Z1830⟩,⟨Z2575,(R Z7387 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z332,Z4152,Z332,Z332⟩,⟨(R u56 Z1211 56),Z5122,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2035,Z6554,Z2035,Z2035⟩,⟨(R u49 Z2895 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z4370,Z491,Z491⟩,⟨Z1413,(R (R (R Z5423 u22 22) u86 86) u103 103),Z1413,Z1413⟩,⟨(R Z2214 u44 44),Z6829,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,(R Z7704 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z612 u80 80),Z4746,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5551 u102 102) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),Z7091,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4760 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R Z5560 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z7120,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z163,Z3868,Z163,Z163⟩,⟨(R u84 Z1020 84),Z4969,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1840 u44 44),Z6062,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2587 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4160 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1235,(R Z5139 u102 102),Z1235,Z1235⟩,⟨(R u56 Z2040 56),Z6609,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2934 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z499,Z4398,Z499,Z499⟩,⟨(R u60 Z1420 60),(R (R Z5432 u22 22) u86 86),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2220 108),Z6839,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3357,Z7710,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3674,Z35,Z35⟩,⟨(R Z745 u16 16),Z4813,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1657 u80 80),(R Z5620 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2472 108),(R (R Z7196 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z185,(R (R Z3991 u22 22) u86 86),Z185,Z185⟩,⟨(R u84 Z1036 84),Z4995,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1860,Z6178,Z1860,Z1860⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7420 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4210,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1323,(R (R Z5210 u22 22) u86 86),Z1323,Z1323⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z6749 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2999,Z7580,Z2999,Z2999⟩⟩,⟨⟨Z525,Z4487,Z525,Z525⟩,⟨(R Z1462 u124 124),(R (R (R Z5456 u22 22) u86 86) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2283 108),(R Z6862 u64 64),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3422,Z7746,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4878 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5675 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z7284,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z249,Z4056,Z249,Z249⟩,⟨Z1154,Z5061,Z1154,Z1154⟩,⟨Z1936,(R (R Z6314 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2751 62),(R (R Z7438 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4318 u22 22) u86 86),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1355,(R Z5239 u103 103),Z1355,Z1355⟩,⟨(R Z2157 u44 44),(R (R Z6781 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7643,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z551,Z4568,Z551,Z551⟩,⟨(R u93 Z1493 93),(R (R Z5488 u22 22) u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3489,(R Z7793 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z957 u20 20),Z4930,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1813 u103 103),(R (R Z5790 u102 102) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z7332,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z310,Z4099,Z310,Z310⟩,⟨Z1190,Z5103,Z1190,Z1190⟩,⟨Z1998,Z6414,Z1998,Z1998⟩,⟨(R u56 Z2844 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z471,(R (R (R Z4338 u22 22) u86 86) u103 103),Z471,Z471⟩,⟨Z1394,(R Z5279 u102 102),Z1394,Z1394⟩,⟨Z2181,(R Z6805 u64 64),Z2181,Z2181⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7678,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z579,(R Z4632 u103 103),Z579,Z579⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7070 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z671,(R Z4775 u102 102),Z671,Z671⟩,⟨(R (R Z1630 u16 16) u64 64),Z5587,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),(R Z7151 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3876,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1024 84),Z4973,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1848,Z6086,Z1848,Z1848⟩,⟨(R u113 Z2602 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4166,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1266 29),(R Z5149 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2044 56),Z6674,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2953 62),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z504,Z4427,Z504,Z504⟩,⟨(R u60 Z1429 60),(R (R Z5436 u22 22) u86 86),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2225 108),Z6846,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3373,Z7723,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z750,(R Z4829 u102 102),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5632,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2485 u80 80),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z4008,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1040 84),Z5006,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u108 Z1864 108),Z6198,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7424 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z383,(R Z4223 u103 103),Z383,Z383⟩,⟨Z1336,(R (R (R Z5214 u22 22) u86 86) u103 103),Z1336,Z1336⟩,⟨Z2107,Z6756,Z2107,Z2107⟩,⟨(R u127 Z3037 127),Z7607,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z533,Z4516,Z533,Z533⟩,⟨(R u29 Z1471 29),(R (R (R Z5464 u22 22) u86 86) u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6877 u64 64),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3451,Z7760,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z904 u20 20) u22 22),Z4907,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R Z1759 u102 102),Z5693,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2517 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4071,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1167,Z5068,Z1167,Z1167⟩,⟨Z1943,(R (R Z6330 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (R Z7442 u16 16) u80 80),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4322 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1359,Z5247,Z1359,Z1359⟩,⟨(R Z2162 u44 44),(R (R Z6785 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7652,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4592 u102 102) u103 103),Z557,Z557⟩,⟨Z1500,Z5510,Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3496,Z7808,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,(R (R Z4953 u22 22) u86 86),Z962,Z962⟩,⟨Z1818,(R Z5802 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z7354,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z317,Z4124,Z317,Z317⟩,⟨Z1197,(R Z5107 u103 103),Z1197,Z1197⟩,⟨Z2002,Z6462,Z2002,Z2002⟩,⟨(R u56 Z2852 56),(R (R Z7463 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z477,(R (R Z4344 u22 22) u86 86),Z477,Z477⟩,⟨Z1406,Z5293,Z1406,Z1406⟩,⟨Z2204,Z6815,Z2204,Z2204⟩,⟨Z3320,Z7688,Z3320,Z3320⟩⟩,⟨⟨Z594,Z4676,Z594,Z594⟩,⟨(R u29 Z1565 29),Z5535,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z714,(R (R Z4801 u22 22) u86 86),Z714,Z714⟩,⟨Z1643,(R Z5600 u103 103),Z1643,Z1643⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7169 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u84 Z175 84),Z3881,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1028 84),Z4981,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u108 Z1852 108),Z6118,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2612 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,(R (R Z4193 u22 22) u86 86),Z357,Z357⟩,⟨(R u93 Z1287 93),(R Z5159 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2049 56),(R (R Z6716 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z2962 60),(R Z7521 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z508,Z4442,Z508,Z508⟩,⟨Z1442,(R (R Z5444 u22 22) u86 86),Z1442,Z1442⟩,⟨(R u108 Z2269 108),Z6853,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3392,Z7735,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4844,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5654 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z7240,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4020 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),(R Z5023 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1880 45),Z6222,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z4232,Z392,Z392⟩,⟨Z1347,Z5222,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6766,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3044 127),(R Z7611 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z542,Z4527,Z542,Z542⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5468 u22 22) u86 86),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2297 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3458,Z7771,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z908 u22 22),(R Z4913 u103 103),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1763 u102 102),(R Z5720 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2522,(R (R Z7301 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u102 102),Z4083,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1173,(R (R Z5091 u22 22) u86 86),Z1173,Z1173⟩,⟨Z1948,(R (R Z6342 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u56 Z2791 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4327 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5259 u102 102),Z1369,Z1369⟩,⟨Z2170,(R (R Z6790 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u127 Z3243 127),Z7662,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z561,(R Z4602 u102 102),Z561,Z561⟩,⟨(R u29 Z1506 29),Z5514,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R Z7015 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3503,(R Z7814 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z970 84),(R (R (R Z4957 u22 22) u86 86) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1824,(R (R Z5970 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z7372,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z4142,Z328,Z328⟩,⟨Z1201,(R Z5118 u102 102),Z1201,Z1201⟩,⟨Z2032,Z6538,Z2032,Z2032⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4350 u22 22) u86 86),Z486,Z486⟩,⟨Z1410,(R (R Z5420 u22 22) u86 86),Z1410,Z1410⟩,⟨(R Z2211 u44 44),Z6821,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3326,Z7697,Z3326,Z3326⟩⟩,⟨⟨(R u108 Z606 108),Z4738,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1582 93),(R Z5543 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7079 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R (R (R Z4805 u22 22) u86 86) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1653 u80 80),Z5610,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7191 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z180,Z3982,Z180,Z180⟩,⟨(R u84 Z1032 84),Z4986,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1856,Z6150,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z4198,Z365,Z365⟩,⟨Z1307,Z5173,Z1307,Z1307⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z6733 u16 16) u80 80),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7563 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z518,Z4451,Z518,Z518⟩,⟨(R u84 Z1450 84),(R (R Z5448 u22 22) u86 86),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2275 108),Z6858,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3399,Z7742,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4859 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5666,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z7257,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4031,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u86 86),Z5037,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6306 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4313 u22 22) u86 86),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1351,(R Z5227 u103 103),Z1351,Z1351⟩,⟨Z2145,Z6774,Z2145,Z2145⟩,⟨(R u60 Z3061 60),Z7633,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z546,(R Z4560 u103 103),Z546,Z546⟩,⟨(R u93 Z1487 93),(R (R (R Z5476 u22 22) u86 86) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3464,(R Z7775 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z4925,Z936,Z936⟩,⟨Z1783,Z5733,Z1783,Z1783⟩,⟨(R u49 Z2528 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4089 u103 103),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1181,(R (R Z5095 u22 22) u86 86),Z1181,Z1181⟩,⟨Z1984,Z6362,Z1984,Z1984⟩,⟨(R u127 Z2831 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z459,(R (R (R Z4333 u22 22) u86 86) u102 102),Z459,Z459⟩,⟨Z1384,Z5263,Z1384,Z1384⟩,⟨(R u108 Z2176 108),Z6797,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7666 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z565,(R Z4627 u103 103),Z565,Z565⟩,⟨(R u93 Z1529 93),Z5522,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z7060,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3524,(R Z7836 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z146,Z3860,Z146,Z146⟩,⟨(R u84 Z1016 84),(R (R Z4961 u22 22) u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1831,(R (R Z6042 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R Z7391 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z334,(R Z4155 u102 102),Z334,Z334⟩,⟨(R u56 Z1221 56),(R Z5129 u102 102),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2036 56),(R Z6566 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u49 Z2913 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z492,Z4374,Z492,Z492⟩,⟨Z1414,(R (R Z5424 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2215,Z6830,Z2215,Z2215⟩,⟨Z3337,Z7706,Z3337,Z3337⟩⟩,⟨⟨Z618,(R (R Z4753 u22 22) u86 86),Z618,Z618⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5552 u102 102),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2386 45),(R Z7106 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4763,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1627 u16 16),(R Z5561 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7144 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z164 u20 20),Z3873,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1021 84),(R Z4970 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1845,Z6070,Z1845,Z1845⟩,⟨(R u49 Z2588 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4162,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1244 84),(R Z5140 u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2041,Z6610,Z2041,Z2041⟩,⟨(R Z2942 u125 125),(R (R Z7484 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z501,Z4402,Z501,Z501⟩,⟨(R u60 Z1423 60),(R (R Z5433 u22 22) u86 86),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2222 108),Z6840,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3359,(R Z7711 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4816,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1658 u80 80),(R Z5625 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2473 108),(R (R Z7197 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z3992 u22 22) u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1037 84),Z4997,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u108 Z1861 108),Z6182,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7421 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4211,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1327,(R (R Z5211 u22 22) u86 86),Z1327,Z1327⟩,⟨Z2083,Z6750,Z2083,Z2083⟩,⟨(R u60 Z3003 60),Z7589,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z529,Z4492,Z529,Z529⟩,⟨(R u29 Z1468 29),(R (R Z5457 u22 22) u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2286 108),Z6869,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3424,(R Z7747 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4884,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R Z5680 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2514 113),(R Z7286 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z256,(R (R Z4062 u22 22) u86 86),Z256,Z256⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨Z1937,(R (R Z6317 u16 16) u80 80),Z1937,Z1937⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7439 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z406,(R (R Z4319 u22 22) u86 86),Z406,Z406⟩,⟨Z1356,Z5240,Z1356,Z1356⟩,⟨(R Z2158 u44 44),(R (R Z6782 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7644,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z554,Z4572,Z554,Z554⟩,⟨(R u93 Z1494 93),(R (R Z5489 u22 22) u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3491,Z7803,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z958 u20 20),Z4931,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1814 u103 103),(R (R Z5791 u102 102) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z7335,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z4103,Z314,Z314⟩,⟨Z1193,Z5104,Z1193,Z1193⟩,⟨Z1999,Z6430,Z1999,Z1999⟩,⟨(R u56 Z2846 56),(R (R Z7459 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z472,(R (R (R Z4340 u22 22) u86 86) u103 103),Z472,Z472⟩,⟨Z1395,(R Z5285 u103 103),Z1395,Z1395⟩,⟨Z2182,Z6807,Z2182,Z2182⟩,⟨Z3317,Z7679,Z3317,Z3317⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4651,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1555 29),Z5532,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),Z4779,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5589 u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7162 u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z172,Z3877,Z172,Z172⟩,⟨(R u84 Z1025 84),Z4974,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1849 108),Z6090,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,⟨Z1278,Z5150,Z1278,Z1278⟩,⟨Z2045,Z6678,Z2045,Z2045⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z505,(R Z4433 u102 102),Z505,Z505⟩,⟨(R u60 Z1432 60),(R (R Z5437 u22 22) u86 86),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2231,(R Z6847 u64 64),Z2231,Z2231⟩,⟨Z3375,Z7724,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,(R Z4830 u103 103),Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5633,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z7210,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4015 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1041 84),Z5007,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1867,Z6202,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z385,(R Z4224 u103 103),Z385,Z385⟩,⟨Z1341,(R (R Z5215 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z6759,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3038 127),Z7608,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z536,(R Z4517 u102 102),Z536,Z536⟩,⟨(R u29 Z1473 29),(R (R (R Z5465 u22 22) u86 86) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u108 Z2292 108) u124 124),Z6878,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3452,(R Z7762 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z87,Z87⟩,⟨(R (R Z905 u20 20) u22 22),Z4909,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R Z1760 u102 102),(R (R Z5717 u102 102) u103 103),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2518 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z275,Z4073,Z275,Z275⟩,⟨Z1170,(R (R Z5088 u22 22) u86 86),Z1170,Z1170⟩,⟨Z1945,(R (R Z6334 u16 16) u80 80),Z1945,Z1945⟩,⟨(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4324 u22 22) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨(R u108 Z2164 108),(R (R Z6787 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7654,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z558,(R Z4595 u102 102),Z558,Z558⟩,⟨(R u29 Z1501 29),Z5511,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3498,Z7809,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z967 84),(R (R Z4954 u22 22) u86 86),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1819,(R Z5818 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z7362,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,(R (R Z4130 u22 22) u86 86),Z320,Z320⟩,⟨Z1198,Z5109,Z1198,Z1198⟩,⟨Z2003,Z6474,Z2003,Z2003⟩,⟨(R u56 Z2853 56),(R (R Z7464 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z478,(R (R Z4346 u22 22) u86 86),Z478,Z478⟩,⟨Z1407,Z5298,Z1407,Z1407⟩,⟨Z2207,(R Z6817 u64 64),Z2207,Z2207⟩,⟨Z3321,Z7689,Z3321,Z3321⟩⟩,⟨⟨(R u108 Z595 108),Z4733,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1567 29),Z5536,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z715,(R (R Z4802 u22 22) u86 86),Z715,Z715⟩,⟨Z1645,Z5601,Z1645,Z1645⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7180,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3973,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1029 84),(R Z4982 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u108 Z1853 108),Z6130,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2613 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,(R (R Z4194 u22 22) u86 86),Z359,Z359⟩,⟨(R u93 Z1292 93),(R Z5166 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2050 56),Z6726,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 Z2964 62),(R Z7530 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z509,Z4443,Z509,Z509⟩,⟨(R u84 Z1444 84),(R (R (R Z5445 u22 22) u86 86) u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2270 108),Z6854,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3393,Z7738,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R Z4850 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z7243,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4023,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1065 u22 22),(R Z5029 u103 103),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u45 Z1885 45),(R (R Z6234 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2720 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z4234,Z395,Z395⟩,⟨Z1348,Z5224,Z1348,Z1348⟩,⟨Z2133,Z6768,Z2133,Z2133⟩,⟨(R Z3049 u124 124),Z7624,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z543,(R Z4555 u102 102),Z543,Z543⟩,⟨(R u93 Z1484 93),(R (R (R (R Z5473 u22 22) u86 86) u102 102) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6907,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3460,Z7772,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z923 84),Z4916,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,(R Z5725 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4084,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1177,(R (R Z5092 u22 22) u86 86),Z1177,Z1177⟩,⟨Z1949,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1949,Z1949⟩,⟨(R u56 Z2794 56),(R (R Z7448 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4329 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R Z5260 u103 103),Z1380,Z1380⟩,⟨(R u108 Z2173 108),(R (R Z6791 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3245 127),Z7663,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z562,(R Z4603 u102 102),Z562,Z562⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5515,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7026 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3505,(R Z7816 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z971 84),(R (R (R Z4958 u22 22) u86 86) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1825,Z6010,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z7374,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,Z4148,Z329,Z329⟩,⟨Z1209,(R Z5119 u103 103),Z1209,Z1209⟩,⟨(R u56 Z2033 56),Z6546,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z488,(R (R Z4351 u22 22) u86 86),Z488,Z488⟩,⟨Z1411,(R (R Z5421 u22 22) u86 86),Z1411,Z1411⟩,⟨(R Z2212 u44 44),Z6823,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,Z7699,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z607 108),(R Z4743 u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5544,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2382,(R (R Z7080 u16 16) u80 80),Z2382,Z2382⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),(R (R Z4806 u22 22) u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1654,(R (R Z5617 u102 102) u103 103),Z1654,Z1654⟩,⟨(R u108 Z2466 108),(R (R Z7192 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3984,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1033 84),Z4991,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1857,Z6154,Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z4202,Z366,Z366⟩,⟨Z1317,Z5178,Z1317,Z1317⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6734,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7567,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z519,Z4452,Z519,Z519⟩,⟨Z1451,(R (R Z5449 u22 22) u86 86),Z1451,Z1451⟩,⟨(R u108 Z2277 108),Z6859,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3417,Z7743,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4868 u102 102) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,(R (R Z5672 u102 102) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z7267,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5042,Z1148,Z1148⟩,⟨Z1930,(R (R Z6309 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u62 Z2742 62),(R (R Z7434 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z402,(R (R Z4314 u22 22) u86 86),Z402,Z402⟩,⟨Z1352,Z5230,Z1352,Z1352⟩,⟨Z2153,(R Z6778 u64 64),Z2153,Z2153⟩,⟨(R u60 Z3067 60),Z7634,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z547,Z4563,Z547,Z547⟩,⟨(R u93 Z1489 93),(R (R (R Z5481 u22 22) u86 86) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R (R Z6934 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3465,Z7782,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z953,Z4926,Z953,Z953⟩,⟨Z1788,Z5738,Z1788,Z1788⟩,⟨(R u49 Z2529 49),Z7309,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,(R Z4091 u103 103),Z300,Z300⟩,⟨Z1184,(R (R Z5096 u22 22) u86 86),Z1184,Z1184⟩,⟨Z1990,Z6366,Z1990,Z1990⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7453 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z460,(R (R (R Z4334 u22 22) u86 86) u102 102),Z460,Z460⟩,⟨Z1385,Z5271,Z1385,Z1385⟩,⟨(R u108 Z2177 108),Z6801,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7673,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z567,(R Z4628 u103 103),Z567,Z567⟩,⟨(R u93 Z1532 93),(R Z5523 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7064,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3536,(R Z7839 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z150,Z3861,Z150,Z150⟩,⟨(R u84 Z1017 84),Z4966,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,⟨(R u49 Z2577 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z340,(R Z4156 u102 102),Z340,Z340⟩,⟨(R (R Z1222 u20 20) u22 22),(R Z5130 u103 103),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z2037,Z6570,Z2037,Z2037⟩,⟨(R u113 Z2921 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,Z4378,Z496,Z496⟩,⟨Z1416,(R (R Z5425 u22 22) u86 86),Z1416,Z1416⟩,⟨(R u108 Z2217 108),Z6831,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3339,Z7707,Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4755,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R Z5553 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z7113,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30760 ok30760)
