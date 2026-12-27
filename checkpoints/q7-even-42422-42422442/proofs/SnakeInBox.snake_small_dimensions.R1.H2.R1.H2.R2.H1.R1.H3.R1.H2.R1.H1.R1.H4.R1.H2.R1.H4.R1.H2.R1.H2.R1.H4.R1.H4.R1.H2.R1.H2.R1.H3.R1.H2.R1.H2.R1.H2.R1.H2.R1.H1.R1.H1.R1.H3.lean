import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s40634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358995) (lf 1044925280483213348) (lf 57349)) (node (lf 127005338443943) (lf 954862087988478004) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559217) (lf 7379508371979579588652) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 17181925552) (lf 1990887) (lf 1990887))) (node (node (lf 1122313) (lf 3227973) (lf 1062963873080770640) (lf 1122313)) (node (lf 130303739125925) (lf 900806791724777488) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 7379562419573154644020) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425576) (lf 76974940848136) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95668115988618) (lf 3187075) (lf 140753461887046) (lf 95668115988618)) (node (lf 29140480991253) (lf 954875276826345488) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223377) (lf 9298167937122211463254) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187077582258228) (lf 936845488912203788) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220745) (lf 864777994370547742) (lf 1220745) (lf 1220745)) (node (lf 516139) (lf 9298059819944828796958) (lf 516139) (lf 516139)) (node (lf 680011) (lf 16845537300) (lf 680011) (lf 680011)) (node (lf 140754200461544) (lf 135249460641806) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 1335435) (lf 3440927) (lf 1153055656032239652) (lf 1335435)) (node (lf 57728185999399) (lf 1008906383028650038) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412128261) (lf 9298023798844391161900) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 16845930564) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3359055) (lf 134156391940212) (lf 1138699)) (node (lf 1433647) (lf 1116985074618007568) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 9298167918430513791028) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 7674593206973476683784) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 98966985793588) (lf 17181769832) (lf 14161191059)) (node (lf 134702322458773) (lf 7379454321087469649950) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034097868) (lf 1044920334828765192) (lf 15034097868) (lf 15034097868)) (node (lf 139104664461493) (lf 1071971069919363084) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 878297596123529256) (lf 10671546511) (lf 10671546511)) (node (lf 2056363) (lf 6641602578033813061672) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 140754333909014) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131228) (lf 108861583835156) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 792726454291169416) (lf 1008913531800387648) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630279) (lf 9150395804158429397038) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130533262801600592) (lf 7986815079) (lf 7986815079))) (node (node (lf 3020038157) (lf 3539291) (lf 16509747256) (lf 3020038157)) (node (lf 105015105872015) (lf 954858784151683088) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 7527172407557188288576) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 7674728314962298044424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295408773) (lf 105564055535632) (lf 14295408773) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 6641611579735509680158) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 936833944040112140) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 82472901722126) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351843) (lf 810742501865848876) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 7379508369780556333096) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1130511269750145062) (lf 16980353237) (lf 16980353237)) (node (lf 141304157438144) (lf 11812388886) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 114361021104184) (lf 2617368583)) (node (lf 15771984011) (lf 1008922875703066708) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 9298023799943902789678) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 2097403) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973579) (lf 3285391) (lf 1153035866970128452) (lf 1140973579)) (node (lf 105564995961004) (lf 954863182198259728) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436432455) (lf 9150548936441364922432) (lf 5436432455) (lf 5436432455)) (node (lf 16443662547) (lf 639588116658765836) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546503) (lf 136350381572112) (lf 10671546503) (lf 10671546503)) (node (lf 31339772813353) (lf 9297969747952281223198) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 882790748645785614) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 140749300678670) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6641602578041397330052) (lf 864786796906020910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575607) (lf 8265060171711282511912) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 108863463579718) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 134150485868566) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 108862657576996) (lf 548871)) (node (lf 127005875364007) (lf 1008905283517022260) (lf 127005875364007) (lf 127005875364007)) (node (lf 1597507) (lf 9297969755648862617644) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 127553751547960) (lf 1925315) (lf 1925315))) (node (node (lf 40134926016521) (lf 3162439) (lf 140751448440912) (lf 40134926016521)) (node (lf 130304007577765) (lf 1008893184392282128) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020815994978472) (lf 9076437670186895654920) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 44531361898509) (lf 3416479) (lf 134154378182736) (lf 44531361898509)) (node (lf 64325255864341) (lf 1008922871206674448) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 698136016694919176) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320661) (lf 130853696012300) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269899) (lf 954852741804097566) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 9150503881753393463326) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 140754333892628) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 82473304375316) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 11812519974) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1135007172595253302) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 8265060173910305767468) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1130538759554515012) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3375445) (lf 140753998577782) (lf 9597722763)) (node (lf 1360112928808026126) (lf 819749693805658128) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 59928820162629) (lf 7896071254737473241142) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1153012773199069192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 92369915805712) (lf 135256305746036) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 9297915704756752678942) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5839167571) (lf 1130538755527983112) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513076) (lf 127552744914956) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14966579343) (lf 918826688060915747) (lf 14966579343) (lf 14966579343)) (node (lf 4362575925) (lf 8264916056523206393896) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 90170355810340) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 15973122068) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 8560226090190170095654) (lf 10000375941)) (node (lf 1044931881915957384) (lf 1135014321366990912) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 127008023060679) (lf 7527091332868290822190) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 1130538760359821392) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167751181) (lf 3440993) (lf 140753058463800) (lf 5167751181)) (node (lf 7010555477762724118670) (lf 1135002771930857488) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960662733) (lf 9150485886046581620800) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315726417) (lf 114358336749576) (lf 7315726417) (lf 7315726417))) (node (node (lf 30238650327059) (lf 109964249595920) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 7822203200455068467230) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 1130531059214909452) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775440087) (lf 792724803412082702) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 1135012671898681516) (lf 7527091329569755938856) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321375) (lf 1044926383417786406) (lf 15101321375) (lf 15101321375)) (node (lf 3187075) (lf 10066788374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 15973351480) (lf 4765048839)) (node (lf 59926403964965) (lf 1117010366271782998) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 8265060175009817395246) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032745) (lf 1130538761970434152) (lf 8121032745) (lf 8121032745))) (node (node (lf 2080514063) (lf 3482023) (lf 17181474884) (lf 2080514063)) (node (lf 3691421747) (lf 1135007169977434128) (lf 3691421747) (lf 3691421747)) (node (lf 183623811153990) (lf 9298276011418640646208) (lf 183623811153990) (lf 183623811153990)) (node (lf 16309182643) (lf 792716007184711692) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 138549404860432) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 8264961087021922041886) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 1130531059349127182) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264583272) (lf 140747018272782) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 9298113868637915480104) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 1441947) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 1153055655092715542) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 129753378816036) (lf 1204357)) (node (lf 8486285992611741450374) (lf 864791194952532022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 9150404810258172526636) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 16846274616) (lf 1597603) (lf 1597603))) (node (node (lf 9740205152083120300038) (lf 3293511) (lf 16376004724) (lf 9740205152083120300038)) (node (lf 130304812884133) (lf 783718697226534928) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 8265042163909842763828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 6125057697579801018376) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 1153049061915164752) (lf 10035389073414974177288)) (node (lf 93091568025198314593337364) (lf 1117015860944044048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 96767426232328) (lf 6510223433) (lf 6510223433)) (node (lf 134706483601589) (lf 9395699724) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 156136825651212) (lf 1008893184392585246) (lf 156136825651212) (lf 156136825651212)) (node (lf 1564851) (lf 9150539910550412492830) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1130511268676403222) (lf 1827019) (lf 1827019)) (node (lf 14020088509751603462204) (lf 1153011674492731412) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 140749300875302) (lf 2483101701)) (node (lf 128104447402149) (lf 918841539252813888) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 8265105209906579554348) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1130533262130511942) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3359063) (lf 13959299128) (lf 13624270987)) (node (lf 105015240155303) (lf 963864884028997648) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 7896107283534492270646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1044931879700856840) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3556941829) (lf 94562496643088) (lf 140753864867956) (lf 3556941829)) (node (lf 31339772796967) (lf 7084324430306089467934) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 698139315498287116) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040562678857908) (lf 17181016076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075615) (lf 954870334661230632) (lf 15101075615) (lf 15101075615)) (node (lf 4094074925) (lf 7084333443002902364200) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 1044925283906158628) (lf 761941) (lf 761941)) (node (lf 3129406) (lf 1153055654958497812) (lf 3129406) (lf 3129406)))) (node (node (node (lf 13221666949) (lf 3522863) (lf 15973269542) (lf 13221666949)) (node (lf 3154468875) (lf 1008916280780783688) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575462789314) (lf 9150404811357684154414) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 16846225512) (lf 15638257863) (lf 15638257863))) (node (node (lf 94567463469188) (lf 3539297) (lf 17181818936) (lf 94567463469188)) (node (lf 8781505959783715618958) (lf 954862082686615568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (node (lf 24696946768) (lf 9076734907762302648328) (lf 24696946768) (lf 24696946768))) (node (node (lf 47832447049751) (lf 116559171977232) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 9297942726354516951070) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 1130538755796418572) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805189939383) (lf 9076545759876487626766) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 7527136365566029725736) (lf 4362592287) (lf 4362592287)) (node (lf 193520556802128) (lf 138004682555430) (lf 193520556802128) (lf 193520556802128)) (node (lf 3293443) (lf 8560172038198548529174) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13154779204) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 1135030264486920288) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101532530700077023300) (lf 8265105211006091182126) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835915977) (lf 1130537662727225452) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 25840603750407) (lf 3309941) (lf 8707800060372300988486) (lf 25840603750407)) (node (lf 12282388627) (lf 963875879145439248) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 9298167929425630068808) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 792723703766220812) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145171) (lf 878294296917508126) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524816023593) (lf 7527136360068471586846) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116066455) (lf 1130538755930636302) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 108861181181966) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724199943) (lf 1008901980485607470) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 6641611587432091074604) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 138004548419692) (lf 942147) (lf 942147)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 17181212708) (lf 1204359)) (node (lf 31338833174565) (lf 954863187500105782) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 17181925432) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520453) (lf 3375437) (lf 140753059053672) (lf 11342520453)) (node (lf 8707655931444491223180) (lf 900812289282998288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 630859) (lf 9298077846437966217268) (lf 630859) (lf 630859)) (node (lf 8389501035) (lf 1153011673687425032) (lf 8389501035) (lf 8389501035))) (node (node (lf 1204243) (lf 3441023) (lf 1153056758496673872) (lf 1204243)) (node (lf 134702322573461) (lf 6420223629252828135454) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1130512367248523272) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205973) (lf 7674737324360576057356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 157232243326990) (lf 1135014319085289502) (lf 157232243326990) (lf 157232243326990)) (node (lf 1466539) (lf 9298122870339612098590) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1130531059885998102) (lf 2056403) (lf 2056403)) (node (lf 141304224653533) (lf 11812372500) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 1062940778772758566) (lf 4630618117)) (node (lf 97318121808009) (lf 963877535526600768) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 7084360467899201519662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 140754334302278) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957195) (lf 3391835) (lf 15570108472) (lf 1140957195)) (node (lf 131404458762415) (lf 810743593928343568) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323595) (lf 8265096208204882935862) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930401964) (lf 936823494652919816) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12147925139) (lf 98966985670672) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 138000521592844) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 81373390077966) (lf 8121147447) (lf 8121147447))) (node (node (lf 303139) (lf 1135014319756378152) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 9150368779262130241576) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 96768164585510) (lf 15101305045) (lf 15101305045)) (node (lf 141304224555201) (lf 7305658333195195957270) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1153051258119880742) (lf 1543577607)) (node (lf 11611234443) (lf 1008918477656555596) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 7822284274044454305838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 2056430) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3178857) (lf 108864805060676) (lf 918828891447050372)) (node (lf 106114751783081) (lf 1135006070465789968) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707800064226900869260) (lf 8265096213702441074752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 17180983304) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044239291965446) (lf 123151745048592) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107986125593821334) (lf 7822230222052832739358) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1098999269653250196) (lf 747682759824424974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150697582724241866934) (lf 11812323342) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99517145063557) (lf 1135001675037114412) (lf 99517145063557) (lf 99517145063557)) (node (lf 516151) (lf 8265042157312772997160) (lf 516151) (lf 516151)) (node (lf 141302345490641) (lf 140754334040102) (lf 141302345490641) (lf 141302345490641)) (node (lf 3416479) (lf 1153035863883120662) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 130855172702278) (lf 11208417415)) (node (lf 97318390292645) (lf 783713199668314128) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 7084369478396991160372) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 140753864188020) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938911367) (lf 3342711) (lf 15973531718) (lf 96217938911367)) (node (lf 1482805) (lf 918844280247222288) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 9298167931624653324364) (lf 6510223433) (lf 6510223433)) (node (lf 66528305913909) (lf 747674507715854348) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7896026205551422750854) (lf 878297595452440606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511308769138242388008) (lf 9150449838557864919070) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1108003719927611542) (lf 1130493676355878932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284712) (lf 1153035863346249742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88859811084653856798556166) (lf 864790088797028387) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028280) (lf 8264925065921484406828) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 138005085290612) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 1044931881579905060) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 1062939679261130788) (lf 155653)) (node (lf 100616656707719) (lf 954870335466537012) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559293) (lf 7527082324569524437036) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 138001997414456) (lf 1892547) (lf 1892547))) (node (node (lf 22541129293831) (lf 3260741) (lf 130855843790928) (lf 22541129293831)) (node (lf 130303739125901) (lf 918821190502694928) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 7527136372163099492404) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 1152998479547695112) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95668115988614) (lf 3219847) (lf 127557308317776) (lf 95668115988614)) (node (lf 64324987412501) (lf 1008918473160097808) (lf 64324987412501) (lf 64324987412501)) (node (lf 663569) (lf 9298276029010826690656) (lf 663569) (lf 663569)) (node (lf 112434528969722038816768052) (lf 11812306956) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10067542152) (lf 878307491057238046) (lf 10067542152) (lf 10067542152)) (node (lf 417835) (lf 7822338308443889827870) (lf 417835) (lf 417835)) (node (lf 190221686292554) (lf 1130537656821645332) (lf 190221686292554) (lf 190221686292554)) (node (lf 2072827) (lf 17181032462) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3473695) (lf 96768163774502) (lf 1597579)) (node (lf 57727112241161) (lf 1008913531129298998) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1130531062973005892) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3408207) (lf 135255903567990) (lf 1006739467)) (node (lf 25841409253391) (lf 1134999473395925008) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 9298276004821570879540) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 91268592222216) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 116561319460899) (lf 15973843052) (lf 12013723795)) (node (lf 846776247694688404) (lf 7527028273677414498334) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15034097864) (lf 1130531058946473992) (lf 15034097864) (lf 15034097864)) (node (lf 139104664330421) (lf 9002947933666353479692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095703) (lf 810740302842593320) (lf 12819095703) (lf 12819095703)) (node (lf 2056347) (lf 6715389554328785485864) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 114359142055956) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 108862791794726) (lf 10000343173)) (node (lf 1044931881915957412) (lf 1116998271643877440) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5839069255) (lf 9297969756748374245422) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 130855843618896) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167521805) (lf 3318163) (lf 2097208) (lf 5167521805)) (node (lf 131404458746023) (lf 963865983540641808) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 7822320312737077985344) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040935598) (lf 107761266884616) (lf 16040935598) (lf 16040935598))) (node (node (lf 14295670933) (lf 105557613084688) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855654) (lf 6715398556030482104350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 1130517865075179532) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 113038991888536552793096246) (lf 1071939184215900174) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1368227) (lf 819749701120606252) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 8264952085320225423400) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1130512369261789222) (lf 16980353229) (lf 16980353229)) (node (lf 141303889002688) (lf 130853696094230) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 4764852231) (lf 3326265) (lf 1441848) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 1008922877850550356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 8265042160611307880494) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204103) (lf 3375473) (lf 127556503011396) (lf 17043571204103)) (node (lf 105564995961000) (lf 963870381587218448) (lf 105564995961000) (lf 105564995961000)) (node (lf 5436432399) (lf 9298122889031309770816) (lf 5436432399) (lf 5436432399)) (node (lf 16443662515) (lf 1152999579327774732) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 136347495456784) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136309) (lf 7084369466302363254814) (lf 66524279136309) (lf 66524279136309)) (node (lf 1540295949585891398) (lf 1130511268139532302) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 66528440393785) (lf 936826793187803150) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8412526040113757855906) (lf 878307492130979886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 9150503887250951602216) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 138001998282822) (lf 17248821457) (lf 17248821457)) (node (lf 3383707) (lf 135249997512726) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 1071965573971755044) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 1008913530995081268) (lf 127005338427527) (lf 127005338427527)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 138004279394360) (lf 1925283) (lf 1925283))) (node (node (lf 9740061023700435124228) (lf 3211591) (lf 15570698344) (lf 9740061023700435124228)) (node (lf 103915728511117) (lf 1116979577059786768) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 9150449850652492824628) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742795) (lf 1152999579059339272) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361898505) (lf 3441021) (lf 135253889826896) (lf 44531361898505)) (node (lf 64324987297813) (lf 1117009263874179088) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 738675560167014408) (lf 6510223437) (lf 6510223437)) (node (lf 136905641320629) (lf 1098975075497836556) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 156134677839884) (lf 954870333990141982) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548459) (lf 9298077834343338311710) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 738675561106538518) (lf 2056413) (lf 2056413)) (node (lf 1711436585663037500) (lf 738671706507608084) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1044931881714122790) (lf 1089541)) (node (lf 57728185999369) (lf 900825489529700416) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 9150503889449974857772) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 13288824902) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3391829) (lf 936856480001851448) (lf 11476770955)) (node (lf 1360121175480811534) (lf 864785690750451728) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 44535388872717) (lf 8265006136212335362102) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 96766150508552) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 107213658325008) (lf 17181868148) (lf 1220629)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 140747891343368) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618382004) (lf 129751768203276) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140077751713934) (lf 918826693899681832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 9150359772062875484200) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 137999715598372) (lf 794717) (lf 794717)) (node (lf 3129462) (lf 134150351650836) (lf 3129462) (lf 3129462)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 1153035864956862502) (lf 11074117765)) (node (lf 1044931881915941000) (lf 918844288233209928) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 118210990497927) (lf 7822239238048180518958) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 140751448268880) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 130857722282040) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 819754091852234768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 9298059838636526469184) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317388120144) (lf 8560226073697495678984) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 47830836371475) (lf 112155286593552) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418983) (lf 7895990176750040891422) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 1130533258238197772) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775440055) (lf 747675607227482126) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 29140078370853) (lf 918828892922937388) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 8264961092519480180776) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1130531060959739942) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 1044917583901818902) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 134152230699064) (lf 9597689991)) (node (lf 59926403964941) (lf 1135024764781297750) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 9150503890549486485550) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 140753058881640) (lf 7047028777) (lf 7047028777))) (node (node (lf 3154255887) (lf 3539313) (lf 1153051260133146692) (lf 3154255887)) (node (lf 12282405043) (lf 900825483422728208) (lf 12282405043) (lf 12282405043)) (node (lf 1504246260973486094) (lf 9298113886230101524552) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9224480056519836713138) (lf 82472767504396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 138546787147792) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542185) (lf 9150404802561591132190) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 1130533258372415502) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872496543863466164280) (lf 7674728318260832927758) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1368103) (lf 963865983540641827) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 8265105207707556298792) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 2056368) (lf 827427) (lf 827427)) (node (lf 3293449) (lf 792724804888477732) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 15973253156) (lf 1335429)) (node (lf 8486322021408760414342) (lf 878307492667850806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 9297978762848117375020) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 138005084799032) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152083120300036) (lf 3342663) (lf 16510222454) (lf 9740205152083120300036)) (node (lf 130303739076749) (lf 810740295393411088) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 9298059832039456702516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 792723703497785352) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250851340) (lf 3359103) (lf 1153051260938453072) (lf 1225023080250851340)) (node (lf 93091568025196665124454420) (lf 1135030259721961488) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750363153) (lf 138000521560072) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028069) (lf 130851279405068) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1279072875734794252) (lf 1008913529518686238) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564843) (lf 9298113863140357341214) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 1130512368188047382) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 747678905762365460) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 936839987327336486) (lf 4630585349)) (node (lf 97318121824393) (lf 954868685058244672) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 9150593961442522431532) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 130855172530246) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 3424599) (lf 1044949469739221048) (lf 13624500363)) (node (lf 97318524477583) (lf 1008900880973791248) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 9150485880549023481910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598604) (lf 130853695979528) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5704425477) (lf 107213926793232) (lf 1153056760912593012) (lf 5704425477)) (node (lf 31339772796951) (lf 7379472335485979164702) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 1130484879725854732) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1153049057351761932) (lf 2023543) (lf 2023543))) (node (node (lf 1843393) (lf 1008898686447255592) (lf 1843393) (lf 1843393)) (node (lf 499765) (lf 7379481348182792060968) (lf 499765) (lf 499765)) (node (lf 8389369933) (lf 1130537657895387172) (lf 8389369933) (lf 8389369933)) (node (lf 25636552766) (lf 90170020102166) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 135251071254566) (lf 13221798021)) (node (lf 7181033515) (lf 1117002671837872200) (lf 7181033515) (lf 7181033515)) (node (lf 963880284776317062) (lf 9297978763947629002798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 15838961772) (lf 15638257831) (lf 15638257831))) (node (node (lf 112159649513604) (lf 3162467) (lf 140753863868472) (lf 112159649513604)) (node (lf 8781505959233624260750) (lf 963869282075574288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 9150503900445091135552) (lf 130306960629901) (lf 130306960629901)) (node (lf 24696914000) (lf 1153035862943596552) (lf 24696914000) (lf 24696914000))) (node (node (lf 10256632915856606773254) (lf 116553870237712) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855784546461073558) (lf 6715425577628246376478) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1098999269653364884) (lf 140747891376140) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1117028513516142806) (lf 1153012773601722382) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 99517413531813) (lf 1008900885470511148) (lf 99517413531813) (lf 99517413531813)) (node (lf 532543) (lf 8265006128515753967656) (lf 532543) (lf 532543)) (node (lf 23623114844) (lf 1130537658029604902) (lf 23623114844) (lf 23623114844)) (node (lf 3318163) (lf 1071964473520586774) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 130855038484548) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 1135043456478969976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12101532530700077023240) (lf 9150548926545760272430) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835915945) (lf 138005220016246) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3154370575) (lf 3342709) (lf 1071971073811677254) (lf 3154370575)) (node (lf 16308953267) (lf 1008911876090232848) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 8265096220299510841420) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415221) (lf 8707601870102859120652) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488007) (lf 774708756708950046) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511056563710617616424) (lf 7822284265248361283614) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1108007568553951430) (lf 140747891392526) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956300009) (lf 114358739402766) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 56628540203047) (lf 1008913530592428078) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 6715398563727063498796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 15973351579) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 96768029556772) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1153049058962374692) (lf 1335431)) (node (lf 22542605918217) (lf 954870335600754742) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 7896071249239915102252) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130512371275055172) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3391821) (lf 130857722839148) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 918826688060915728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181279307) (lf 8265096207105371308084) (lf 7181279307) (lf 7181279307)) (node (lf 7315693613) (lf 792724803009429512) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 3473791) (lf 15973810280) (lf 1543675923)) (node (lf 103915996881045) (lf 6641584558137745408030) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 936833943771676680) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641205941) (lf 108861046964236) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 157234323775510) (lf 774711505823563816) (lf 157234323775510) (lf 157234323775510)) (node (lf 1466523) (lf 9150593953745941037086) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 138004682424342) (lf 1728667) (lf 1728667)) (node (lf 141304224653501) (lf 140749300727828) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 140748628885542) (lf 2483200005)) (node (lf 128104984289445) (lf 1008911876090232867) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 7822230230848925761582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 13959913552) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020005387) (lf 3440987) (lf 15838576696) (lf 3020005387)) (node (lf 131403519221903) (lf 819750793317302288) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 8265105215404137693238) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 9127264264) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295408787) (lf 98960543219728) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 85221546852364) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440148023) (lf 6124994650483552600078) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 319523) (lf 783720896249823267) (lf 319523) (lf 319523)) (node (lf 1024061) (lf 9297942731852075089960) (lf 1024061) (lf 1024061)) (node (lf 15101305037) (lf 138000521805862) (lf 15101305037) (lf 15101305037)) (node (lf 141304157634784) (lf 91269531746326) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 140753461624870) (lf 2617319431)) (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 7896071250339426730030) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 16846323828) (lf 16577781959) (lf 16577781959))) (node (node (lf 112161729912964) (lf 3211625) (lf 114362363281476) (lf 112161729912964)) (node (lf 106114751766697) (lf 864791188308672528) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898132620) (lf 9150539929242110165056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679251) (lf 1153049057083326472) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671546515) (lf 123156241842192) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220062870) (lf 7896017198347805163550) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1761367) (lf 1130494775464869902) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 1044931880103510030) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 125906229469349) (lf 1135014320024813612) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 9298059825442386935848) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 11812429880) (lf 15101321425) (lf 15101321425)) (node (lf 3449251) (lf 127553416003606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 1098987172541661254) (lf 13355901063)) (node (lf 97318390292621) (lf 810734797835190288) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 7379517383576880857140) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 140754334695542) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206178758790) (lf 3375481) (lf 134153707094086) (lf 783713206178758790)) (node (lf 31339638579237) (lf 954873077803057168) (lf 31339638579237) (lf 31339638579237)) (node (lf 663625) (lf 9150593983432754987092) (lf 663625) (lf 663625)) (node (lf 68727329300533) (lf 1071947980174835724) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1237141) (lf 810737553727979550) (lf 1237141) (lf 1237141)) (node (lf 516157) (lf 9298023791147809767454) (lf 516157) (lf 516157)) (node (lf 1108007568553853078) (lf 747682760227078164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477940) (lf 127552879132686) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88859811120682653817520134) (lf 864790095440904244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011896) (lf 9150368781461153497132) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 135251742646390) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1098975077108449316) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 140748494667812) (lf 155655)) (node (lf 127005875314855) (lf 963869287243235380) (lf 127005875314855) (lf 127005875314855)) (node (lf 17248559281) (lf 8264952087519248678956) (lf 17248559281) (lf 17248559281)) (node (lf 1892515) (lf 1269816) (lf 1892515) (lf 1892515))) (node (node (lf 40133315338247) (lf 3293509) (lf 1098992670099800144) (lf 40133315338247)) (node (lf 103915728511141) (lf 954849988058529808) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 7822284277342989189172) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 792711608869699592) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 783713206178758790) (lf 3375485) (lf 129756331606096) (lf 783713206178758790)) (node (lf 31339638464533) (lf 1117004865827602448) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 698134917183275016) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676557187076642734132) (lf 1044931879969292300) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1302683) (lf 900827138461597726) (lf 1302683) (lf 1302683)) (node (lf 1414164371881738282) (lf 7896125284738862252062) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 1153049057485979662) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3490079) (lf 891809494383247398) (lf 1335443)) (node (lf 31338833158153) (lf 1116992774085738550) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 7822338316140471222316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1130533261996294212) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3457359) (lf 17181819056) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 783720896249823248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 8560036922513145774088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161207443) (lf 89620801110032) (lf 17181802604) (lf 14161207443)) (node (lf 1098981675319574692) (lf 8264898036627138740254) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123159329734856) (lf 1130533257969762312) (lf 123159329734856) (lf 123159329734856)) (node (lf 134705544077493) (lf 9076734909961325903884) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966579351) (lf 819747502097350696) (lf 14966579351) (lf 14966579351)) (node (lf 9224227824150015983770) (lf 7379472340983537303592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1130494776941264932) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 1153035863748902932) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 1153030367398641702) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 1135012670153392192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6912794631) (lf 7084369475098456277038) (lf 6912794631) (lf 6912794631)) (node (lf 7047274535) (lf 138004682899536) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3375457) (lf 130857453813816) (lf 42334217707533)) (node (lf 131403384938639) (lf 1008901980485435408) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 7896107289032050409536) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 7674737322161552801800) (lf 16040902830) (lf 16040902830))) (node (node (lf 954862087049461892) (lf 107215269134352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 7084333437505344225310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 10403020812) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775538391) (lf 9076473702282449567758) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1400995) (lf 864785697394393132) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 9150395800859894513704) (lf 16980091061) (lf 16980091061)) (node (lf 1135030266232471756) (lf 11141341222) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1157563659344150720) (lf 1107982275423682582) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 127555160834104) (lf 2617434119)) (node (lf 1417261) (lf 1117009266760155220) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 9150485876150976970798) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032807) (lf 138004683096168) (lf 8121032807) (lf 8121032807))) (node (node (lf 1140973575) (lf 3408241) (lf 129755526299716) (lf 1140973575)) (node (lf 105564995944616) (lf 1008906378532012048) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436399631) (lf 9150593972437638709312) (lf 5436399631) (lf 5436399631)) (node (lf 16577880275) (lf 792714907673067532) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429708439) (lf 136352529055760) (lf 14429708439) (lf 14429708439)) (node (lf 35737953558569) (lf 7527091324072197799966) (lf 35737953558569) (lf 35737953558569)) (node (lf 1540295949585891350) (lf 1130512367651176462) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 66528440295481) (lf 9529917454) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8412490009117514285188) (lf 918829992434565166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 9298077839840896450600) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 114361021718608) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178761) (lf 17181098006) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 114360215797796) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1116991674574110772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 7822239236948668891180) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 138004547862584) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 15839133804) (lf 79791760605864921497911300)) (node (lf 130304812916909) (lf 1134993975837704208) (lf 130304812916909) (lf 130304812916909)) (node (lf 936859236700815496) (lf 9298023803242437673012) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 6124994647185017716744) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3473789) (lf 17181573200) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 1135023662652096528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 747682759421771784) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 140749300662284) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 156136825323532) (lf 963859941058854942) (lf 156136825323532) (lf 156136825323532)) (node (lf 1548443) (lf 7896161313535881281566) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1130494776001740822) (lf 1810587) (lf 1810587)) (node (lf 1711436585662906428) (lf 90169885884436) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 872488965) (lf 3260709) (lf 1098975077242667046) (lf 872488965)) (node (lf 97318121824421) (lf 900827140743299136) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 8265096202707324796972) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 16845946950) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3424597) (lf 13153894456) (lf 13624254603)) (node (lf 1360121175480778766) (lf 918828887084204048) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 59928820162573) (lf 9150449851752004452406) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 936845488643768328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3556941843) (lf 94560953065488) (lf 17181884534) (lf 3556941843)) (node (lf 1098981675319459988) (lf 6641602572536254922782) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16309199059) (lf 140754333794312) (lf 16309199059) (lf 16309199059)) (node (lf 9150688575524852891828) (lf 134149814779916) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1581215) (lf 918841537642201128) (lf 1581215) (lf 1581215)) (node (lf 532541) (lf 9297933724652820332584) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 11007123492) (lf 6241820749) (lf 6241820749)) (node (lf 25636552766) (lf 17181081620) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 127554489745446) (lf 13221601413)) (node (lf 1400875) (lf 954873085252239432) (lf 1400875) (lf 1400875)) (node (lf 127007083520135) (lf 7896026214343152943150) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040927463) (lf 140754334384208) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3490145) (lf 140753326932024) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 864790088797028368) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 7822338327135587500096) (lf 130306960629957) (lf 130306960629957)) (node (lf 24696946792) (lf 8707800026287440527368) (lf 24696946792) (lf 24696946792))) (node (node (lf 30238650327047) (lf 112155286855696) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015642742935) (lf 8264925058224903012382) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 138004682342412) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775308983) (lf 7305658328797149446158) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 9297978760649094119464) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130533259983028262) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 140747555143702) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 135251742343224) (lf 10134560903)) (node (lf 59926403915789) (lf 1117015865977405536) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 8265096203806836424750) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 140754334580840) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603750411) (lf 3195253) (lf 114362497499206) (lf 25840603750411)) (node (lf 12148170899) (lf 918839882200645648) (lf 12148170899) (lf 12148170899)) (node (lf 183623811153934) (lf 9150548940839411433544) (lf 183623811153934) (lf 183623811153934)) (node (lf 2007157) (lf 1071939184081682444) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 138551552344080) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524816023605) (lf 9297978755151535980574) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068487) (lf 130852286742542) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264484920) (lf 107761669537806) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 30239724216359) (lf 1008901980485435427) (lf 30239724216359) (lf 30239724216359)) (node (lf 864796144030826654) (lf 9150593959243499175976) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942183) (lf 127555161251944) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 91270471270436) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 134151425392676) (lf 1597573)) (node (lf 8486322024707295297670) (lf 900827140072210486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 7379562415175108132908) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 138005219033144) (lf 1876069) (lf 1876069))) (node (node (lf 11342520455) (lf 3424585) (lf 2097328) (lf 11342520455)) (node (lf 6936768500368374268044) (lf 819747494782369808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 8265060178308352278580) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 90169080578056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851336) (lf 3383707) (lf 140753461968976) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 1135043453861691408) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 85221278416904) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 140746884055052) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 1116982328389730334) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 8265105202209998159902) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 10403102742) (lf 1826971) (lf 1826971)) (node (lf 141304224719069) (lf 91269397528596) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 11140530214) (lf 1409392645)) (node (lf 128104984289447) (lf 954868679756505152) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 9298167914032467279916) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 138004682817606) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 130855843004472) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 1116987273641295888) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 8265060179407863906358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 1098975075229401096) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5704687637) (lf 95668450738192) (lf 5704687637) (lf 5704687637)) (node (lf 34638441930791) (lf 7527046288075924013086) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309182611) (lf 738675560435449868) (lf 16309182611) (lf 16309182611)) (node (lf 8121147507) (lf 1153051256375050252) (lf 8121147507) (lf 8121147507))) (node (node (lf 15033958558) (lf 1008913530189774888) (lf 15033958558) (lf 15033958558)) (node (lf 8389107765) (lf 7527055300772736909352) (lf 8389107765) (lf 8389107765)) (node (lf 761933) (lf 140748495478820) (lf 761933) (lf 761933)) (node (lf 141304224751841) (lf 1071946881334280214) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1105927) (lf 3391797) (lf 17181229094) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1135017070347386952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 7379562416274619760686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 16846258284) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 3309923) (lf 140753998102584) (lf 918828891447050372)) (node (lf 97318524526761) (lf 1008905279020367888) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132676) (lf 9298077853035035983936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317388120144) (lf 127552476479496) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10256777044239291965458) (lf 116561319460880) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1107989974220161190) (lf 7084360459103108497438) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1098995421161226388) (lf 140754333827084) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1117028513516142774) (lf 96766553161742) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 95119098552453) (lf 1008913530458210348) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 7527172394363048755240) (lf 4228309039) (lf 4228309039)) (node (lf 193520556802128) (lf 1130538757541249062) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326211) (lf 108861718052886) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 936857585956028486) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 756691601501437968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101532530700077006856) (lf 9150593962542034059310) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108608430249) (lf 17181925614) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 1153035867104346182) (lf 81604190059559036492267526)) (node (lf 16308920467) (lf 1116998268757737488) (lf 16308920467) (lf 16308920467)) (node (lf 663629) (lf 8265105227498765598796) (lf 663629) (lf 663629)) (node (lf 68727597867093) (lf 1153011673955860492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 878296495940796446) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511308769138242404404) (lf 7896071241543333707806) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 999917328870719638) (lf 140754333843470) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 1071971070053580814) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 56628003266567) (lf 1135002774548742190) (lf 56628003266567) (lf 56628003266567)) (node (lf 1441187619047702584) (lf 7084333445201925619756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 16846274736) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 891809494249029668) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1153051257985663012) (lf 1597575)) (node (lf 57727112241189) (lf 963870386754863158) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 8265006130714777223212) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130517868833275972) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490266249) (lf 3457357) (lf 1099008063262589036) (lf 13490266249)) (node (lf 8707709974640019669132) (lf 954855485616750608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 8265105214304626065460) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 747672308692598792) (lf 8389501005) (lf 8389501005))) (node (node (lf 10109185075051545919507) (lf 3506559) (lf 134155988795496) (lf 10109185075051545919507)) (node (lf 134702859460773) (lf 6715371534432717832222) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159329734856) (lf 10402988040) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641074869) (lf 114358605185036) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 157234323775502) (lf 878296496611885096) (lf 157234323775502) (lf 157234323775502)) (node (lf 2056371) (lf 9298167906335885885470) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 139104664527069) (lf 9932570644) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 7674728331454972461094) (lf 4630683653)) (node (lf 128104447385737) (lf 1008911880586788928) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 7896017207143898185774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 16846028880) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167489035) (lf 3473755) (lf 1949752) (lf 5167489035)) (node (lf 96218744414351) (lf 864786790262095888) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 9150593966940080570422) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 1062924286098341896) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136283283) (lf 100066497314832) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258007) (lf 9150359766565317345310) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 137998104985612) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 792716007318929422) (lf 7986896951) (lf 7986896951))) (node (node (lf 352291) (lf 783720904101576748) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 6715425583125804515368) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 91269867438118) (lf 16980386013) (lf 16980386013)) (node (lf 141304157634752) (lf 1153012774138593302) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 4764803079) (lf 3178809) (lf 1153055656166457382) (lf 4764803079)) (node (lf 11745452171) (lf 1135019269370642508) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 8265006131814288850990) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 16846340214) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3260777) (lf 8560226106682844512324) (lf 1171471)) (node (lf 864788446912544936) (lf 900819985864507408) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8707854107422429315212) (lf 9298113881832055013440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 1153055654153191432) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 123151745310736) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 96767426281486) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 130853696028686) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413499013) (lf 810743601377476654) (lf 99517413499013) (lf 99517413499013)) (node (lf 516143) (lf 7822338313941447966760) (lf 516143) (lf 516143)) (node (lf 17248821471) (lf 16845766712) (lf 17248821471) (lf 17248821471)) (node (lf 3482023) (lf 129752439291926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13960085584) (lf 13356032135)) (node (lf 130304007577771) (lf 819741997224149008) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 7527091336166825705524) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 792710509358055432) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 86871016292486) (lf 3424633) (lf 135253218738246) (lf 86871016292486)) (node (lf 31339638579221) (lf 1008916274136809488) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436416017) (lf 9298167936022699835476) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 1153012773467504652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659209) (lf 819744752982736926) (lf 10134659209) (lf 10134659209)) (node (lf 499763) (lf 8265042151815214858270) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 85222083723284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437736) (lf 129751902421006) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 100617059377319) (lf 878307492533633076) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575601) (lf 9297942734051098345516) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 138005219508342) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 140749300858916) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 107763145932836) (lf 286727)) (node (lf 100617059360903) (lf 963877534721294388) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 9150395803058917769260) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 2056248) (lf 1990891) (lf 1990891))) (node (node (lf 22541129293829) (lf 3342661) (lf 1107999869354557520) (lf 22541129293829)) (node (lf 97318390243469) (lf 963857187447488528) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 7896071253637961613364) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129196200) (lf 639585917635510280) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9346855575561) (lf 3391869) (lf 15973613648) (lf 9346855575561)) (node (lf 64325255864357) (lf 1135019264605519888) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 1130480481410842632) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028083) (lf 1062946278478807052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269907) (lf 918841536971112478) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 8265060166213724373022) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 140747891441684) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 140753461428238) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3522847) (lf 936845490657034278) (lf 1597587)) (node (lf 57728185999397) (lf 1116999922186387510) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 7896125292435443646508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 138004682801220) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3539279) (lf 140753864360052) (lf 5033287691)) (node (lf 1360121175480811558) (lf 810742494416699408) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 42336231399437) (lf 7822284278442500816950) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 8707610875103090622472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161436819) (lf 107212987154448) (lf 2097390) (lf 14161436819)) (node (lf 1098981675319574676) (lf 9150341752166807830558) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728595) (lf 138004682309640) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 1153035863212032012) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12819095695) (lf 864783498371137576) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 7822194198753371848744) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 138000521789476) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513899808129212) (lf 127553281785876) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 114360350015526) (lf 13221568645)) (node (lf 1044928033423917192) (lf 1135012667535679552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 98531217821732469624815622) (lf 7379517380278345973806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1130537660848177232) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020005381) (lf 3408225) (lf 1108013059601662008) (lf 3020005381)) (node (lf 131404458745999) (lf 1116988373152940048) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 8265042170506912530496) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 108860778528776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 109955995164688) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 7527055295275178770462) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 16845471756) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775538359) (lf 90169483231246) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1466531) (lf 878307491996762156) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 7379517376979811090472) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 16845684774) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 140749300744214) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 129754184122424) (lf 4764917767)) (node (lf 24741897609229) (lf 1135023665269669972) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 7896125293534955274286) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 1130537662458789992) (lf 8121032777) (lf 8121032777))) (node (node (lf 25840603766799) (lf 3457393) (lf 15973515332) (lf 25840603766799)) (node (lf 1466419) (lf 1116992771199516688) (lf 1466419) (lf 1466419)) (node (lf 5033746447) (lf 9298167925027583557696) (lf 5033746447) (lf 5033746447)) (node (lf 16577880243) (lf 666609714423037964) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 138546786885648) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 7896026205547059920926) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 936833944174329870) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 1107963581578018830) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8412526037914533249156) (lf 954858789453594670) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 8265096200508301541416) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 138002669371472) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 140753461493782) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 127554355527716) (lf 1138821)) (node (lf 8486322024707362447522) (lf 1135006073083625524) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 8264961094718503436332) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 15973179448) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152082650513412) (lf 3260743) (lf 1949872) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 774711497837576208) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 7527172400960118521908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 7305586267904576503816) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 8707908152260916215888) (lf 1224988445433233416)) (node (lf 93091568025198314593337380) (lf 1008923970718318608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448785) (lf 1130494775062216712) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 936825693676175372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 156136825651220) (lf 1008895937332641822) (lf 156136825651220) (lf 156136825651220)) (node (lf 2056381) (lf 8265096195010743402526) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 96767426347030) (lf 1827027) (lf 1827027)) (node (lf 1711436585126035516) (lf 8707601874500905631764) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1107982276497424422) (lf 1409359877)) (node (lf 92919941079177) (lf 918839888039215168) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 9150539918246993887276) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1130531063107223622) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3539285) (lf 13288128568) (lf 11476787339)) (node (lf 97318524510375) (lf 954857684640038928) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 9298023804341949300790) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 11812274184) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704425491) (lf 94568939094032) (lf 1153055660864077932) (lf 5704425491)) (node (lf 1499191) (lf 6715389548831227346974) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 698136016963354636) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 135249326424076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1843359) (lf 954855490918711336) (lf 1843359) (lf 1843359)) (node (lf 8389140541) (lf 6715398561528040243240) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 16845668388) (lf 8389369941) (lf 8389369941)) (node (lf 25636552766) (lf 1153051256911921172) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 129753513033766) (lf 11074183301)) (node (lf 3154485291) (lf 963880284506996808) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 8264961095818015064110) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 15570526312) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3514795) (lf 135255903092792) (lf 112711552835717)) (node (lf 8781505959783715651726) (lf 918833285130780688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 7896125303430559924288) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317388120144) (lf 1071971069650927624) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 47830836371463) (lf 112163272884240) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505322663) (lf 9150368773764572102686) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 1130537656284774412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805995245751) (lf 91268994875406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274414891845003001860) (lf 954857684640227372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 7379562412976084877352) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802128) (lf 130853025046566) (lf 193520556802128) (lf 193520556802128)) (node (lf 3260675) (lf 107762206408726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 17181311032) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 1135030262339436640) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874249) (lf 9150539919346505515054) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 138004683128940) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2080497675) (lf 3277173) (lf 8560226107782356140102) (lf 2080497675)) (node (lf 16308936883) (lf 954868679756480528) (lf 16308936883) (lf 16308936883)) (node (lf 183623811121166) (lf 9150593976835685220424) (lf 183623811121166) (lf 183623811121166)) (node (lf 68727597867123) (lf 1153003977374351372) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118208171532435) (lf 756694358199435294) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279119913) (lf 7379562407478526738462) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976533143) (lf 138004682358798) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956300021) (lf 7674737325460087685134) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 56628540153895) (lf 1008901984982138926) (lf 56628540153895) (lf 56628540153895)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 843811) (lf 138004279984232) (lf 843811) (lf 843811)) (node (lf 3178765) (lf 8707610890496253411364) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 135250937036836) (lf 1138823)) (node (lf 1384489) (lf 918834390481076278) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 7527136367765052981292) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 17181139000) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3457353) (lf 130857454403688) (lf 13490004103)) (node (lf 8707709976289488486564) (lf 864783491727163408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 9150503893848021368884) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8707601867903835865096) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250834952) (lf 3408255) (lf 1153055658985029712) (lf 1225023080250834952)) (node (lf 134702322573477) (lf 6346436652957855711262) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223377) (lf 1130511267736879112) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028021) (lf 107761535320076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1288063580368977934) (lf 1134996726899245086) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 2056383) (lf 9150548917749667250206) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 16845553686) (lf 1728715) (lf 1728715)) (node (lf 141304224719037) (lf 96766955814932) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 1044926379994841126) (lf 2483134469)) (node (lf 128104447402121) (lf 954870336271843392) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172896167502018) (lf 6715425586424339398702) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1130538759688732742) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3359067) (lf 140751447654456) (lf 1155085)) (node (lf 105015240155279) (lf 1135001672419213328) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 9150503894947532996662) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 140749300629512) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645083369476) (lf 107214061027344) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 7822194193255813709854) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 1130494775330652172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 1153055654421626892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 1134999476013858856) (lf 1335331) (lf 1335331)) (node (lf 499757) (lf 8264925063722461151272) (lf 499757) (lf 499757)) (node (lf 1024093) (lf 140754334023716) (lf 1024093) (lf 1024093)) (node (lf 141304224751809) (lf 792724803948953622) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1153049059096592422) (lf 1006706695)) (node (lf 11745468587) (lf 954875284275494988) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 7527136368864564609070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1949851) (lf 16040911047) (lf 16040911047))) (node (node (lf 112161729912970) (lf 3342691) (lf 7674737355146901635140) (lf 112161729912970)) (node (lf 106114751783085) (lf 1116991671687872528) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 7896161332227578953792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1990771) (lf 135249057988616) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044238822162438) (lf 117660831105040) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220161174) (lf 7527082316872943042590) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117028513516011702) (lf 936845489046421518) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125905692598437) (lf 1116987276527599660) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 7822320299542938452008) (lf 4228309023) (lf 4228309023)) (node (lf 23623114832) (lf 140748629696550) (lf 23623114832) (lf 23623114832)) (node (lf 3350935) (lf 114359276273686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13288996934) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 774706000279355408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 9298167915131978907694) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 1130538762775740532) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938911371) (lf 3309943) (lf 127556637229126) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 1135012667535654928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 9150593979034708475980) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 792724803277864972) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782145159) (lf 783715955963707422) (lf 118209782145159) (lf 118209782145159)) (node (lf 11511308765289750364200) (lf 8265006123018195828766) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1108007568553951382) (lf 698140415546802196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 9076734911060837531662) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88858040197222780681601030) (lf 819754099167117364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028284) (lf 7822203208151649861676) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 134152231018612) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 11812503588) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 140753461608484) (lf 1204363)) (node (lf 31338833174537) (lf 963877534855512118) (lf 31338833174537) (lf 31338833174537)) (node (lf 55531042086981) (lf 9150449846254446313516) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 13154607172) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812293645844612) (lf 3539277) (lf 140753327489132) (lf 900812293645844612)) (node (lf 8707709976289488437388) (lf 1008898681950502928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9150593965840568942644) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 7305658325498614562824) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 3539327) (lf 135255500439656) (lf 12013707411)) (node (lf 134702859460757) (lf 7084306415907579953182) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027423944) (lf 16845438984) (lf 14027423944) (lf 14027423944)) (node (lf 139104664461525) (lf 8707800028486463782924) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288063580368977934) (lf 783718705078321192) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1400987) (lf 9298275992726942973982) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 140747891458070) (lf 1663131) (lf 1663131)) (node (lf 139104664527037) (lf 107762072190996) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 107763280150566) (lf 4630814725)) (node (lf 128104984289417) (lf 1008911876090257472) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172895966150788) (lf 8264952088618760306734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130531063778312272) (lf 1892455) (lf 1892455))) (node (node (lf 1140957189) (lf 3490139) (lf 16375513144) (lf 1140957189)) (node (lf 131403384971431) (lf 918829986595848208) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 9298167919530025418806) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935654) (lf 140746615619592) (lf 16040935654) (lf 16040935654))) (node (node (lf 12147925125) (lf 105557411520528) (lf 12147925125) (lf 12147925125)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1130512367516958732) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 675618013189423118) (lf 7986798679) (lf 7986798679))) (node (node (lf 417827) (lf 878297596391964716) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 7084360464600666636328) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 137999849816102) (lf 14832804045) (lf 14832804045)) (node (lf 1157563659344150720) (lf 96767090032662) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1543626759) (lf 3211577) (lf 1153056755678101542) (lf 1543626759)) (node (lf 15772016811) (lf 963886881576763476) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 9150449847353957941294) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 2097307) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204107) (lf 3309929) (lf 8707800059272789360708) (lf 17043571204107)) (node (lf 97318457409704) (lf 918834384642424848) (lf 97318457409704) (lf 97318457409704)) (node (lf 8707854109071898083468) (lf 8265105220901695832128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 792711609138135052) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 123158389325840) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 9150395795362336374814) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 138000521609230) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1107982274886811662) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 819750800632234030) (lf 125906229502117) (lf 125906229502117)) (node (lf 516127) (lf 7896125290236420390952) (lf 516127) (lf 516127)) (node (lf 15101305041) (lf 138001864065092) (lf 15101305041) (lf 15101305041)) (node (lf 3514795) (lf 15973138454) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 1044949474571255888) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 864777994168942608) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 8264961099116549947444) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425608) (lf 630578718380752904) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95667109314694) (lf 3449251) (lf 17181491270) (lf 95667109314694)) (node (lf 64325255864371) (lf 1135017065582231568) (lf 64325255864371) (lf 64325255864371)) (node (lf 794705) (lf 9150593984532266614870) (lf 794705) (lf 794705)) (node (lf 112434676557187077582389300) (lf 96766418944012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237129) (lf 864780749256523806) (lf 1237129) (lf 1237129)) (node (lf 499755) (lf 9150485867354883948574) (lf 499755) (lf 499755)) (node (lf 761931) (lf 137998641856532) (lf 761931) (lf 761931)) (node (lf 140754200477928) (lf 15973072910) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 96218610196615) (lf 918833290969448500) (lf 96218610196615) (lf 96218610196615)) (node (lf 17248559295) (lf 7084360466799689891884) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 17181311131) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 11006312484) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p40634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fc21484d6a5030f6c079819ca4ff1c7c3868612a4fb1cdc3d5527b87721a8c3c752798baa49de1fb9275919a233c43b527384ae0b5c16752718f06170438a87a8a4cf16cc34e91668f4f170c3d3523789fe4452820c7830f4a1e9c36f86330c253f4e02884389f87007c00c85cb01f91f363f387cb80161f343e54fb58d26128a22cc07b08b13d0e2ea8d9b8f6235be8a888c488b310542b8865b08b1171683187652125040e3178436810b18c41188682800f35bc02c800700ba3f52003cd6f021a01640038fd680ab0aec36140079ade001c02c805b1f75001e6b7805900ae17147e180070d863d0a003c5c51ade015402b80591f8603fc05880af020606a40d3865f245a11dc8ec81c3042208b49038083010a02040c186c31b363ed40038fd29f870acc15a8f428b8b35bc02c8fc31ade016402b8f3d058a1b0a003c01f001e015432f841508b206bc812834b0ace0e942d080070b7e1482003c01f001e051417c83c5000e12942e2502586ae15dc175852b02893dbe23e86869e9b0c840a24d6f821a016c02e805700aa35bc7a68f6f20ea41040d092669e9b35bc02d805d00ae48dc7a690250342411420285e3036949be2a285490b4149b62e681b4a4d7194c109526387de0b8291bcd6f24c648da934c1c30ca608d4108526380aa068493192678566040a932c0af057a03ea931cd6f00ba41da930c5db0a45497e00f80fca4bb0bcc1d252298b7e136a6b7cd6f00b6015c9148f4ea4b71c743be52358fc60662914d229246a0aec6b7805b20a149661758354a45335bc02d90289adf35bc32f9228a4af42c488187652215494691c885e9adf49446b7810d00ae015490382b31ee549561e283c703d149466b7810d20f948a620a80552451493620a922982d611626b7d24d0cbe48a49288d6ea453197c20a805508b24934928865f0106021402b816b038601549148212a4a70eac8a6522982f648a2928c2b32469493602b924d1eb1493e1f781b490c32384430524da46a0b14847524b882607040298028a49314ac2d05247862e0c741d2524588f248c2921c635099a10fa920d23f0cdd2016481880491e30ef40da47d38fa623c26b7c057248135b66b78d6d0b41490602a922d08ee3db291fd23911b548f631e8053087548ee4618884a473240c415523780ba015c7b8523583420402919c47d246319449164831823e0e923ebc7d7106102d60c480b485630ac415783a4a453030c1168f651e7248a47a3522f816203f2229c41508a548b620a8454a457195c32f82caa437105490d5229860a001a913c3170c761b8c397522583aa00a2452c6570d7d1f763ee88a509d5484e00f8178903b484c40e522389d648868f788228fc71f8c40e521f89de1ec48b7d16f1149487634686bea437197c22a52198cba084a90bc1c30429485612b82d5059d484e48a88c4a42304ec0a08028a41f16fc2a848a18b5613ac3f188a0a41b105422c520ba3da1752904c4150cbe1162903c1c30cbe0852902c1ad1649480e0d68b3aa40316ec28c84d6a3ff06b467347f191ea1fc28fec9151141220e441880791c2201a8fdc6df0e4d47e62dd84d6a3ef16f41e291f58f061e9a43fc90310fd47ce32f82129163245445851f18ffa231a8f7c7dd1149210e48488428fc71f8c46285d4a3db459446348b5919e22d28f5c7db1165002616c8406800f002400380010c52108c0e791e9910a230c41751e78b8613728f2c3bf234d478e34b86d4a3c319f424a51df90ae23fc40a51dd918e204e3ec8813031d476e33e877ea3b306140c480fca3af1bdc1da878ca3ab1ce48e351d3a3661b428e8c85711fe242a8e7c913122a214a8e6c2570595472e327867ea393095c35781d7052d1a262fa87548d0f1a1c2fa8688a38f19a48db51c58c02181c35f51c38bea17dc35f51c1a282243a8dfc0b7237b1a5c8d351bb8caa1d528dcc9070d3e1f6447286d4a36f1eac8dac6d32367244c48a88e2a363462c34f890d235f1b44473c7dd11cd462e1db918aa35b4544482519d876646728d5c39905a546a60e281c70749469e12b829aa34b127c2d051a38f060f1c35887a8a34301ac04f800f01f9467e03980fca33b16dc37b878ca3371f743fd8112907b21cc3fec90910251f7e3ef87fc8f931f2441e8254a333074c1e18294a32f21cc42ac90910a9465620b84190b41464e2948564a323033c0ee829ca31f04ac3768552a31b1a7c13a518b8b6e1a7c3c7518985d646128c3c0e922c1461612b83c30749460e2db818ea3034594439517f853645f60e982e2a2f716dc3c651798c7210f28bbc8290d8b240441946c38d8617fc362517581d24562080c101002e040a8b9c91f10f30fcc3f0c7e110f121463f0885091a71f2446985f2a2e345b43d8516f91d2246a8b6c91b109b23a4426516b87c61ef2424c915109145a62958552a2cf1b443c788e522cb2424483516380d603f28b0c3d107ee457e0ce915d90e2456e48a881ca2b30f7c8abc7b122ab06748a9c91d104b233c4125151922a244a8a7c3c3052d45361e9914b8f6245261fb9147922624544385145879e450e1d683f7018221dc0c891418fbe206289fc0c1032244f6089913b902624243fc4c2ba27630ac0618ab4a27703040648b0487f713fc2ea43f987f60dec1fc51398b560eb40c7513787a2066a89ac49d09a9) (ReplayFast.packedGroup 6 0x89c9464fd388263f4a92ac1c124a9490e20992428207104c08140858ca60212932c07524c904a60c381288dd71e143754263838a098a108c1c30421083e0e1820e8947105c25141e9838207a20f3c1c103cd078e0e081e283cb07040f2420d8386083221cc413087110fe209843e8d2b1e1c34a47a58f061e923d1c7830f451e863c187a088af105422b42f7838e0bda29bc4190a6d07860e081e0835706140d547a98f061ea28bdc3bb22f510ee209843a886f104c21b435180f20d429b5c65b26d5481e03e9206a47b104c91e51a38b86468a9cdc4c708754e661cc839306a94e5e014860304214e562958572a727056c01453918466027a489c7c30e2a1f020fdc6450376244c0fd538f86320e9214fc06f038608cc159821085330a641c5829ea71b11ec916538b8cb648b29c4c07124594e1e32b922ca70b1a3435948918c6a22429c1c2e3230a0b928c4c3e72311206640c8385119e21aa41dc86f10754cf6110933ca703127c26d537f8caa1d4a47ac3ef06f122ce11088f48acb160c4598564a43308843b280931227244c337435183860d4490c537d8a82231c455c90911554dee019808ea6f306540da5377907a0fc2092d28f0b42049429b5375851e0b92973c01f0289048609085a08d8f1b1c3a9454b8a964b9a212c40b08494dce0dd81faa67b06ec322933ca6570f141d2421580f2070c1a88214917718cc99548b3916623fc45d537180ee48329b7c68f0b414db603e9208a67715b499d536b882a01ec2b88456a5fb019497e53698b7e154a3cfc21f00b619243b1879ea6cf152c0c15365847e1a0a9b1c6250a7e1c0a9b0c21f26bf0ce44198092a6bb017408d88e1867e1584470931e90cb24544328384a65f1944997535b8dbe1d4a9acc3090a7e04da9abc3c506454d5619b931e88ab1054328848108a947ce0e191f28f3f024c36c87438e861e7c41d526b8e9a0d622acc1c324d515562aa85870ab14d4e1df8294911b1d342bc443d882610f23fac7f511194d462cb85910ae54d3e1cc82c8a69b17e43a9534b82ae21f4404c9011011484e90980faa69301240a245eb8bd6179c99ec33703f52246209804d2679221644888850e854d1e3298680812706ec04953458ab61d5a9a1c11b02ad4d06301860500514cfe206833f260e4c7c98cd31911214cf6268843a899f133c25f85a0a65f18bc997533b8ace168299cc04901a54cde3c987bc91f30d2c1a783a491ef11e4341479f90de23e213ec6b30d6e1e7c13e4885918623da109c1c304251f4e3e98884a66b02a407f427b809202ac13d80d0a66717e43405331803e036295cc1bb00b6024e32492b881231a3435b400181220004049532f88f219fa996c40b0066109294fd29f0d654cae36f87930e4d4ca63fe881ea64f097c1d253258376192419f81faa647194c990c2350d014c7e0dd864b03f54c76028818291eb0cdc3b38309106623d298dc28b04f60e9298cc8c310714c5e2c884d4a62b185c33746c78c0e1b1a989c88911b14c4635a929f8c0e1c9a2bdc41508f64a7a2bcc5790b1e15ea90dc07d24354c3e2958576a61b1b7c31c8612a6134c240ab5179882645e2001c05902ae000c047530b80924b02984c80d111d4c1e3238561088d4c16975805d11be4c0e04787eb91861faa1adc65b00e2115a1acc35907220d6a946c1b925194bfe39382ef0d7923d60dd92fe8feb23d43fa53018376087c0fc92ab011d4bfe322806503f5114620a8450a5fb06ec08d833703f623860ab8837101b2384406432d80ee1152194c32d07120ca297dc3df25f31ebc97bd153033547ce03e91f2a5eb05942e58576a5e74bcc64683b917fd4bce1d783a907563022398c1c100960782395c0e901d62c6235ec7310bf21caa35cc6bd0bee1ae2978c5190b76137a977c90d108b23a442252ed8dee1be466e52eb8c8619ba974c63d03d14b9e2a385a0a5cb02a406852e38dbe1ca2970c6df0c721ca296fc0c51e3d4b761f38352a5b7183c01452d9a5a6440a96bc50301d63dd296ad17105553cb679687671e5107360dc803704da0732969d1090ece42c2968c0a901f54b3e05480d4a59b1e0c3df475b8b260e923abc7570c021d6a94cc38525322412965c1c3042b197410a527387c649ca964c0ff04b202a414e52c7882616e42dd843ea58b247c436c38510f621b242dc8ff10b54b0e14b829f04b2034a960c0a901a54afe0c480d2920714b437548ed920623b295ec0a901f917162e2908aa577071412c8028a5730ce40fd52b78036184a894d1290ece430295ac40d00d2111a959c82d11df238447752b185d60e92957c76321714ab60e186590c254aae36287e4a5530e342d052a7a54e2b6437a8ad0a54f1bdc37c8b0c905720ac48187e692271b1446c48a992262454454525f8032497a952c2570591360e70983051b054a8e2a092a1921622b647f88aca53f011c21e529d8c261e1437285a0a53719343405299922a2192483c3cf07e51f6648387d911fb231c2e947db8fb623f2211c40b084522264808888a52f16342cf84d6a52b06e40e652938c9a19fa947c785251d4a46205861b08d2108a13ec27d07494a3e37085a0a51b0c1430e803b039d20ce1bb883312022172945c257015e03ea944c7230f494a1e24c85a70965036e0b285cb0355035e06b800f01b54a1693b85d2a507)) (q (ReplayFast.packedGroup 6 0x1a5c3c754c183a652f4a5fc793052d52f60e98324a977239c36954b98a5615d2a5bc6ed064d52d60f68342a9670da483254b1893213b2a57c6690ed552b603a802885070a0c1d282f70bf25192933c50f24cd52ae43785cea953474c3d854a7a44213b29e6c6552799529617481ed1002528e42682a6a9431d04a4fc2e927f552761ef9155a2aa1ebaa4dc65b08a152668b784e8a3a347441885497922e45948eb54958f6245bc276549387320a5aa48c52b0a9d523e1c98296a91b02dc0c9548b8b5e1bd43c654898dea45eaa43d1ad0f1952163ed8918a907219c48e548187c60b3aa3fc7410f5d51f61ec947b8e721ebaa3cc135032551de8e1939ea8eb194c107485190a2229aa39c89d102d22d645a891ca8e3196c9c4546f8c76078aa36c89d096951ae2a994698a9e014498654678c661ca4a32c6070d65518e02781e09f73051c39983569d3f07f41644e8f8c62078a746cfb91d1e01a40338e8c9d1f3ee474f80651d1d3ee602c805b00ba3ee2a30c63128bf01140f253a189024e8247bc62f11ed4946a17830724a1517632581f8a6571cb439382eb2655516e08f82f6a7d701d49f55213834201cc9094007800e023aa2cc7cf10960aaaa2bc7750d01515603b9386a78b14fc9e25247801e02bc92381e6a7d301d49f4545390ca210413a545180960792a1ec63d2879513e3f5808ca89b08c40f3544b8dc60bdaa24c63d00a64ffaa23c2112312084aa22c04f0c760c840f354438ade4832a20c63d00a610faa1fc6070bee1cb2003c007000150f6029843c900f201c0e7543b85664cd2a1cc27f074950de317848311ad4e9602893a491af013446b540184625002a0fc62f283d491603e9244a85f0c1ca1754358c5a1dd433f543380f648c2a18c629084550963289424a85f189c0e7542d82860c9aa15c49d0d2950a61758356a4a349441bb4807900e04daa13c2a12319509623e832ca8471944341542180f25002a0fc4790875507632f8210a8371f1ca0cc7ef0195505e01e8305039d5056032833726e5504e31d81e6a47f00fc22f81cf247e4baaa08c2eb07ce0d5aa07c5850aed50361e191a6a817050c8b4540982be04a2a03c23d008a01bca0054058c620792a01d25106f11096314929523d21092a00c6530c624ffe109821103ce46240f253fd8c7a079a9fdd2c50f594fe60238485013d4fde31e81e4a7eb0a1c0f2445580e211529f9c07124614fc60388481013d201e403882ca7df011c243809ea7db0aec07f44df85764cd226cc4d90b12137a9f5c2c50cb2485a9f4c2c525114efe9df8fb2a7cf0fa41ab529191b621fc27b92909feb10140da4f479fea3d1a9f2c7070c254f8e1f08406a7bb211440053cf8ba620fc463520985d60c8a7fad3cf1fe9401e32e82109feb401c9ee8ff4a017097c3095007a00e01bc8068233255e482480553e18e3a1c6c21f53df8a9a10fa9eed00700de48229edc0ab04c54f663b98ffca7af470c94d53d58c9a4f4e3158680a7a312a494850079e8e401c9e7c4e520194ebe31693ad8c9e1dc43405007a75e401c2409008a00f3d1c80393aca79b47143ae53cb8b7a1e82803cfed200e3d1a9d4c65724194cf6032933ca00f4ea403093af08f6116c8078fff200e0cdc0bf8fb2a02716e42a85007a026401a9bfc6df0ede4dfa80ac5bb09a9404e30d8909202e07ec3af8767202a1b7c9bf9012a79304f409453c78c321d9c337533f80724cfa9e2c62508494f0e02393c18c5e10ea9dfc561202d4ef605680d2a77708dc037809ea773193c3b8935aa76f0bc40945301a6023fca9dac5bf276715442cb84d6a76308cc03792aea75f3d1c9d193ada01a139480453ab81461f2a9d4cfff201e4e9e1108feca74b15348bc53a380e2114a9d0c07124314e7e3268682a0171394805539d893e02d29cdc62b0d054d868ad819aa6ab4c64974533f89564a42990c7810dbe1dfa986c63508754c1e8e19292a60b47149bf53019ff208847f552af856a4a2632c8210a50f201c005521f8cbe115a90cc65108ad09f6319827ca39316ac2e94125a32a04928c6c05b260144fe2339304922b0edc89f49098c8a4862363c6550d8d240602d936091c301a447048ff89fe487a474c3b92319235e209939a91ab19349b2479f86721e7a2f5c0650bd5233e3159320919b104c98648c380d24cfa460c40d260d22fe0349354917b1d8495748bb8f064a22213c4f3250d07460dc81d0839f06e40e7440b8816109a0fbc1bb03ed111e206844683f306ec0fc48b985aa472243dc76f1175209e43d8826903721ec40d47ff90f61ffa433c8cf10cd21be46788cc8fab21bc3ea486390de218a3f6c86f0fd91f4646187d0901f230c40747f391861fca44ec8e91139225e47488968ff723a43fd489591fe225242bc8ff10ad20fe484883e8f9f24243e7489b9212226a434c91510d1047648a811c90b3245442c47c792021f1a2f9c8d70be522de46a85f28b0723042c1486b917a160a434c8b70b05219e45f8582907f22e42c1438590d60e12400c86907091f3e433838484ab20fc12a411d90020472005c7cf00151f1e3e3800a8fa31f4400547d58faa002a988c7930c664c4298fc65708a14ba6034931e86b710541ad432d882a0cb2481c1c125d1188e3c28902839b188c0e640db830a036a7dac4171f691e9e3c187a6a51b) (q (ReplayFast.packedGroup 6 0x35142d0560d86ca0fe2943c0a3006a4a1ab05c5d32c1335bc3d74e9f87ce3a7ab03c4990b5a160ab02c5850b1e535638e94d4ac07058c1f48352ac031c5c3d155ff87320e240e98296a95b0b2c16780a9295957f61e19493064957ee1d7948aabf316dc0c855f782261fdc8ad819cabeb1ac43d355f381860642af8d2cd1c994e460379390abdf011411c952cabdb012c14981e8a69312f426685a0a447488c0cc533180924cc49a455eb823e512a9efc05127bd57a624393f2a89301bc32e9448abcf1c2c19355b9830e0624adc55e58d1a229294fc633253d578e006922cabc317343e055df929203a44c255dd866e07ea715c7150f49387e7158e1f08ba38eaaebc6292bad576e0bf8576abaf00fcaeb5295807e18a494a55d9830e06244cf89a100514ade00e92b6abaf108c8f49294abab193490e559989065662981d417260620baa0bc629282d56e60e0804b00514d8e32c86be9caf11dcacc4e0fa4161e3a6e7c4c52479078e0f18de89b8b37b41158dda9b7b34446dc821f1bb536a60258dc483c7394c6d48e571b5a085c6de8d0b0c9a1a34315838d07360704a968289009e00540f186b52ad60c9a6dece571b7a373c10f8e0e9caf085c72b8653255e0ad400e80792b72083a6e4c0532a5936f66d68d1c9b5336a47294d21851e132c06b4d159a2a3724aea4d159a2a575c6904da99b5a3474727822b1c0934366de8d211a1a088468a4d0b9b52342c68682191a2936c66d895db1a411f4e3e993629b7b5764aee4da99b52089410f8da29b5336f410d8da8abab38241148da89b9308acaea4db1abbe372410d8db0abbf088c1148da2abbb38241118dbcabb7343410e8d0aabb308ac10f8dc8abaf089c1158d0aabab34841128db0ab9b194c9cd4dc58c6e0a4c0f24dad9c0a36b46f493b11cad36b610b8dc5043237a4ae68dacaba7574c11382211b45574e6d4821d1b795746245809eab9f1afc16955cd808a54b2ae5c62b284554b6144952c9e9b15347a648078c4e0c2c40348f78ca223daae4c63104761a0aae3c04d098e4afaae2c39f071a062406980d700960a5aae1c041013d570611f8de8ab7f061c0c481c300fa00a2a70c2bb020150760c4818522c5041603a81049acf16dc1dd878e9a8301f4a0e4d1b8b6e1e3a684c5b729c134166848d05020e042468d4d059a0a042c6a04d099a1234bc0868d66ab7b06140da55bb9b72088c6f65287a50e04daadcc68d072a0e6c31593d5255a1d1c1ab55b78c964bf2adac0eb169556ce70f8e4f08be38aaacbc635008e1214acb55b181d234baad7c16b0e9a0d5aad6c1870312104c0238028ab5708c434055a982d6060aad3ce2b08c2387aab9c04f2ae5569632686beab471f9c04555a18caa4872003c02d000d567e02e8446ab3b1a34956559b8826105424855998c6a565a96dc1870312183496d5597898a10eaacac21f011d564e22d8682a683061c0c49340ab2317fc35d558f86722ef2ac6c0fd059d562e1e883f4917717041e288baab13197c03e9448ab0f03240c8558583fa0922ac1c1430305560620c84150ae955fe31a86330a9d55f62e5874d02ea15daabdc3cd06820fd443ac85b10e955e63c386930b4155de2d5883eaaeb14ac2a855738642551aab8c25d059d55be209841709a955b62d3950eaad71c3c3908612aad351f4ab3cd6f0ba54b5612780eb25a9559630085f50e59558e24a848d0ca2483296ac3dd25a955862d5954caabf5534aaed1f10ba5556e28095598b565534aabd1f10ba955563ff88d0aaa7112424555518b2e16442bb554f833a09de40e85d284e709dc1bf8272aa9b0edc0608190a1df0f943e150dd8a461362765d0dd1d961184877554b8d1e128aaa4d15129e94bfe97f8322a39f473c18955478c7607a2168c20304810b361688393059955160fe8358aa871ccc1aa554191ca1b4a9ccc1fd27320b2aa9fc4f52a11547639b919292171bdc1dc869f0f16242c4868857108a54721f9c3f32a7b451c3d755298b7a54a2a9dc65d041d54e62998128a003072c1b78669200154de1e091f4aa6b161c2bb553380ea0832a82d505121554c642b830eaa5f419c3c9906aaa5b18dc0f2552b8556214427654b7825652daa94c7b923e9549e2d9878ea8a7093ca29549f8e72527aa92c71706495486a9082aaaa4718dc0f15521904a213aa8fc1ed054954760e582712a370e0c187551985d20d8c1874847908e45040c9551790920aaaa8ac1e30c7618dc3d4551387b21ebaa88c24f04e949ee2d9927a90431bf4410550f893212d2a86c7b52a171c5c3d2550987a652a2a83c6970f5154164568542aa07081c96e48b78fa222daa80c3d3299153fe376917aa9fb0f4c3d754fb8a1e1b42363c35306aa05ac36354f9876a1bf43c654f783a60bb419148a98a521cdc2a188a90f5d53d61ef87b0a9e70dac1f954f18ca619faa77c2eb064d53b638a94daa9d7164426d54e98cd24192a73c63508795396433890ea9c71ccc0a38358a9c30fcca6fd1810f1d53762cb84daa9b70f1c3da94d98b7a1e92a6bc499096153560a18552a3a307ac1a14821876a47443c6419f87ae054439d819f068a216c41054d38c7210eaa68c659041d521639c87af290a1daaa67d1510f6153362978128a997086c81548af903622baa64c7370f5d531e14a94c58c6e079aa61c3bb0b6e) (ReplayFast.packedGroup 6 0xb2a7a9c1011ea55e760379006af3701bc1095765aeca3afabccc18106455e5e01480cd0d6547febb691feaf2b3c0c75781071eb15e4e3fe818caf231e14309578f8496090c03792caaf1b5a14bc5d15329e95e26b8a86132c5208141aa578787d64612bc2c74d02ea0d5abc1d19907320c8abc0d4cf10e15dfe2d984ad0f1d5df6a9d9207041a01e42bc577b81d60ab2bb7c2eb2e2646243c2976eae6f5cdc65f5771875e1e3242cc85922a2586cbb88342aef357ccaa68c28aeef2cecb098b8eaec70f4cbb15775902621cabb9cf0d020e3d82bb8cb4d03da2c92bb7c2eb23120f9c3c39630aedb0eb48a6576b8e3a5b3abb4c71d02860ca2bb3c8112c2558be1e1962f06455d96b37903aaec75b4c0c757618d2e09d2bafc71b03b60ca2badc5032eb55d762878cf4aeb75994074919aaeb3165c2ba55f78a1e57dababc1011ea95d56b6995f2adef5bdc5db5753a32a4102ba8d3292cc95d3e2818914ae9b0764194574b8256050c0c7818b0b620304616574985aa59b2ba3cc0f2c2632e2ba2c7232c695d0e171906eae831e4c194573f81ba5cf62818112ae7707f4b01561f875a587ab9cc3ad2be55cde5f781ed18ed5cd6af98cf6ae671ccc3bd5731ac662ceab97c3af230d5cb690d8578ae5705a42258578ae5321c48ad96649f73586c7dc819aae4f161c2cb84dcadf3050c17696f8ae4b07241945723838e5a7ab90d52717c15c7e5e5961116495c761d7914ca7270f4c9c9571b816e5c663c791c129f15c5e8b287fd0b6e53e43c780b70d2e5032a75c58529d55c2e8b287fd078616dca5b918329f245ec3c78399025602dc376970aae2b1e1c12d83a4ae270f0c0ef871b06495c46a3f8b94a7272414488961110f105860b09392ae1f01ac04f570d909a0ab2b85c69722fd5c26b699182ae0f0604194570590e60fdab81c3c3074a0c8c0ee92baae03077c38d8328a337466c41156ff96fa110c5ca56fdac7a2fe2b7dd63d181d5be60ad94ccadef5bac59256f5ac6630721a3c6630da50d160c382ed230907be1a3834503de4632b79c5b707765b9c0c756b781f25adab78c1dd027e0ca2b77d04b1fb20cdc85b56ed9eaa54cc81156eb81ce0f6c0ce56e980ea03fab73d1c122f55b964228816adc757cc65a56e1abe631a2b6fc7fd07865b0ab6ec4292ae95b6ea5b881eadb301e410856d78e4e0c9ab6acb692d260672b69c83d07ed599e2df9666ada321cc1fc56cf86524fdc2aa56cd81d22452b65c5292c0d5b260a38182ad8f0f0c1cc831505295b16b198bf8ad875b0c1cc94b6ad87595c14d56c185d652dab5fc24d074945fe8bf8328ad7b0e641c5839f20155aee2818114ad730e641c58324ad6f03dc01456b5827200a2b59c17b064d5ac624996af898a1242b56c0f903fe0b4ab55d69507320e2cb5256a98cfa1e02b53c2ef0dd51f4e3e99128ad4b0c94193804f03c927564e989d50c255a8e3c796a1ac9e2442b06d1812c195a7e1768028ad3b0f0c8c291a905de184ab4dc5bf085259142a75699a5020f6ca905697913a5982351c3b90b661a8c3c7890f2282561ab4ac2cb2d120b3a131c49d093e098a805d1a920160e92b49c0e916d15a460259404ad1f012c972568da7ee1242b45c07709215a2603a8212ab035604309568785de0e92b42c0e703395a0eaf98cf2ad0331d40738b9a8eb317e42fa8758865758bc195567f976e4a04592567d874a46a412d8612acf703ac0748b4cacf357cc5f05677809a10fa372c6e50c2559d62909088ace7132c2905671892a122c038920cacdf01bc106566d8a4259ae2819088acd30e0c153566788521352b32c0e90339598e04e8248acc313dca87565f8a5a153ab2ec25b2855596eb198c04acb345ec09586ed0aa9595e05b94f8acab0f440ce565390e61ff4af956518a061b42b27c7e107ed59361f483a4ac97096c34a53f580964fd2b24c2eb2c05591e0a8819aac8b165c26a5643885216dc0c7812b0aa9549e34e9526ac8310a4b1fc1430aa958f62db954cac770bacb1cc16306ad58de12b914eac6b10a42aa5633a31616dc8e0954cac63184cb14820906a958be1cc829cac5b0c5414e562b85320a7412b82e2ac531d1c3a58612a7cf0bac9f3562783a6092a923c189248d58961ee94a8a90b0f64a4252a98b864aa2a24c22f2891565602d9594a47f18a491f542184625082b00c3dd0f610b4604a82d0aadb13ccab6490b86de242aa5ec3c32979109601f842484ab06f412a47c9837a1f22afcc3b72b0d51fe1ec947eab9b0f14b0054f9877657e2a1dc075287550c601f9430a8bb08d4ae6544d80d251729e2c5af29f144a601e93c4a17f18c4a2648cf8ca6233a460c06711811d8689487610eca42faaf6c6372bd957ae18c95eaa7bf18e49ef55bf882a56fa9fbc05327ed54a61e09528a8c308f4a3053c3890e4f0a90fc07d243d240e0298902a5531e0c26284b7255247d2b11c3df22b64544b115567aace53d2b11d61b03361ccc0a38576ac43169c28585d4aa37546c13755878b6a561ab0fc5b507ea20f4ac3561d89fe52a2448d23d11220a52b0dc3df0f5d52de1dd85b70ffa45940c794b722f54d86376876f22f60d5c482814726c158661e281430e460c9ab0bc1fd25b958561d583f0ac2716c4aa65611a2b645440cd833b0f5d57ce2da95f2ac1f1c742a94d459a8e)))) (q (q (ReplayFast.packedGroup 6 0x4af414a80fd0efa37ac923577387b2533a762c45f1d895ace1e1884f05ae101c0d691ff2d661eeab8dc00d002e0f0c0ef8297052a1abc069515787be455ab59c3c305ae101cb8d82eb06aa5accb76571bad024544a7a8b692e330f643d8571787765c5ab76c2eb06a55b6e05b97b4ac730eec2db9718aa775b9ca7c4edf92221e426e2d7731d6d34568a8947e909f213cbb68d151b8a36e4a9d8205036a0f0c17581852e2a52f40e9976d147a290476f816304965c6c1ab553b9a2a06d4bb68d1518ba32ac1ea884f1b8a36e40e981eb1dbe092c329921700ea01e40d585cb2f7936e6bcb8db9036a49a61758c5d03d649a403c83570e665efa934c2eb04221974b1c4db998ba2f4c10795330ca603ac6dc4dc5aeda34546e28f3d195545c60bf82409e7b59240da4dc5909e37140e982411dbf074c8ff83c3030249a41914dc5aeda345462e976d17a607b41ea91709a2b213c8ff970b1a2a213c8ff81ad1b893a167428edf021a3d5a152cd5f2d7e0a926e2c3c3080e5e5c79e82eb2a760d5cb6d865d042201d400e81c31b8a5bb4be0c6812f770f0cbe956edacf636e67428db91ea95b6e399872b293a2c926e2c2eb07865ecc3b997152db63714688553b85d65e5c1e1807902f6057410883232db6180c32981dd25764d041d28f5f9a2637741158dee9e7b07ac107953b041a54cc32980791eb62f2c3958f3d2dda0cec7af4f5bacf63d6abcbd66f00de0bacbe057839d0a39f40848eacaeaf1c9c1924f5b9d0a5bb46dcc22b1eb534561e1884f080e36e40e982411a2a090ab8dc6df0c5a184ab85c1d307860eec93494bd06461bb4095917b2382460a934c5b707760e64aff91990d2e5c6a68acd1503a60f0c04a809d03020c8c19481c707320bb4aff87750c5a466433f86030bfe5e5a6dcd1ff24d20bac1aa87331b7206b45a682eb07865ec26dcd269109e36e48ff4f499d363d240838ef6adef5bdc6ee4db9835a0bac1a9817f06aa0f0c203816702f605ac0ae8323064e4dfcb6d906903be5bdcb8597571b723d24b8180e713255d5e10f8eb2ae17491c07d56f79b76087c68956dbadb65bdab59c2eb07861dbcb595269909e47fc0d69269189e5c2c5a65721acf65d5ab85c3d72d02456c8a896110336586c19f9022ad0316dc1dd83c3102224148c194f929fe1e3c09580b7064e1a5c1cc829aa5a33d24742821f1ea94a2e94592d105354fee19893faa4d306b49344bed97da1ce4a4e5269af925f3c8144d5b835a040268ac1d30786010c0209782909f5c2cbdd8d5b03865c8417597c5109e101493483570cba084400e807500de0bac1e18d152d021a04be9c1df0c5a0c92b40cd1505d60f0cbd987712e2a0c941438e8bafa635ca68ac2eb07863454b8a97b31a5a3a2c1d2968104f219a476d90c9044a406abd9c2eb2f65345668a82871d165f4e69581071aa549a6bdd84052e16356cb9097c505d601e4934821102fe5f4abecce191cda089c6db57d3878605ec19181dd04f24d041d28d2d9c3239b41158d2caf8b2edc0f583dd22e15c86b858d5b041e59bca998653109e5f24be98f85acf63a2e7458f8504563da26add1ff109e356c17583550e660f0cb908b4d2f630f7cbd8572185d60d5439983c32f89356eb908d5b109e47fcbe98f5307865f5463a8b4d07be1ce41b486692f62435486482ef2faf193c3aa57d5af9e0f5481d83692f1a2e6ab90d1ff2e16213c6ad967f17da5c841dd881f10461ff48b288e7230645eca44812b0dda2f9cb1a97d117b15f4e20297baafa31454be5c6670da53d4ebe58c4e9ab7213cbdd91ff080a5f446ad8f53189e2d3482a9733066e430ab99c3df1f9a066c19c8825123a586a7a9d7cf20a9356e0a3817f1ab65f3c5a683df0336207c4129165123a53fcb99961a9ab73aa4bdb82871dfa041c7a94d599ab635641d257d1ae16213cbe457cf83da5f2abe6c3df28fe054497b57cbaf4e2da2be4cbb717962c941ea978caf8f0f74a6457c587ba5ec2427c1ad2f751f7e3ef884eae430eecb3c91c12e415f0e18a83a4a7f70f5419c82a327f55f06108865d02fe0d5abdfc3dd2f595ef666f87412f595eeeb8582e290970eec1ea977b2f5a212c3a087fd19be460c0b297b98256060abdbd03b1d5208947f85171a2e25deabdad14129f15eceb899628af631ebca5b8916ae175db416d8c5d2e1607acbd88b7707b65c32bd8d70b046a5db416d8a4103a60f0c0c287c12f620bac101820506465c5409c86c11cea5c0abd8d76d0f8247fc65597b12f661dfc67257b398ba0f74bd557b198ba0f740f587332f5b1eb448d884d2ef55c2e16d81b52c925db416d81d323fe5eb4672970b0102550612386630cfa5502b85c2db0f825db462e97ad19ca32ac1ea81d323fe5ec411f877f2e161ccc48b87acaf63091c75f8ea90cc619f419c8cc70f5a14548da57af8cc6478abd6d76d05b6317465583d523fe5eaea3d89172e170eecb855541998e0eecb8585152a815e8e0208294ae1b039cb42970d104547fe8ff8a7114de5db467383c32f460f84bd584071aba5ea41d1976f0f755ea66f491889abb5ea45ce4105831204146ae57abaeda339c8ff8b9d05ae5ea663b97a787b65e32b81c3c3074a5c0c09f92baaf4b49cc06e9158af4732fc8ff8b9d2f430f5ca7a891d104a59928abc257059203748ab579f8ca6) (q (ReplayFast.packedGroup 6 0x41416d81d30f06534420387b729660baca5e832329821c3c3908795073e071412d817b2dda0d5c10286130ea627cc8ca83dd0b965e344c954b3834604141e182db29a2101c0e9951f0d621e4cb5c832929664662a8fc1d3078657fc14b95fd0646096c3878721030209041258653256e485aa68c1d305b60f0c1c8839307c20c8ca6091992bea52ceb53948f83020902a3dd48f080d4f561ea947aa4cb3adc818821b1ff93d6e749821d1d353cb621f9441009a0a52735c6030c121afa082c1ad26c2068c08282d70f065ea40d1810504ae0b5c1e183e3080e49940d687b70f0639ac7ad82ef1e5a4f5432c8213002e0074b8d959d281a0a5c069831723454f5616b97a5296549961e181dd297e5bc2796c2570ca63cb4b4a4f5b84ae4734796915729653cb61e1929b27aa077c14b4e6b84ae0f0c427cde907491b1e32c86c0820b06b40824211a2b659fa082c105080a068c1e195f504222edc3958b2517c2030c1ed95f68423041436383fd03460f0cafa87830422213c5cd8b69170e030c33482eb1cd65eec34093470c9e0d52427c6c7020a0ff4bd38f2c8423213c0e382eb14460842796c1a3078657d43c189ef13e6313c634821105d6030c63a86692f2e39ac32997c09cd73ccc735931a8d8f041420286c71326263c08281a304222d34592832f17360da486894d12fa91b1e0828405065e5f243638104909f0f0c38b95cd05120c92363c3d72a3e068c1e195f513de27cc63480c3042255043348369290a3c54376828f0f4508461e187172b9a1ab43538289064a0bbc3c086130c9e1dea082c1a30f060f0c082898f13262c944278b6905d60f8420387b7173619a436397a104225e6400b800d23460c940698b8703be030c3408df39e5a418a363c2eb2dda1b1c0b3815d1be65c0a427cb25169a0f0c19781ed1d66408c1b48b9b0e2e1edc8d18407170e0e44061884e9d67083ca68966f0ca63acc834822b212d213e1e190231dee0da45cd87172b9a0a4c1924105820a0a96bd38bb6820b213c0d183c31eb61edc1ff8f5305d6068c3c183c307be5e5c0f597ab01ce5a140828823074a213493282a4af57070c17583c313e631d433497a104225e6400b800d23460c940698c6903be030c3408f04af43197432985c4af331c841e1956b0d0237b4b8a52f98e66051c97c4f5babea101c1e583e1189e32d407396850186143c8cd484f865e5f24197884f03d6083ca99966f0ca63d6a427c32f109e55041b4873920da19a483293338c9e4ccc3aa571786d241baaa0c3d718ea547e0f6970c909f068c1e187170f6e468c3d284070b460e44193812b0302213c06e83d7033a207c41187fd109a063c968837f2a3e31a2968c0c30319213eb3d92d08347213c0d183e3259b0fac0da51ff877657ca0d1c84f072247fc1e181a303a652f4696c3231097550440d891129fd068e696976d18ba068c0f5884f23fe4b341f48cab2cde212ab88c737293955060958f4b8776460a0d1d76d1a5a317442783cb23fe5e9c5bb83e91956068cbd58ce48347068c0e9976d23fe213c69683c307220c8c0c0954083475db46968c5d109e0f2c5e992cd07d2069c0d18cab03da03acbd68f3b9e960cec79d52cd836a34b642783e107260e441e18d2d259a5c440e99199297a0a5c191863303a6481cb5386a9099613440c0824b091a194c90b867f0e164adab88c84f07c24b341f297c9041e54ccb37865307fe3e12b53d339002e485c0c0865304955a0629887450e165a9a5f6cbed16494b36696884f07224b341e181d32f3209029c1c7750f754b3642783e507c25f247a98d2d07fe41bc818821f066e3adc923c17f1f8d3f9e0bf85789a5b0ff4427d247036a491cbb68d2d1fce28f4520884f030a4e0c175820903fa5ea4bb7968117a64b340ef97bb2fb14e0e923976d19560f64696884f270647fa696d2472eda34b48ba8b769a5b0614bb69247109e0b545e98fe7056628f452091ff07861f04b8882eb04124624b8a85930f0a06ac309817f2f7634b2b88c7c105aa2f4c15a8cab07b2140c3d890d1122e246c1b4916511ce5c44672564987ae5924b324fe7aeda491c5208a3d109e3f9c8e691ff23864e0c1ec8cab05d60d5432a9680a7071ec4b8b89169fcf491cbb68fe716ee4e0c6559797adda5c2e0a392f787be4bdca7a53839fce4e0ab24c8230ff65aea9c1d2472eda5e845bb4fe7ae163f9cb2492472eda32ac0c2884f05aa2f4cbcb8ce506d21ce470c90d5270619541778754af2f491cbb691ff19560f6428187b1122e246c8b288e72e2353fc36986630f013f9eb85976d248e213c12b82d320b64344b2481a119560cdc7f3570ba48e1f02b5dc0e92d7546be34b91aea48f213c8ff924705ae5c2ab59c3290c5606041255681af521e143c38612a48f213c16b83c3080e491c3dd54b396d22e6c33494b2a6c345d459252478786213c16b8407035a5acc0e191ff248e08249b087872f514d86175971307865a041ab817b064e1c2c309899307be4d82b40c2eb07861cccbd997b11325491e42783c305ae06b4b59825723fe47cc92382cf0cb2084c00e807900de5c6c8e286bf2b3a1e1c14b97970af25a04b49cb692d264562b40d71122a25a02b88d4f52e215e5e3ae8183062a402c2cd85950ae9491eb59884f07860b5c0d6825700ea5a242fa865d0ca6) (ReplayFast.packedGroup 6 0x18b41944f5b8a063d6ab24cb3b2c92303ac10d71d1839607e295981d8852483ac0dc7c120dd41d62219074b03318cc35a5817a2e61ec2c0ac1c503860b2ac09cfb916491b3647386cca5df0ee434f88e925de1e2ac08d0671fe609b477f580f97362df427e9256b01b0b3c16580752579602e1148eaab0130c8cb7381e4b00f01ac95e580585925f4c0378e84b007470c0f25801a2a25c64b4957ff8c6e1ad2bfec1052ff745d459d57f984020b32bf2d7e52eda041460e963319cd5fde175871b0e1658c2993c787264d5fd634f8df0afe7140ca5457f18a565fbe2df84290a9d5fb6074850323365f7abf5c5ff0d695fa6bee97d482e705cc0b68028afcb06b4bf257e7afa601e416457e5820a5f8e8ba8ea4afc30bacb9d57df87ae599219ec3d92c360cf40cd56878f0a5a1abeec04900960ca2bedcba92d4e2fba5f6cbed17955f4ebe982ceafab4b94068801704ba55c4be9c2c90cb2084abe7c0c1186549262df9248af0703040618c289d0b5e0c742810702163c02be2c7390ed55f0634b87a28d131b7c3448726916b22d42b157bf8a661682bdec3ab07ed5eeebb68ce6af6b18dc19257ab8e661da28b3c50322cd5e161f4978494b3296452d8028a8a35b9ca288322ae4b59ec08084051ea93ee61ef915b22a23ee2b73c3230c760c9a0d2c1a502495936175964cad33093cb4c552181ce5484b42567f864a18dcb5254d1923a1eca400c08102290aae15583c529a25ed4bdd97ab076e030412797252cfe0b9cbde87a90d2e09d442296e7079e2002bdec24f076e168c8a296e6af575ed4bd557bbaf5a5ed615583c529a25ed4bdd83b70182093cb92967f05ce0f7443257bbaf6a0414bd39202abef039cafb57b5835a5ecab5fd6bf2cfd5ece8ba8b4cae9b4544b0d56e5adca09d2b4bd697102d22de09f974c85575db415541f387a60fda0f8c1f303e222dab92c3b7102221040c5972504dd59fe1db8325064e0724095967e8f5b45443d657b18ca6485ab3fd67f03155c960959724af43013497256c58b9606aa155c1052d8a0aaab73c2e705d621941ea8caaad8b0414b6281ad2dcd5b16b628c76ae9f0e04b3254d1a9a25e84bd5976d18ba1c8c66c85b101d65d3abd6d76d18b95eae082976d18395e86a6897a0af5346048bd57a1820a5db4155cce7183a58f44088849183a317412783dd01d60aaa78fc6a11e3d5cc62df84d4aa87172c0ba81aaa9a306b4a6897312f42093c3918717020a0f74bd482eb07c25e9cbbb881122a2212415387ad03d6550abd4d7a717365ddc5b4881122a24f52bd2c3b72c265a0abd0d7310e4631b40609613102e1fecb3d973caf330ff477f5731820a5c6e59d97a717f15c0e32e8754a9a306b4a684803a282247209bc803026d534608286ed2dce5342b7ec7f72e791f363e6808eadcf04141ee96fd2dce093c060963d102e211447456fdaf1a2e72b73d7a716755a9eb73963cacff5b94137554182f60c8aa8fc2272055534663b8bf92dfa16dc1dd869f1dbf206c76f4ea5ae622e7274ec0c118693a4674e8e91044e3a92a65c0c1167553062c28550a10f16642c585509d0f205c42282728fbf043474344b387ba07be8ad9684834713dc843410583de074c08281a32eda1f7c8d1832919a204ac2da80c325a2205c44e84b30d2e5982259c10503461f7c25983c30f861e8aa59c25705aa0a5a3efc1a30fbe0f0cafa810509661f0a3efc105036a5db40d18a3d148207bc0e98cd10fbe1a5c353956b2586317416a820107d64b368e6864d04854b0e28796248fbf0414bb68cd1018607bc0d1850f0e4633642d881d307861f7c191812b027e4b44961881705aa1fec8438c5c8fbf030c28781052eda07bc17595ff19560b5462e83d524d257cc1bf80eb02261f7c1555269902e1fec843c0eb022512ce082976d03de074c0d1871723460ca4668812b0286143c2da80c319b24b4440b889d19a216d40c08521093212cc20d841d23c2331a7add13b022d0e7e1cf8ff929963ac279ec0dd02250e7e7ad822304523faa0f7c39f020a068c3c1976d1e7a07bc17581b5030a580c8c2926883df04141cf976d1e7a2f4c84381052eda068c3c18345054232ac51e8a41036a06148c282e7259a468cb788cd12d6e030c2da850f01b6337c1ec874128fe245c48c891b0ffa216c3fd818d022e04ac017808101125b240f752cd83461e0c0c2918505de0414655871719ca0da43348ce519561f0c39c90d52fae4322843c10505c60e7a79ec1b507d60b8a6dcc06b00de0b221cfc39f03461e0cbd48db89d67059ca814db9820a5db451e8a41073e068c3c18db9068a3acc6728f3d2de206d4b5b80db19be1d5c3e1873721513cf6082976d19562f4c0d1839f1b723acc6728369020a095c0d18783078656f48c28317052e1e4c8374eb3995628f45208783068a095c38b91a32de233440da96b70a1e061416782c901b6461432c8cdf05de14843ae8741210d36e61cf810525992dde1cc8317052d0e7e1cf810503465db45e98c5d1b723cf465581ed20460da46728717234633442878521204d0e7e1e58105073e0fa4bb68c5d2f1a2dda3cac1071d550e7e082976d17a632ac62e81ed1d6640a2082c1a30786041416d81d3073e0f8c12b84072982466414b82ef0d5a1ac43c9832926164ce416782c9004656721cfc3c30346))) (q (ReplayFast.packedGroup 6 0x5c345ce574785360a5c0259412ae3f008400980d2ae2f164426b56bf8e2e170cb3f56b38096012419156198e721d0467f5507b05632aa382c0c118391c06ba688708bd31c142f48700a9532e6cbe797ec9ec75fb4bbb4f0f9e1e3ae40838f62a3ab0f4c3d847cd85921a343cac2010d7d0aae77f87951ea9043e4218274820b043cbf283c50f060aac08281b5030a0facbb691a9183a290406091d52fc232ac3e694a9116e5afc17696b701b6337c3e181052eda30741db80c12fca0f14a3f89170ffa210cba59613065233640e492710d2e09caa54d7e50e2e1f0a3e6c10f2eda0aac0da91d52fc204146558217183a030452083eb2fca0f143c18185235222ec66c9613102e21143e687a5116e1e8cb5f85850d2e0bb413996b7039206ac0bd83288f9b0414bb68c1d2fca22ec66c9613102a22b440b87fb102222c42d880c1147e28ec15583eb0dda1c5c6728503122a045c06e80e101ca036c66f873b0a52158c2a08543088600f409787cca3ab0414087976d183a030452082ab036a0facbf283c50f0606148d482e52c32043c082976d055606d4bf296b30f8632ac08282e5183a030415583eb2fca0f1438b97e907b2475428185c32a0e52a2b59ccab05ca2f4c60e80c1036a5accb8b8ce4ad670fac1e287170f4a5fa42e191d4ac330bacb0c93272ad65afab55c0c11e19123e95e807700d6123ab3fc3c52cfe1ea2b52cf731e3a041c7645649864e013c192561985d60824b768355034219541664ee99dee0cdc774561180860902a65c2c9059e521673592aca8a306a48ca96b6a3ab14842818f009ed314847adc5031e4d3c1600b800d01a934862d8891483b70304bf6410f85560f8cbf283c5021e0b640ed82eb2c2e07f40bf817b02d60d54ac293b9064d076e15597e5078a043c1f181ad05b2101c3db8f050f26076c3c18de923523d6c3528d2107320bbc7b4861322ea264a7b4c20105960b248dd864d01ba09248ac809d0a46603a690d7e5035a58646904f5b820a3d6c35b41db83b65aca7adc10501ae5e0c3468f089e0b5f947718d219a425ff2741c023002a0342690d175171e584cc008810996b55244084bedac222042087c10505565f943c183c507c6043c65a82eb035a2fb4b3f870f0e421e4c78286a51d0603046904e8385560f8cbf283c5020a0bacb3f8793080e1e0c65a983f035a354c74182b12f2e3bf4592821f1e293c2e1ef819a9e0b5e0c35b8d53264d2fb608282ab2fca0f141f1810f05d606b45f694cb2f06170c3d387a9080a1c3c39097971bd2082499380c113a92fb608282ab2fca1e0c1e283e3021e32d4175983f2c3259240d68bed0b861e9c3d484050e1e1c846f48eff1cfa4c9c69096a517ce604cbb34d21967627541049796996b0baca28813f02f6034496e83570312097447c4bed820a035c29085031e39043e5f684052c9204140d682ab07c65f9465a8793021e03048ea410f820a5f941e2967f07320aacbf486971e163bfc6908f5b0d56043c0a1964106521a1c0e48f0504e61d9c42095491735043e0828d21021e5a94c214f5b820a0aacbf48eff2fca0f14b3f83990d2e3d6c0a183290c6e1adc2ff868d2d553d6e0828d212e3e043a65acbed080a592408281ad2fca0f1465a85c30f521bb47ad97cf1ed20304607948517513da60608d209eb75f941e28105035a0aac1f18f691eb63bfa7b4d7e5078a170c3d487211dc604140d682ab07c63484c218f5b1ed25a9610f822b1dee4d1c7824f69820a06b415583e32fca0f1473e810f073260fa7add7d5001a04fca288399257a5f4a65ad7e51dc6041406b97831e0e3bfc69097a510221a845c3984119693b8e1e287230b821ea2087c10505565d1c087811701ba13c4c024d21981e2ea41b48c3297db5f941e281ad2c923d6c77185c30f4a1bb408296a501825f940d69649078a3d6c77187a705560f8c203983d1e2a0aac6908da9216e40140858f69304a2fb2c1ec1052fca06b4b2483c51eb63b8c2e187a50dda1e9cb5282ab07c6101c45d983d308608ac10f8f33119e3bf2c21cbcb164a2f9c1ec96112ecd60f6b2497e5035a0f147ad8ee30f4e1aac0408da926c208ac10f82252f6e4d1c80d573f843e5edab8fc3b72f4a204440b884504ea09cc1c082252e3d3b8e08280d72f063c54082978301ae5f9445d97472e7e1484793810b1dc53d6eb2497e5078a04147ad85c30f4a1bb4b5280c1307952163349484ae8f1fdc3fc87fd2eee5d1cc20c3df2c2160fe0c09832b07b5f947ad83c50f4e1a5c28181170ffe23ac368583b80824e42087c10f0fee1fe48ad87fd2eee60e61ef819cad4b303c5d48c330cd20da4a424f5b820a592406b97832d4a5f9445d8f5aad4b303c5d48c3306d23c52b24c105035a5f941e287170f6e5a941759649020a5f943db83c50e2e1e942e1978301ae3c440d697e50f6e04141e287172d4a0bac3d285c32f0660e42d195cd0d2e553440b884504e608945e597ed164960e60828b3b2fda303ab24c1052fca0f1438b87a50b865e0c45d96491eb73d6cbd25649820a5922c1bc739236d47566078ba91866140c8ea58358b7e13742cb8556b06760240228322b0634544a3e582fac6630c2c16c81122a21eaa754c2211d515a96b5283250c621e02c15c3d92fe560a62248492b04f0f341f8582584360acc81d58238c62) (q (ReplayFast.packedGroup 6 0x16fc35781e7086a483c2cb84d709e21b4279ed1bf0ff204145ae82570d2e1a74ba391a7052e2e1c05b804b29f2079c40d86310c7a24449e28b8f0b7e153c3be85970b32166c26a88f909e23cf4164577383021252b90c285020a5c846508b9d07665dcc16b8c351d3a072c074850302261fdc3fc915b108659941c0826eaee70414650820d07c2101c1df8c351d3a5d960e58f0d0e623ff2b90c2852e420b5cbf1574da2b660e2b90c20d07c2101c1c483bf20de08347528fb924095bee1149064a40b0eec0828811120a58f48c1917b061230128cbd1bf1abb245ca7a42ad87be5d42142c1ad050a3572154c2ad07020aa2142d205080a0a14483c6c321a10a168cb89070509596e3a6816b24d635042bc4285876a2d3465a8284a40b06b49025643820a596a902cd5d232e5eccb908907877621648c1830922f60f24482485990220f268a89600850b460c184917b041f5524482420d820a08341078bc317de2f2c1428bd306be590c107828517962f4c0828bc306be606a0f8c6f30df607c2142c20f17de08341df8ba92c7a20448ad8bcb2fbe4812107c20d074e04141078859050a32fc67383cd07e221c48a88ce7079a1ec2142c20d020a083c1e48859074e5bec63f8cab120e0a141fc88730ffa45948c1917b06161f0480256fb841a083c0828859120e5becb21c7c12c855cde291900cac8704141e48285074e4014b219183061645ecb92d77312095bee0829532adab01140c1434187b20d041a181470e661d0466f85cb25ea4c3c3bd877f0dc218b43974907ae4a083e1068105077e1004107820d077e0e9c4839737181e5bec0e580c11022205c8ad884504de0e040d696d4ae6f08341df84030802241c1b0906e920f0414602963d1022456c0828c7f035a5f7c5ae4821a306401440cc30b22f5083e6508cbf06c25d92106c105041a083c5e18bef17960ed417485b71032241c5e9835f079a609c410887110e62f9c43287fd22ca0934b3c963d230653e48bd878f2e9a2ea2483cbef080a5cdc5d4890724095cdeb198bee920f2f2c8df881f2fbd20661078bef0b6e2f2c0828bc305d20ed440c8bb707aa5cdc5e9835f120e2084438887317ce21943fe9165049a59e48c194f922f61e3cba6c12b016e5d32bd2c3b30b6204d40c7574d8dda5d32107c20f0f820832ba6c6972e9920862db813510415e5e4399826af07194c3be57778d2e198cba3877ca37f0eec2db87fd22ca46fa107c20f035a5d9e8ba8b9caecb328461a8e9d03963bfc3988ff2841f0834202820f035a5f8cba5d8012e85591e1eb9646ae870eec2db8811120a46fea7c91bf0f1d083e10782e32e4b041442c981a841f06b4106820f2e4954eeb118810a92f16dc6acd49728f9083e0d68f53020a0d846ac420d820a083c5e18bcb17de5d0cba58bd306be0834a9d574b87c6101c16b963317515d0e107810517862f2cba58bd306be5d0aba6d835053a10d421981e6ae97083cb9bc1ad2f91083e10797bb020a083c42c820d2a7631fc65596a7876a45320adc15b05ed54ee0829533076a434c37e964323fe54eab21d773102158368a68ce4aa770f64281914d0f6242dc6688cd9122e148c3fe9642aa675c7464451df8c9e1d72107c20f07c6101c16b953a841f041410782e323bd4ff611490c89f9b014c9fe420f841e06b47a94f858ffa45948c1830922f5083e0d68fcd2f6607b4bb2903b0102083ca998f84a32f04146ac4fcd820a0d840d68d59987e5e9c5ae420d8dda0834bed820d0dda356460796a7197d3566082820d0dda54ec42c8d59194230d467382e903960ec41e683f1232e0c3a6acc10510b21bb47e683b505d2356460e960d22f554ee0d697e2aa63072c8024d5983963564b1e4fcd820a3284b538c04903304145e18ba9176e2fbc5e582e9049e0ee4b1e83d510313566a988814841b1bb4082820d036a35647e68bc317a62fbc5e583b506be0f3494c4fcd820a21647e68ca1197e339c1d983cd302d3f36082885907d6095c0c286ed20de54ec70c83b5074a1b8ca25812300223f34a0990052e9640ecb9b914d19555d2e15a90d0ae6f0cfc10e90d521921dc4b99c62d0e51356610682e31ab15c3605b84d8aa7732241e98c89294b0ebc94cd7a907e1356610681051ab204148efc85920dd35665e18bd317960d7c837485990b231fc1b58caa90b30d841b28c88841b0834155c3e305ae101a106c1ad041908468ef8310841b0834be4824d0dda0414b868f5304220f74bd38b5d076a5292108cc3f076a0ba41ec929922f5083615584070dda0414b9b953b053a1a5c1068bc317de0ed42db879104222412106c69703c60414b868f531ab2083442c81ed2f4e5d2a42cc6ed187e2d34ba6836105d20f648bd83a520762414a2581232e660cfc42c4d599ea6041400c944b074a5d346ac81ed00d654ccbdb574d987e0d8470c47198e32184aa9dc0b70dda54ecb864d599ea6041400c944b1ab259bc1078f858ca63e12b9bc105050e504c022800f0022003410680fb28965f240828f532e6e35660f6974b01ce3562ba5cb5d06c240eab9bcc3f06c2386474583a4ae1b31dc1ee970c85571bb4082839307960f941fe97c92e8e1a5cb868f5305560a547a4c0b71dbf16dc1dd8edf29f10aae6d49413008a003c006820d01f63d2415581ed06c230fab86cc772e6e) (ReplayFast.packedGroup 6 0x3e1443c551b87660fdaa83c1c10386090a8e8c74d0efd241e36190a4879306b43e0810502c60f2463b8c3f18ba0ecc1e983f710e61ff48b28f8523a10f260d68105079254cc65043c9835a0f7448383b32a0e0f2467355079f0a245c3d84907835a1f0448351d1a30645ec095830b200a08e40c14e2b8b8238aa8d7c49909ee13b283ac7b7080d084609a82109ed3075406782989e3f01040694bf985e20d5a152c90510220ecc8c1830322f509a613482a517f1303e1e9836d07e92fe60828c1d180a21061d9914c854b09a40828c0507662ea45fc82a507820f8c16c8841181e06b40048b3b0f6e30cc690c73923a12106be4920284d321041348d209df70d7c1b38c9e997b0db465e4eed8b964c3a134d25304d11a6e28184e884d33bb44208cab07b2041464482690f861d7c34d4eed908206d45fc8efb1dd93c6604e81829e2702640c14efb876e0f4c1fb887122a253f439997ce9ddb21045fc80c104d20a942818eed0b861e6406b85211e3e3342776c5030f8607f40b196032a8a0e24399876f0f561ea48d7891a8d37140c06083b72fe61ec434d891712361ff43fd91ef11ce55340c581170da615fc098913f09d109a613488411a430edc8a68bd2857709ac4324269908209a492980c1076e3344b4b958684d321040da82bb054a170c7b4884117f209a492983eb0a06061477d85cb01b63bb406e8d2119b13bee2818cdf2ff61c543bd96a90a46526c83a8cc6857721040da82a50b863da415d8269876e210415282692c190bf622d852284d303041db81052a5e494c655950706c60f64b8c8697122e527c3d0884310aa09a4376951a857721045fc82a51ed20bf4bfe925305753bb62e187830e2a14ac3d093490a9d0aee1f580c11956140c15d80db2ff6337c38a877b2d52148ca4d8cc708863c6215dc2bb03423bec78983371dd95286010801301a14f962e193e485fb21045fc82a51ed25ff41f583b7020a54bca5083d305fa0934c0080db05a65fec8e287152fd21dec339875ca94304141db952f2ffa0fac65583d93002036cbfd8cdf0e2a5fa4a50877b0ce609343ae91c505a5600697281a100925f8abfec3eb056608d406d97e92ff7494c6558cdf19b20f643a096132f03200c3d951d387a65e020f8c0c103e13da68e980d701823da2bd4c38b30195d8612197a904915a4e38a877aa3a721040da8bf903fa0a940b196032a8a0e2439987a70d2e140c8e987aaaa5f453464453618e960c028e8c3d906c60ba4b0d949d293e246406e824d10b647441644841908206b49b04841854a2fe4bb0884101ae030416c8f02908306b40828841295345d45ae4841835a03043db97fb10825a4c1b194a89ec718ec02581e8908306b416c80c12ff6170c1db87b71dfe5ff4b4994a93002204442088531ec61edc39c83d9293e41b4a9787570f2645a2bfecddb07c60f042e187830302012475592e501a23d5412e810b074a4184af584cb0f515fee16c8f0303fa5fec74f97fd25c95fee0fe839904ba585c068817f2ff5603e3ab8660b00b1b7c3aa5761835a2fe415283c100122c9406083b7300a0e040748503122a044c2d187f92a6e210cbb0580597f20a941e081ad00126014592571b8b6a5982b7ec6972a6d5a5e2da86a12d2d00261f1800897f35bf45fc971a85fb030417e53e58d561c4c3d043018b861e9c3d286a50d564f9217ec30110e658540f8c1f105f95bf65fc81052dfa2d7461f824f2a430f6ca90580581825d6ab7ed6fd17f22d340609804aa5f0f043d486ed2a3609a4202952eb00b0f7cbad573d8ca2184ab7ecbf92cf60f74b9e4bf9adfa2fe40d68c1d079e041460283b322955ff604c97fb80960902bf4c7150f015f9638a87a0afc701040c1573d849e0304bf187f92e795f8e0608300afc3003407f42fd81820edc17e818aadfb06b408296fd191230fc1db974d879e0f261fb83c910e15bf60d696fcaa870fa4aa156fd87625bf48a68c5cadfb030412783dd06024f7648b960085fb0c1417e93dd04dd07c61d881f0ac7b1b7cab287549d3b17043964cbf87ba0f646274301876e1ff442187cf03160c0413742a5ac7a06d4bf0963d173a3a7415296fd18ee5f24bf68cbeadfb039cba696fcaf935e2c16c83df3072066c06e81472f923a7abf0d6332c7a5feabedc6ed22d15f5616597c98732585ab1ed63d186a06b4be457cf82c65512be4d25319cd5eee2e58175261d3e161dd8f84adeb0bc4b0b563d835a0eecb7a81f310e61ff4b1e982083e3204440b8865108a07c2bd4c0452a8d07c61c182fb04dd02fe05f812d03e15d3e09681310fa923a643689110f150a9647482a5036923a65f785b7175255343fe8873020a2f0c1d981ad03e62f4a152c20d17de0a945928ba92c7a205c422881122b60304ba788e8aef30f7cb3242a5835a2c94bbc82d705495de659283bf232e5c861528b24841b06b41065643a386079a106c20d2ecd481612b91a7052e3cf60258ea58c62079a616c2f30e12188a142c0cf019a00a490882f102ba5332106d721080a083475296432a9224149e28811076a04142db9633240a460ca7c977922f61e3c616812b016e1bb41858697306a240c7f9420d850a095cb908405080608341f081050f76465c5ae83b50b6e46fc4728f3d0f1e243c8a091ff230653e4bd28b87025602dc5c791a7052a))))) (q (q (q (ReplayFast.packedGroup 6 0x230e08288c318fd3cb61f58185264e5e441d24da184d207540eb8105017e0b54142830f0f7e06141f58e010f32393412b92692d6e473408c8c7711c21ca4091811f0f5b02fc13482d5050a1efc3d6823d030531d6b0c90a89187210465547ad849202742918503216e412c7ec9111222e22cc7d2479987d60b540fe91cd2386134c0ea80cf270a52ca269c3eb05aa07f48e68e6b04ae3a7c07c80f70f5a00a408c88e0861f02fc1f58185050a09a416a825709a61e0c1d291a9061e469c14a86a703aa1eb43cc8795a42a1e541644799820a06141f582570f060e9463a86ad0d4e1ac48d482d501ee5adc25185210a0631dc09381230c26080433991cd2bca19543cc8e2b2232412c7ec911121ea3cb4461845f21c11eb61f582d504ae07f474f82f10f5a4732187c10507d6095c6d082d5061e4854164820126ba1a9c35f557b86be55ea9aec2d504ae0fac16481850f060e94a5981d5046208bc9ae91a301a6007ca65c2f70dce1df29aed44b2bd6048c0c1430f9b4206141f582570f060e9417382d5020a03749ae91cd238a0bdc00892c12bea1ac48d194b324e21bb43ba81c904920c3cbb68c88861f020405b850302221fe43fe885507665e941878cd906be32e29aec0f7020a06141f582570f060e9463a91a905aa080493494b30d621a9c35685210a064b0430984a3187e403402680490dd2532c3ccc79926b9532e715911721c23e9429f8e9d8616326a6d0c18507d61e0c8d48257074a0b540fe8e9f05e2473474e87ad9cd65ada269c269017e0a1416a81050f5a39342698269017e095c16a91a707d636843e6c7cd242936863e08269017e095c16a8295234e59b412b818507d607040ea96b718ee1f040eb82d523021aa48e68da10c25134e13480bf050a1eb426946e38dc61df2934c0f901ee0fac0c2825703ae0754069802918ee4602269c0bf07d6061413482d5020a1f0470084d31c9b282c5208a71144646fc1af96d09c0338048d444d38f8202fc13482d509a659b2141c3eb030a4b0429085030022075472682832965134e05f83eb030a09a416a82571172033c06684d3242a0b248e2959d03fe532ca598029264e08bc091811f0305134e05f826904ae0b5406788b90f820fac0c296b7023231dc8c091cd11c20e740918127023e49a426084d326bb06a42d05269817e0fac13482d5239a03e43e094b31b4246f63e091bd241a1d743bf867d047a148c2818ed31f4a412c88c90f526ba3f628dec5cb030615d404e94549b4319cc32a877e91c30fac0c29327074a1afc6ec86550cae068473d8e3911c236828c0c25704020b1430986a9285531de3c282f507491eb61f582d504ae04140fe8e9f239a03dc8c08c77234e0a5434681c103ae07543d6518194162904b538a70a29721e43d84c7785aa095c74f80f901ee0fac0fe91cd030a3a7496088b91cd6471465f8c769d3b07540208240997f181430586be98ef00a4178978898eb183401382f6931f007c00880d28f5b58a40b99544850b02fc13481ad18ea0efc00483e3020a0a143dd87ad2951200e24b85a08f5b0b541d987ad1006552440897351a425b8a401c3b316d22e6c5c383d90e725e04af947ad8d62468ca5986ed039245d41d98b6917360f6417483630e720c3c3d68852850b31d41df82d504ae04140fe97c91d3e2d7406e83b3050a2e1c061850f2be6205c3fd88e702220204ac282410cc6075436592c123790a161df800905aa5f241f181fd239a095c74f87bb16ba0ecc4c9898f11721ac48d191a7016e471495e872d050a01ac0b4954503061ccc09587ab1006062a63ac2d507c60efc83a8c752e965d9a63ac3e3077e0b5483a82572f923a7c5ce974322a247f406e85030f5613bc399954502d605fcb7f867d2b0930fe371944b2996004496043c9a9661e8c8fa81d70dc63a7205fc0bf07925c82142c2db07c230fc0ae8167050a0a6c14c81d52575303e1d48c0e987f31d41ac835704060e6461f4c75a7721d4c102835304920e6404a8c3f850a0a6a1e4c0bf036a09a416d80bf2cf604043618f5c82b30eb41fb41558766561a05fc1ad017e2edcb418bd2817f02fc0d687c3079100160ac800502a90f2605f81ad04d204141e483c72bea31dc61f8c7518ba31a41d99653181d31de0d682692d2e0f2251dc3ad2ea90f2605f81ad020a0f2461f8c7518ba31dc42cc3ad233a460460743c9ad0604146448ce519ce0ecc8ce8251120a243c66c915122825f1caf9918319be3344095852b0b7e154c2a892e125e902fe0d68269020a0f2465f80bf187e313c62e83ad06be0fd4438887322a21ff48b2947f2dc25e946388c6d0b7e094c63b83418e2a468a129d18322f604acbed40bf879232fc05f83ad229502fe1e48cbf035a09a40828c89076602fc3e0825319a25f3caf94253878e1ac49388cd910b25e92128d7a523824f1205fc10519120ecc05f83c72bea49a466840bf995632fcb008ce7020a322417483b3147e28ec48b89190ffa45943e78f8510b653e48c1917b04a2094c05f8340879306b4bd683c9035a09a41ee9683078e041464495330d6249c466c97e9af4a5f3ea678810ad2f0f1cafa95332d070eb4ba65587af4a5a0aa99c105191233441d99269818657cc2879268879306b43e083c890f30eec43c490783aa026412543c98792241a43cc917123e) (q (ReplayFast.packedGroup 6 0xdbc1538ce482ab020c05f90c306d60dbc6738ce51f0a140c48b88e5010f1eac36987330cc61dfa041c11f077e0aac08f81ad041a49a404180872f66143c05f83dd2f1a2e6c1d995f30cd252ec40b408786262e1a041c11f077e06b4106957b02aa021c1f08082810f047c1df81ad041a49a471580872af6055405f8f5326ba0d841864083a4d238ac04380bf03de12cc0f88225043e08ac041825483e338ac3c181051c2e3c540f88c9a870b140c85b438387663482189d7a718d10836abd820c854f047c9348cd10a1e0f1c7158cd9076657cc061881710361fec08980dd1d3a06d41f580db2d96337a0aac3bf2bea02fc0828e2b2bda06b420383e3010e0ecc0aa81ef0966204440b88151092239c42b82a71f2e5e6402492e726710a9e1b08225043e08ac1538c4e861b57d471584b303de02fc1d981550e0a205437688570f460c34147821b0f0251d477c42559c56021c04083b302aa12cc4088817102a456c42488e710ae0a9c5a683df2d92066a043c15503de204440b915b0ff6045c2878be718d25a145c34083acb638acafa878304ca0414095818111d202fc7158cb90456087c1128083010e0ecc0aa8811102e20548a0915b1092239c42b88ad054e27b44f88c6918da2d3463885b50a520f7c0cd9839029621a406f87d1093609541c282ff0a850a9e1ee82a705520e0c08583132c1a1b3a65cc1ef1d01326e71595f5017e326c0f78ee6993735f40408783050e4c6c7c5821b1f260d240c141ef82aa030c4088be718d207bc5c348e980924afc0f844b382aa04d4259470582aa0844259c81118da12cc5c741f1a63601241788144823f041408f83ef03e230141d5952e83e3210408fc105023e07c464443018dea326a0f8c105035a52a208fc11f2af6041405f83012af607c405f8105039608341e09361200a0dbc0d6917517350bee1d88267060e0bec474411faaf6041405f811f06030b9460e87052ec9047e08f81f1a2ea480a08fd57b017e04140e5820d0f060f0471593611b6a0c047fe83fd200a06b41b08b6919720f7c06081f1026a3bd41268f91074a012408f8144860302fc0e5810507824d84af682df200a03041805361a8de548c3d1430187820f843c18db51dea46a406b8e8326c20c040bf82092e7e3a62b06c6ed2f81083610680bea6c30f049b0830104120d62af6c3c107c241d2ac3c3c11c5555ee10b80beaa671d142988572aa4314cc094839d0b414a7632d929c8f9f093c1d887ce862304ac188535d87060ba45b49521189d4be61f381fd07be585c97c8354a59b0eb48c35269878e57d243ac2e9079a609c43a8342850b07541425215878e1c1c3d251bd878e0e928cbc6ed26d2165c63f5183816231fa8c0cf85103d206640c91829f4b148c8444c7f8b7e137463f84da9e5b18e43964efb8c6e1aca74ed53318b908461d982109c9b18e4995421184225e92700c0cd05393686010801b01f5199633286d299fb007c00c80fe997b058c1ac4c7f8852148a63ac6f919f930fe34b829897cf31a41ed8b8691c30eec9334285819e0a52134c3d12e520fd208cc6e90a660bda05fc119017e0a1461f8bd311c22c941ef8269078e04145e183b307ee21cc3fe96792f4a57d48d1891317cd30fe4708b2504d204145e183b304ae0b5c4618cb52cf123860d68bd3020a21045e148c3878e1ac4ba391a2850b046405f826917de0a140da8b2510f30b5c1df9196850b04645f781ad020a2f0c5e983d310f247545e94119850a04640da47cd8f9a322477d8c7e8f9b1f3477d8cbc8f9b33941b18caa8f5b0bcc1aa479985aa07f41f391568f2b0b540fe83e72399134e1e99816861f14d4375424585d255ea0b6ceb71e1a04348444119820a02fc13482d5050a04641d383c702da0e24187824511850c3e1f582d503fa585c1aa91cd02ea4c12141c09d0cfd0916c0d952f06c658320b6c0bf04d20b541428119078e0e241f58257048a07540b6830f242a0b241008231238a0a0a187c0bf04d20a1408c83c7071209140ea816d09a602fc13482d5061e07541f591cd1cd65adc46180f90f8206843ca867d0a46140cb774795834247143e082490efe060432a875d0a6646f2269c3c705aa0b141e4c7c1214905b616a830f07d6095c0fe8e9f2c2e4734735816d2d6d091613480bf050a04641e387c1048a09a2187c3eb0c0a182c35f981485071f0406d875d0efd091616a82830cfa0912141c24b013a0916291966a823309a405f82d5048a469c18782850f8604643589748823309a405f825705aa09148d383eb0f9a041413480bf05aa0a1418787c304ae091414a81d50382134c72681d707d60614b5b811918ee1ca41418123023e1eb40eb81c105aa4604b36428387d60b5412b8f2d040223848e64245830a02fc1f5826904ae0a0c3c183a523520c3c14282d5020a1f0cafa83c90d4e1ab4af682450f2a06141f58783074a4b042908503187e0134024900d1f4a43843d291170a7e170474e424587d60b540fe84d3239a010435f864d04890a0e142830f0f7e02fc1f5818504d20b5412b8e010f3231d4a5987cd2966041416a8e4d030a0fac3df8e0104ae0a0c45c80cf0d525adc63b9181259a184a63ac10504d202fc16a8285061e1efc0c283eb1c021e64726825703ae368490a82c904023cb48e291bb05ee048c0d585cb18ea) (ReplayFast.packedGroup 6 0x47a61ec9608a22f16fc2a750bb8a22145c57c5059a01a445c18390b6a023433480e821920b132e63a691f2984b430c61290188087010c2e886310ee6430c80c822504323b6482a9095184f18bc3158677307613640d98522808717443b9863119721a7434f90c32032086482a9095008630961128ed8808719e431786770ee2193c03793bb0426401c021874d05ae608c2aa8c27184a300c2db8529026a541265cc5d10cf218ac318864f0ee6078c72a9011217647a410c8ed9209e42340378213200e100465c51e9a022089485d50eb877e51ea2e8c7730ee219dc318862b0c5e19e42e890eb0c2a1d7c25290e9225647a487486fd218640641f7803f2806073a8f4d0192256430c01f942f23d2102a875c1b330e21a741f7875f225e433480e90eb060e00fca01942eb0e32f545f085110a4a4432959c69d224917463b8862b0ee619e431786310cee17440d9986b17ca2f6c3af851b0a0e4034882910921b642c43508307083a4a5495985e88ba319e433b87710c561dccc358bdb0c5e06cc5f785110ba22fa42df85550a9e04ac2cb84dd016e61be2d59793aaae06322e8d86b17de16945ed85110a46136488490db0ba202dc29f9793118d61b62dd93170bc961ae1e087a2b0d316e48b4432b8786074c19558678b6e173c8f6917aa6df55fc359878726dd61961d785d32c16231c46891650fc25dc43b183f4b0c70baca1654df875e1a7ca6f97bcb0c31edca9b585f8e2e604ac2ec4ff07f61b4447388caab0f1edcac3585b8ca211421f9c3d307e561661d4836d1d39615e352942a8e3f1aac38f87a8b0ab0f7ca6453798b9a4de2962c24f258a5802a82d3c50dfa5412c29c3b3031d4b462da92d0ad5b0facb56574582865d12382c3c70e090c3e17a830eb0a30f7c7a154adb02a52b2a4fc3d9293d383e2d48e0eb09f0f646225377875a4dda63bc18718ed366e6cd85d2af235e44b3b984d9d8611a476a584b87721e32c24c3b70321611e0b5888caed7050cbb55845870e0d5ac21d47f16c54e5e0e19396a6ef4ddc0c8540982725022813cead0436409abe7c62f2f9d60f6a3e8b66b05718e421f5825918e1752c10c017001a0342b34d6690ba945ce268917286a30d442b9581b84c21a52c0bd08b1d5e08ac8315799af223b0cbcc8ed4b0270f143d454aba9562472b04d6090ba960061c8838706495ff61e99278af5b0704bd657ddafba4b02b4ac39905d65a52a49c0d303ba524cb5953c98a5e4f22bfdc52f02f1188e1778622afcb11b486d564d830a5932bf0c5ab12295f6ea1e828709b15f3e026843caf830f0c0ee96f116ee0c8abc8d79121c6118487b57ad838a0a5abccc45f1d8d5e46233846d21b15e261d781f2a81314cca0455f582d65bb27c8d5f51f222a62bb3d23d086e3f4c31c8328aecb3ab410f9026aeaf18b43188324aeab18bc21e574b8e721d04670515da2ba5ef2ba4c3d326055d0e8f6878cae7f3f24860833f20695cd61f083e3240d2dde1e18b76ae430f14ab587a8adff3fdc814821b1d5d5bf62e184d4adc70eb4ac556e18382070c12356d78ece44faac8d59114ed59ee0e0967aab2357e454153c985da4f22a04c2ed281109de2fa9590833309dc0cc56d187a20fdab65cc572be62af2311c7110c455ad69fb85510642153ab50c00f001a03eab4fc329064e0f0c0f2567d878659f2b4bc7fd03215a1602496b4acf7070c12056798ffa57e2b3bd0ed2206119c764566d8c6a10da8b9c6352ced45b68b69173164e0d9c58e566b80e2011404f5669903a066ab29c2770335457e1e8915eaaf70114b874e91aaf608ac1108e90ac1b06840c155f58a26141454d4229aaf657d410e82291d4557d674a82231fd955ee8078ed504364132a97c6390e4d40ae0ef862d2bf93a6ea979023205608ac74d552faa5e3ac41108eaaaa5f088c10f9064a9770bb409c8128a96b05942ba4ee99dd23bfaa54c07300ea5bb2a3cd64715b519b68d4969f074911ce3368472a6c30da485c535d8c0217d439352058382071c902532980e601ac0c15303875e5a84bb852e783a60902902c60f0bfa5d5a901c5d5235b20740ce517386e20d945b5516d963e2de41b48b629f2740a419b8fc09f2314345ea4f8b864e1b7c7a9d6e72dad3c561d583af156d3be699496468e33006400681448e131c2438c4ee7abf220f4bde4e9d87a645cca644e878b825f92740c0c90d423a1cafc46cd8d9a246a68dc58d2dfa078a61fc3bb0ffa4594a7c8d1b016e30fa108c6f9042135f68d6878e86231bb41884ce582ce081c1ac4cb986960ac264dc533096531d631d872886030c0463a8ca086031bdc1804c6d80664c0a42bcda110ae184a634c079242d313e364908897cf010496049f1801e5f824f6c63703ce23a6007800d01f91b968ca86e50b4122b610c900c90af4adc01180fa902b0bdc1d247058d5a1c4c3d146e78922148a141c24305060902367c0c107a25d6a259c6e705ed126e07591ae86270ecc189438583962f4a189c5b128f10c360f683692cd252d2153c5c10a9d0956319872e841b0574b7a41f1a2e651fa0f7d16d0551043e38e942c817f043c4724083820a020c05f94a8823f1a5c90240bf8106047c05f810524d232540d68c8902ab0f4c51d40bf820a020c65083bb035a54ba041c11f02aa49a404185210709020e04180bf06d6))) (q (ReplayFast.packedGroup 6 0x3bf4124863124261e1c3c28eef0c2610541ce839706a6491c95a867d1c0e371c20a85930b3215f46cb8337143e289c39b8e5ca56b164c2cc84150afa0e741cb8353142a293c3a08e151baa0cdc6ce52479a3e38b42308e20a4271e1c3c285930c9e56043ae4f379c5a117c7104efd847237aa77ac6571be93bbe3c387850382104c31e86129cf3190c3228dc29bff50f428c94409b3f01bc022822f013d34ae31c98689983142c34e8e0e98031a8434f8b0691e7186c22f92ea90bb191433747d78ee24b8a381c3dd25022094a6846db87a616a4c3245f18b4a174a2f6c0f32d3117ae1dc869f1c1d17a62d492028bcf0efc8df4377878a16f4a86433590ee0cc643791c8806f1dcc01b9593180208d482a40378ebe1dcc3b88edd2b2600dc10b845b0c9e43a489583352b863b6487f803326d63f9419b909524a2572480c4037ab261dcc01b833120aa08dc922970886631dcc01b83312e12564c19ac23f21290cc63b98e5f0ee61dc40fb912b0662116c9b58fe52b26085c76e80430c9e1d7c80c81c1287a48f429c837706123eb422884130e8a15b419a861286ef0cdc1bb885d0bce1b142f543319dba1dcc22d936b1fca0cdcac9821700861d7c1838627066210f429c83770bcf217c42e88ed0d8a3302261c39b072a0d4a19ac49d0a950cc6015925083ef1dcc73040378c9e1dcc01b87870d7e39d201bc331006e116c9b59593042e3b743b8864f0ee61d7c0fb8e791b3e49146eb83352b8234aa19ac337005a49446ff95c91b6907de22d803703ee00dc22d864f2bc50cc601b94370ee60cc49228efc866350dc3b98edd08b600dc9b58eef1aa61dc479b8d552b26085c3af833703ee00ac02992511de907de08e80430ee2193c21e843b098612dc2a592b4823b15b4a4d4037a86e564c3b9811d047e3c3408e9593047e1dccb9b9031023a564c11e823f0ee607dc01b8ffc83ef0474ac9823f0ee61dc476e821703ee429c3af9251066e491a0fbd593047a08fc9ec411d8ee61dc476e9593286e085c89597b71e6200b408e987310690476bdb8773286e3cc43af877100863b74ac982172e6e415402d8331023a0cbc97481f705421b0c8804331805a415402d912b08b610f4a1e9019285e494441783370fd6022c08383310542513487f43319fca3e0c0d096a0823b5edc3b994371e621d7c3b88edd2b26085cb9b905530d6130c895864f0a72179c095802d00b606ec22d90952b9240641838627285e4944414882d06620cd419b886111de0de42f48703075e17c436d83f710e204743e380a510c9179e29c802d0ee61dc48959593042e3b743af91691f5a0c2490985e70bda1c0c47987d730e1484e02d8217282a07e4150802d042e3f94c3a808b020e484c7c15875805a085c3f39873a47261c6a17901904764252c35c45b0a3d5ede3b98ed8906720cc9745737846a4252b84ced921fe11948865707af6e087c10c8e98a8f751ec87f4fb1860a0c1c7d855938086193cac955c39db21184874547ba1d211748865403893a136a9b2c9a5134e0d7c4d15331843240c295ad16908a1434611d8ef29f1f0a1c9fb4ef3850e5a42675c5cd0a41332e24493649987192c95a4cc18e0617b4a0a4c8f8a22141c5f040438326323c021877321fd010e3b990c30ee61dc489587730c6219e40218cc10326193c31790e9198620a4362875f212a406401f82e305424944a26832f28f5330e3b987710c6218bc66090e91986406401f906f285e4242661c7730c6218bc33c8043198243a41728265252a40620c9c62f0ee643a43b98ed90ee619dc0c990c3198219e43188771006611843af9019225649441979402998318c43b98c250ee63b7431890190432425482a93b1224d324e29f8fac991f19dc9f94c15807e0742600c7732129064e02186790c5618c433b8773032630046658bcf2b9a3a1c38293e51902330c60a8cc1026a072c06486a11f1e4cc47794c01832619e431586770ee630045ed870527ca2e94ae18bd498031dcc3b886770c6218ac0c990d118021ccc6754c0199261c149f28c01191e570e350912499d75734194812b2ed20eb467594fd0b62204c48b50d186d6430a0c9c7730c9e1dc433b86310c56010c0c9953d21a144c609583d32b85434664085f721a2470c80f83072261434635f90d0832754f4194812b2d721ccc2db83bb224a1a7c60a83c3053a02dcc168192ab870ebcb84553d8e6654161e9953d2f1151eebcd9054a80743fc9b591f327773f9419b90549dbb1dcc8614c278ffa3d2a5c0d4ab29f917462dc854e8087174461387730ee219dc3158043170261ac0d98b130a223b722e8cc270ee61dc433b86310c5617440218b8130d606cc58985112e6e089476c970722560c1c56c4c278366309a750c2191d414166291910ca07306b45b04c278ee61dc433b862b00862e0428a8c271dbb148c85b4c278ee61dc433b86310c56010c5c085152e6e1dcc3b886770c6218ac02185d11702022484a851504324eec81c9059060e149476e8c2720b94eeeb838ed8a0731dcc3b886770c5661ac0218b810106145439981ad20722d825c0d86b15fe1ccc0d981ad19e22e0428b90398b5635be2ea8d6f2c35400e2cb85890a9d3fbe2e394b89d7b163c2f24ea7b042570a74bcfef1d2e3af410c8ea69fdf400c112821f1fdd400e801821b2071) (q (ReplayFast.packedGroup 6 0x1e1c7038d0f26c6371a687c06912111b1e3c382b50d8d19be3378e50998710143e04cb38ca60d52337cdeb0cde18c4000929b1cb126e610f92b88fcf00043c28783288a421c393466f8cde024c6598cc30c62198c27880010f0e1e141c78783073a07043388613256e00540f28ea5050e1f9c67689b914ba1b4ca5b88e49373008c3c1869d1372343c6a68d3d255e087c69b4d0f895e041c71393ed1ac533b64b6869d129d1f9e3c387e69987347c2448cb38a3e19bc6f54a158f0e1e0c359466f800216742c580931de613721b9c3730cde116c50a943d248d289e000859d0b16135c6d484d4942b289c50a8001009e050c7524cb1996238b2513ca1508b6000451386869963347c2328e3c944f0dcc3378001144e3f349234a278b161664b074a15942a0dcc33792b51c5d28561b9866f1a3e119c71643738cde000402283731d4a3f3450a8f371c5d2856337800106e63f340228ea5142a117c7284a159e6e388a1b9c66f08b60dcc6f588dd10c322fc91e43738cde0dcc4308e2f1962378a430ca1500da19bc6c9806f1b8601ac6b280010b260e5c1ce8e070356088419b8353106f2a540748b1c86e7285417c839700d6164c03681ab00de00043c1839d144e381c1a98dc71b2e0cdc110933d10662f3458e88370eca0f7c430961b06e6247c1d7964e944f289c7288cb1942a01bc035845b00020e841cb863111aa0b4c29181b305c5289e5138a4f9bde19346fa4a27942a00743c387850382184c3188e50942b0004022845b013d23767108e2d08ba38f245fc0010b3a162c6e48f8f09b519be68b864108da116c68f80012cd519067288003838218c4337400180061904000822d0cbe237202cc059117d23763c386bf1be91f9e35f8e6e8c8300041168de2800700041168efd1a26000411682311bde000400187870f0a18f420992ad045a37d2001c641000208b446e8df90c3600cc02e82170f0a1e0c31d88bf227e1f9c3af887f0e4e14e400148dd800208b46ef4641800208b46ef821708ce017432088dc91eb1e143f448dd8c864f1c70347e98cba1d4a3f2c45f2251000e30d846d265900060008e510fca381c2c98397073a16640e0823b0c6219bc00186730c9e19d41aa87e90ae60e3c1cb88dd080e23d450a8cb10e6e39ea50ac3672e9639ea47accb319da1d0473d48dd8f0621763dd81b30f791fa60e086310cde378c2328e610f061eec0fbc5e31c79000e0e086310cde08ec3f28e0700063bf43c387851dde184c0fb8e1b0066491c10b87850fd221743b98e388fd3370c71b92b910721facaca41f78b260e5c1ce85991c4211840fb83551bfa1fa433e8a150e8215cc52747e9873a0e5c1aa82171b8e0ce451387370fd107de0fb878510bb1d4c0b587548fd34d5466147e580023bf4691823b1a2519be3c38785082a5cf2000c0011a1d137e0258287259d00060008e21042e19bc236861b09be1fac46f885d1b8d137e10b84df1b8d19be0008e070f0a1e0c3af87671cb618ec3938c750642421a26fc05b117d00be20a929c80033bf433182491c0e19bc687802f000207e63b38e5a8003381c77e8663049219bc687802f042e000404786170c32024c738408f805a44fa017c02f0a9a1fa2000cefd0cc609240008eef0f06185c30c8d4f1ce20a1c26882768003085c7038efd0cc609243378d0f1b8e119c02e84411dde18fc001890910ba236446f86c50fd607e400082a101d6023c32a84df050e353226fc21710ba2374430890305f223d2047c6611aa235c403984de805f371c233805d1dde18fc10b8d330ebe1d946c08e5d005e023c3f286c511124ba4223832f268934ce2338eef0c7e085c699802f1b0134ce89f918d0c2e0a8436180931cdd1fa6233805d08823bbc31f863d00a6198c77e82170f0a1e0c21f943d0e4e1cbc249875f05f2074c19084c7098a287c699808f231a1fa4150886111eb23d41704d339b9a34a630b913e943f00b40178d329203014c7a6466f883634a2320c8df0fd622fa001c0031c0d07ee25784228007287c001823b1ca1001e0498e548007000c50f8d0f042e1d943208093000e37346c68dd10c2e240433788d9111223040fd490188ce07ee6c28dc281271e1c3c181fa800f016c04986c511b220e43f587650c82240417c8d911212023c00393150c2a00ac0f48289050e352a6c8c05b012620e43f588bf08ce34a26c2c787114934a67168d179c42396432b8eee9a1f3bf468f41fb85125ffa001ca1f04760e741cb83531dfa085c0018d1f1b8e07ec32d8e5c917f11b49bd41fb80b610543c3878503823bbc30986150c7607ec7288d0f117e1d72687cd9d1cee1d9caee48bf80b61e142c985990aee1d543af95dd1b2d07ee728846d1c41000e50f823b073a0e5c1a98efd042e361477792471d1a1e1445f80031a46343c6948d17066e1d5430d875f03f5000e45f80031b8122fe3c28d991b3a364c6c88e790eba1d542ad875f088e4c4c4794003866e000c45f933d1c5d000e3c28837107220343f58003011e156c019875d1c5137063c28dcb1b8637546e087550c3600cc3af913e9b0b371c31f8efd1d1a287c11d82171cb219547348d291b3a38dc233933d10721b143f588d9000e023c9e38d51005e39dc14395731b094ad672884671a3d287e77e8249143e484e3268e58943f07041ce839706a6) (ReplayFast.packedGroup 6 0x155452687ed0a46436a3f2c7e50a9d1fc68e08d668fdb1ff48b28f4b0a7e45ea2e8c413083216e42e887e590961542337c7e5149616ec39e85e30cdd1f9e09596f28cdf16ec39e8e5f1cc219ba3f2c8e11291174620984190ba11cf620b84132ade135c39ac6970d7702dcb1c466f8bb64652320c417082610642df854f2e62135c37686971e91102e29f840a8c7f424c2b08fc08c37122434346198d1a1a4416746178bea17fc35b408b820e022a2f3c52b298252e22b2c72330c5155e1dc869f0b521e3a2a4c2d70bcd07ee31081fa8a371544a69855289bf1d9c5e244378ece494220fd07f044e41821b9c4870c5e23520fcc4c50c6610dc2a485450f264dbc2ec851a8127196c466400780a60004adf9588800300040038e3c80b7041454f40558e9215ca000c0010007178c730400180aa00040018fcd00b61c74730808f8f061eea02dc00100063f3402a8e07288a1e141c78783073a50f4a208f53090a120c23b84c7098a1d7c68f8e511c5a395450f822b1a5101560018055287a120c728800300aa50f42428d1f00060154a2084c7287a11dc2418dff1dde016c0fc822b1cb638b46a38619011d016e3c1805b0efa1eec70c405b8caa384202ac00100063f341c7839d285900e61dd8d08800f000400180071caa37246f540078072001c689803900b6378c000800327ee1a5c1d0838f00720a6c30d800100063f340298413073a16640e0805480b70004001847b2cd5015603580a9257a492c0b09685025100e600384f100063bbc4308039090e19346934039800613c445f944100023f341c785930b161e0c1ce80390bca101408787bc807300040018fcd09e222fca20878300721c74661878080731e0c3dd8038800f000c77786c9149e020427880031dde218490984930cae001a01cc6c91cd9001e3648e648007155c00380030072020404984f1092a486a003c093000e155c00180550d9237ba02ac0070aae000c01c809306e601547118dcb00661884254805b0846221c3f6841f011a087c705441f8aae000c01c809309e2289c085810d1ad2137c6a440558c2e001a01cc03900aa000c3c3841e8073024c2788055000218fc68c8e2f008a190469f95d100aa1594718804500d600e46b246418c82011404984f1144e00041438f052ba100e604980551c3612a40008039267e042405188810fe2032c13298031c69190602a8de28acb015404984f1144e15946f1463f8c7e19043c388a51cdd190620a809309e2289c3c38785038218dc2b28ef50c2518fe72886178d92024a210c17f0251024e2ab864100aa024c70d8d851c4d024e71e84210126155e02a8e2c81271e1c04988a51a4d108602a84211c6a00cc003861700aa0dcc3c38de30d8e370c73c805b1c06242471b8655284e1b02210cd851cb1024e0008058800f01540038e310126378a20fd5a51c69001e3c388a5000e37d202cc47f2cd501563f287871cb2569472c80591bde01542728d6880b3396431f86c700b2289c210841f088200043648dcd044634942ab84e51ad518fe02c8a2708421b246f8461b89ca357a2b2c7870f0618dc14486ba8aaf011403595d0883f016420f8a270f0e1e0c2ab8e250c6e1aec1448dde8aaf016420f8e1d0aae1b2471145578c62107c3c387850382389c3268e6b0c25107e02c8a27081a0dcc00087870f0a1e0c0e0841f007a186c31085570c621f942548bd517ca26b44d484230c2621f431f86710c9a193c5f186991ce61cd446945578c36107c0958059144e00042c587830b3219bc31d85570e7a1b24723853f0ac91cf671f8e67095214fc5ee466f8c36188420f803d00b2289c206837300021e1c3c28783038219bc71f84a917ca26b44d484230d32184c43e863f0d8a399446992ad0caa372c734873d25d119be30d86c90c86186c3108059144e10341b980010f0e1e143c181c10cde4fd46a184af03f639145f289ad135221f443f86990c26236c469865511e61cd4724466f80b2379a30dc059144e1e1c3c1861b1df6390230dc059144e186c31d87870f061acc72a461b883e04ac843805908820dcc000861b0cc6122c5eb853f1cb5186e20f812b210e0164513844106e6000430d87e70a7e2f5c24584210cdd186e00084ab17ba14fc30d8e66911310143de441f8002162c2cc8d81288a153c20f47e7800239c46d48d4e883f107c3f2c0591c7915965f4869d17b907ee01c81fa88431e1c3c18efa883f36042b284a90956108420f466f8c6200043378d4a8843013c0008631084236a4337d3f51be110860008d4b2a5a34e220fc4ab09520004a2283730cde2f5c20f842103021f9469e8d4f1a92341c3b3805d11e6237c948944e8fcb0004a228da91c1a398c73896d71a4919be02c84410915159602c8a27000215945ee461b9c2600044d687870f0a0e5c1ce81c10c62184c329864f06aa374c73b8339179115960008059144e1e0c5f285af135a0dcc5ea84410f0e1e142c98397073a16640e0848b0c62184c32986710c9e0d545f1857317921bd45ef83d9115101661b9861b0fce19bc7108e0700b208ac1108d1f1b8e37ac9d88e5880b3381c30c8643278e236c46c88df10fe22243f587e500b236040c08d1e80b3190c019932d00b2567c2118529093216b42b247e78c36397472d863b0fce1dbc730461b9c4219bc72c861b06e6)))) (q (q (ReplayFast.packedGroup 6 0x16f430485fb08120e346f491f50d2e1adc0f1892b05b654244a2440981ca10240fb41fb81ca18440fd848903ee03940fd85190bc6007446d840923b23a2a204c7830811236e3c18015257e1022072c41703ee16f420988db09ae008c00a80e50d62034246dc60303ee1e0c30885fb082a104c49187b50cfe1a04246823f1bd2236a491c1f70b7a17940d985c92eda25144c18a3111df0f7c061975a8e7b0b5c8f241f78e7a132447786090c061afc0fb8a5d09ea391472189228e7b132447780e50bf6182435a84130b76105c26b828f1bd2180c35f89990e7a25b42818e451247236c88a48ef8c12180c35f85fb0bc623bc3598985030a39d420448ef8bbe176c27886090c061afc4918409030a394c4c2818511dd261646e851922ea2612491c6090c061afc2f18e748c23104c20a81fb0916177c2f184910a32132430485fb00463c7c3088783081206141c6941d1bd247d435b95ef1b5a099404e892b12e256c40c284130186248c6b095d71aad1846209841503f6122c28c849100463c7c0018a5d12da030c2f18d531aaa10220fdc4c903f606cc51641fb899207ec30889ad08121e0c4d449ad830a577a308c4c903f618442f18d730c22178c6ba84088c23177c3088027003a005401180ff23b203f4a288783133107ee26481fa935307dc52a4999800629520fdc6090c06475435f891f0fc226644d488db03f644542dd84f5149526a63c1978914a907ee4cc8415232a236c2e4911503f644024ccc415030a390c0fd8e32930f1cbc3c0492381d2261a484c69d0d3e2732477c023003a03f420b841919da23bc4c380e91ad923be34e899909320f7c074949491bb14644a4463f8c7e41da443c5c70ae922060758f5c905b000c52447f187c64a92320c00314e1132632084131102221c26487f1047e20b245fc5c70bc913264408641117e08dc11f8887042e418c81484c910521b14974817f1f25132620988810c8222fc11f9071047a3fdc264908d042e4a540e682651d063c0a45fc90908261054ad9845b117d1326440845b11de132426588dc8993105c49184c9083222044778641135226b44d885a09407158477549b188b649824d6c6090bf61e0c1c783a10002394435a823f052926a644088ef08b610542098f37117d248e44088ef08b62372484c41508263cdc72848dd8bf6285446e48ef8c82105420995c12b65221e20a86411102221c821823320ed221e20a90af082a221c80488810c8241dc11f90f702fe06047ea8fa1267a45dc94648dd8812149245fc4090a45221e20a88810c8208e483b4881802a007422d809f0c8120b683e845d20e11fc63f890db08be440a3f8c46308ba438a36ed07108c241da313c031285e189c183882d11de1bfa320c45b0dba19023f6c7150826106415347e58b861e9236ec6dd0a451f4e041895e8ddf25b434f89328dbb104c20a92470dba1904204c41708321022320c415082619047618ec708ba3b22320c4150826190420a841321b6118487646dd882a104cad38d1c888b0f5cb3441fb930a13948ac40e58b7655ba001c0e503f610542098003088a1b7470f4003882a104c00188dc888b105420b84130832236ca3d84098bbe176c2d041fb888a03940fd846908ba11ac20484151d8e43dc11f907683f7111420481fb01ca1054876846108be3b24881866f847e41f2332c46d1d89111620981fb21b6105420990d908120394231846508263b0c871823f20e11026072845b003a005404f81fb01ca10247648415088a1174763444588263b0a204c1fb01ca105420984450812231c2eb864188d6119486c440981ca104c3fe9165081253e46b380b70d2e13644d68089129d111607289b50112257a204c413117e293486d42fd8fe23d2a0fdc2fd01cb03940fd81f714c6094447941f78c8207dc2ef85e1221907de00a80230cde1cf406989a90c8210243f6881f088a19944a781f70dde46542e49779130d1bbe71d86dd8bc6397a0fbc1f71cc119964d485b7095e129c6b38905121e45047a585d18a7621a2204c66f0e7a07ec2048a56888b105c20c8d451e3a1764798440991c225520fdc5d103f603942df890883f7104c20c87e481cb19042db85d5144e22044d486410812105c20988c5118e232c468884923fa1ff48b287ed0ff6239c7a594f922f6359c09580b703f61bb4312869710fa221cc1a84dd1246162c2c689552c661a6405c89d10cca039437986dd14060cac4d8844501d60aa408a82230da511164e883bb13d21f242a4918910da28dc1e68a1a81cb18943e988d32e9e039422284ee8ccb248c20486ef0cca234a513c9a9144e231c526c7fd22ca53e42578d66944f19042db85d4910319042db85d51352104c46387ed11012426013801d002a008c4848a58943f1054209867d013a12424d4c6090c06104c35f90e69103220452b48df8dea619a39ec5190e79235604e86808e7b16ec39e464189e2235446f873d0b7623cc128864114c5237e27a88de921323844af48f392be041450548df8a06253a46dc5dd0bc2465246ac4f10826236446387fd22ca22fca7c8d67016e1a5c26c88d491b316dc2e948d58a2e253a45fc3bb0ffa4594bbf94f891531404279894e91031ff48b296591e9521862e594b48cdf19bc52889490a0219bc52885d70cde104c46387fd22ca3d2c8bd812b0dda) (q (ReplayFast.packedGroup 6 0x2f024ccc7852fad262e5de8bbf06ce2f124c1d6d3032125e6001829b052e02a4912497584ae0f9c42744af87320e2c19141938d0e193c0c98682895b000c31b959c89571b7c3d643f587ea12ac78e84a91e2d12ae25684af21b50fd68828f2b095643920acc5ab02b10df61be83f48fa758048a9928080071f4c43882a700051f4e3e9800292e30ea4a79496d875a25962d583d3250925161d6882d8b561066280927882b3174c46887e102b110562e988d10fc20a9e1e9815881cb0bac7dc40038006251420a8419105a1e0c07282a70b56145c2ea81b5118a231c0c291510ffa55844e38861147251fcb008a1313c646244fe83b301b228c2416c0031059257e3999192929f0f4c3f6c5a90fd925263e19268926716ac2e9927507f124ae28b85d6924f1d34aa246ef844a31b2301c37b032113263db9268882f16acab3441387c250a207dc51700470f747a14003835a06cc15385ab09fe000a00ec3e305ae4732001c5d5118a456c8a880031cd6007401180fd24e6260cbbc960112f1036634b985c81ab1edcae64027880a3fe4758822520c90056202824a800706cc15385ab002a3a0c06c80d509e206cc15384170826009c49989651256000c4b686690baa231c46587fd11ce57e436a894f0d2e479a013c1b3054e035427885d5118e1ff446281ad2a9a1bba00ac1b3054e035427881ad09921edc01383c1002a0f8c20385ab01b2175446387fd01f655344ba40fb83660a9c2d584f10baa23148ad87b7082a0f7c6b7819b0e66051c2bc80fa8bf708ac1138e98804f16acab38926802b06cc15384c90b561edc0d680150bf603640f280d509e2180c013801d00464e5c16f89490c121a0c24492649293267449589711342039c48a4609a60229c410c951e899306cc06a84f10c120a9a06cc0d901aa13c40d982a7035a132249bc3dd2589132648485ab0992249c1ed8936921316ac7a148d5878241d2304c5ab0006555c50544c98baa231446391510ffa5584b0089be81b303540d984c901b213c415385d70c121482377d54912e9182646588e70cc63a0c27884170826478c8f340d98992035416c8e8309e206cc15386030bf6007401180d90cfe027446a88c70c121bbc5ef979491ab06cc15388a98b561752304c7fd22ca359c50540d9943e0362264c3e305b239ac00e8023099200241c581ad2b19132616c8e8301aa06cc20b84130992257c2928999129227248f387b701821e4c6f98a5281b313244cc40d5931606cc15380d914da036430185fb11aa1a0c454860911aa035411f908081ab104c454860921be105487880d91d9a118406a46098c1217ec35b48d58c1217ec35b88a901b2105420990f121be443c22f80d59496272400a802301aa4b7c4a448a981b213244e486a1149503662098415091618242fd86b711520364484910481b322a446a8413082a1234a30900d0c1217ec35b87b701b12736136908081b3005420980232226036451689cd1e4d341e769821b209522a60d988a9054d33b61ee80eb29292f8e0008dae97bf06b407e4bdd8fb21e3a4e6c26d1399295e1d08a5697ab409c8064a71a04608748324a6d89e613e45254a63877a4f8a52ec3d91e85276e6be94f4921324244ed86a114b9297e07497e09463105c20995f3032228c405b91e694b75a5c4634a5780020a5a0c6c12b016e063252ac3c52a15281e1bd952693d300041d0838f05ae0a5a46ac415082623524e8c2d70fe1262e30485fb082e104c74184d709b2170c35a48d5891a180c2fd841508262354245495787a205624aac69d22091fb61d7928481f71fb42d5875f0ba6231c46587fd11ce03ec52f89572f4a145c50387172b9a5ebc3c040fb87de16ac2fd8027002a255429490c3279e03ec4c5837505f205140f38fad060a40624c5c603004e0074197821302f24eea07dc41521fe0074011885f10fe262c16b80fb09ce3e0a4c5c41321d213242fd80151d0607947989019094e50c24aac8c70ffa23148ad898b12aa5584b7589d105ae27a2520c521221928de28590ba9447119c7604a0b92da55844ed49f3acf2231a4eac3c723e926d61b383f8932703acbf0495f813a566a479c00127fd22be1f4963a8c835e9445785428c1b13d4a8742a7946e182430185fb082e1834209864114820eb40018a71054e29b4479895f06da0fe443987fd031e062caf985a3016e030452d84dd0d622752153c2a70c8229041d68a372ec6104c20c85b50b62296c9078a62854f1904520800314e20eb451b82a70286298c2d897628fa745448ea42a7804e00542098419028a1c5415346418c8227cc1ee81ad13265e344af46418fa6295450586030bf6288c4da84050c8229b41b7868129d1288e52a8a0b0766190451197c914ad288e53682d907c6282c5118d2114af06b44c94a5585f223ca528c3bd29dd293e38b8a4d878a0c9a524c7c3010519063db8640946f28dc53686410fda298c09a88f2946f04ac3af85fb0c1a104c4af88f3020a04d453185550e52104c20c85c10aa128b687084af1e4d289e1758a1b87c20d4a50ac1d3065126c61ee8d9a935b0f4cb0549a98a2e17524c2d1af23fa20424c1c927250224da491c8c722ca4f1246ec50d0ba9236e0a391368c231c74b1f44098e6653f20fdc81b2c0d07de11e81e681cb03942f181fb0992039446e84f103ee) (ReplayFast.packedGroup 6 0x213a18ac13d07c60d1412b83bd080e01245188319229e077c0e9831506420e9450589fd09aa4e7c22d929b0ebe1dcc0bd8ddb1bc237ec6fb8d8f0c8e1b6419d888489ab0f8c12b8319229e0ef409e8315074a282c4fe8db9080e13542f195c70dcd27f603b807d0591135612b8319229e0ef41f1813d062a0e94505858d13fa167c26a8db903be01242498143087927f61f182570632453c1de813d062a0e940c49492863304f46f4918907c6095c18c85f50d5e4c2c16489fd1a8e084a4fec3190c560604b134027804e27f4113980a93fb3a4c1158ff28fe32c845918b1d164a323c2d38a5c86330f8c09e8de9230a0c6412b83bd2d0e01241a28a31080e1a3453694850caa19343f892c103f31ac43be8a2c827b0f8c1de8407073a1e0c3c283a10f0e00040188325064607e452b82950c6604f439391730eea1acc2659772827b0ef41ce800106460f8c1d081f9052a5acc1928a570c6604ac376840700621e1c3c287830e3a153409e8a31290a1eec0d885e313fa5bcc8ab899693fb184c5ef864d091507e60d983bd073a000419183250f0e0e843c2878307c6101c4fe81f9059e0b24a42871b0f7527f61ce83bd00020c9437683230f0e1e0c1f184070f764e0cc0c871b13fa353400087870f0a090ca8382010c25353609587831a9a06047af4d4dade62eb26a5c2cf302a29c26a4c2430c12266a6a3c017001a034a6a2c611247a5da26a1c2eb2a0534fe117979a9a7b050cc344d398b5e20fa4c2c9852be513f627e844309dd34de1e883ad229134ce12f98569a5318b48fd4d27aef220744d4416f8a6605bc2bb4d25a992451c1fc44e189c220fc48b87aa9a470ebcb5144ad84ae0b248d384ad0529347e1d6977507f1094e3fe916504a5309e0958c269a33074c12b8697229d345e2de85c70bca3a1c38a9869292252e40288e569a271ff48b28f4b231e1e32687c3c50f4919062d881350c810a0614082910749342619d8337205d330e7e283391f6d32c6041895a99334bec4c44c7b8136025c0144c6d8b0a5c5a4dcc5ff05d618042fa89b898130ca49fb983498070f1c90a870523ea1a9c30946c78caa47d434686c697c701dc2294bdf8d1a195c309408b80ae00b40454bdd875e5b425ebcf4b250e53e25e7c0e9093213dc91148c18b8e4e52442c8c10ac222125e3c04d22e610fc31c87a8978b1a3c05684a28007000cb3e4bc180065c825dec0032e4519b6001866c8e13000c3844173800605ca0b0c00302c12e8600197f694e3000cb5b4a6d80065a72529c0032015292e00196bc9473000cbb74a31800652b2505c0032b712726001959c9373000cb1849a1800658a24cec0032421235e001956a9113000c95d479f800649fa363c0032081184e00186128053000c01446c5a45a17fc251461d8f76020a2cec0712719162e30e9241251908b6116958880b308e402c41f7808a07da1d1c5a917b907e602492e482fb011c21c408d85b21f02018c0311cb21b1c6f54031811a198c730800102fa267412389b91342371c70380311a3e00041d0859d07460e3c2c9858b073a16642368daf1cb6388431c93a503f2235c1918d811caa0a746a2830504da2e82018c0010cc6091c68f8001073a0e3c376832502fa119c6d78e2d00622224a17879f10524dac362933d1b2d26e66f58e61080a02343318001133a091c0be878317b639841c7839d0f7a2f3c4dc8bc1064a1c743768bd70b5e5d224dcc08d0cc600044ce824702fa26e45e3835f1c0d26e6046866300022674123817d0f062f6c1cb839d2a7a0d520bec001137205f46d549b98002089c1108da48c8b191497e499d9bd60234730899d02fe26e24e3c76f0d7a4b842a849b997c605f43c387831c0e371c6cb933d106a21fc91c928d1b024e94710803f252a0994c0c8e5527a228c24cec17f011a39844dc899c937f0b5404f49b98cc601c43c184050f7a4e2c3be499d872e0e741a9808d0cc639843c285930f0616642ba84050f7a1df43ae86551cb105f6113821d1b7d02367308e511bd6023411f86870eea05f40c08a0a9113381c1838e5a90575c3c7a3417d9ca239846f5808d047e1a1c3b9877502fa0e74000838f064a2f8c3cfc39d072e0d547038dc70f3e39720bec001073a0e3c192823f074216741cb858b0f06194cc1d979b28ba1a0c14e83570c5e05f426e8a0b1caa20ac34f869d180520ae64c86a1181102360468d1e8f3f0864ac7408d800236bc7288deb1cc2267411a821700621e7c444808d137e26e44e38e15105637524e3c031011a26fc4dc839d072e0d54000838f064a381c6e38307067231ea4dcce131ba639dcaca92ab137126fe1cb839d26d60d4c4e4408d938e00c47038e5b1c5a38f4a17805d105e1fac281808c905750bc4159594911339446f58e610f061dd4444479f9bd639843c189bf1ca237ac730878311121944a1a899d046a1e1c3c287730cf24adc90c855b1c0e396c72e879f1b8d26763438775147213c45f1899d196211ac47b8e20933b00041ce838f064a381c72d8225133926fe4df8cb094731e0c518c9bf1c7928b60d987ba943f00046ee8da7060e37e2509c7752e65282e0008a0b1b5636cc1848d789417360c183830b1afd27f60008da71a7209b46f849e38ca608dcbcd49c98ee626624e3c783137f178c66149a19a3e11bc71e499d860e))) (q (ReplayFast.packedGroup 6 0x24ba1f2c40307c60f841f283cb12e625ec4be897705d2284a50fc3ff0805284e3e793dc93af0d8c836484f828e27fa201c9d708060e3c3c1860b0bfa101c35a8a13109e541c6a497f5136d284e30585fd0f061ad43078a131ae21e0c50f8c011be135c650f89c093af100c1c781c70382275c6b884070eea0c926b8c403071e1e0c696c1c703820c8c0a1920495c7071c0e08a659a5a0c924ebc403109e541c3c189b71a92182c2fe86b52fe9213e0e181c11bde369c10e8dba880707140e384030782213a201ca651ae227642db83bd138207042018ae313ae0ab44e9882111f92b8e4ec83bd0bfa183c3af8ae30e5236026a4c1c3038235226c0c3bd1382070420196f321a640840958fb09ae329942018d7129423c340e0826d1ff935e66bc8e929aff070c0e08ef71cfa086c7784a65838a071c4274a01940229cc50786f914cd28065328a010dea28326becffb205a086c75a4d7b8ee60d526bcc21f1fd535de7f98eab0436408a532c6f70dfa29926b8cde92352182c2fe86b50806427a6b7c1c5038e0efc4274d6d8d620f1cbd64d6b87ca0f048d44d69826a268a6b2c60b0bfa07140e0971f0d660a726b0c01b004203f465f897301d23e1a698c841141d285e1af83f8855b06cc50b82ad1a6229144b481af132e0f44b94951a9aa30d7c61f97969a6b06bc4924d31942e5a9c6984821a2ca1ff41da88209a6325040d78a33a2ea25fa50dc3b52f1221cc3fe916510433e144104a17855a24e450781b3035e27ecb97897a93ff070c0e38a1a86bb070c0e383e902ea1d341ae49e78cfa1df24c4c5190bc90ab64ff81af055a0ecc0d9914d12fd0ab60d782ad13fe21044c4498d8026008406892692e3d26260d981af0f6a2504009801b004203f4074898924d2034c51780c31dc126264a08013004203444e280c11dc125469df9008855b27fc3da85bd03860ab44a883871c561e944c486ed036625fc1af897d1abe26344d7c5290c8125460d9897f06be0dac4be896f038e070c1aa835302fe070c0e0824713ce1dc4a6d42ad836625444ff87b50b7a1e0c00981c5004a07040108a33055a536c93483c70e2a034c8fa91a9028a0a5434b81e3135e0d7c1e88d611432030c0e181c7142e0d4c0a38f0a943334c41828d34935f269c51783df05aa030cafb89e0855b28cc0d989af07be0ab44e28a11076603045f68a18855b0ea41af89c301820ab450cc0131432062c0958d509ac70d841b58a10935f004c51981b30f6a070c0e3835306aa05ec0bf8d5113ce004c01080d1038607041728d631d22282c4d781351dc9358e2de860b0c0a17f400d80210d064eb43d080fd0d6e146474249e78036008407e89e6946706cc0e18013038e25041af83d1127a0d4c0a3817b033635446b049e78c1618140e181c52cf6573c170495193fe1ed41c38e2b079606cc4a889412ea228ca4a8c9ff07521ed41c38e2b07963584b698a1907ce5e944a896eb13cd358640f915b0ffa21c4a8d8a32943328cc1af97a5143128cebd28a329abf05ac93549ff8f6a357c50081b3035e27ec4bd893907a25d4449c96132e7227fa6afc7b50386004c0e38e2b1aa20e1c1d383c7025627040d7817b12f624e468b8353018228144fb8ef90315355e38a916893ff270493489fe9aa31ed42de8e870e2a15543c085532b323af26a7ce19235135364cb83eb13e9323e0e181c1191e0c146c583371b45323e6bd83371aed25d616a897498031a7c50749dd92f6039c4ee4b7f8f8647d2571c9c10dee276252dc7730d01295e8af83f8945b0e1c1a94a0b8182266a4fec5890d2922a627a94b08a9302640ea824086771c8ca05431983fa496218acb110e722b92167cc01155a1a7455b419f8a42148c24184dc827b37a409e41518b2a166c2b9413d82a202dc09e84ff0b563d0c2ea837b14b5066616789c9059104f60a8831507c60ef42038199027a0a4cba0413d87c606640a8813d2312461412b914f2bfe2ddc02591a32582351cbe94199827a46240d9810516262b94b8c8549122d054609e918907c6095c1de9687235250348cc82950c6e0c640cc819f02a107e635887ba833f077431b83e328020074346864d14d906665ef91f3003905461f1813d230a0ef412b8295062e50348cc81990efa07e40bf857902a106661f195a1003a1974b4a415187c60ef412b82952332077409e918506324624be981b323520d1453880dd05ce22a44fe815100b62c445728199161d05462d5815083330da40cf4151941628b419d819902a22a52516cae702a20662505cae307f60f5c8d649fd94ea2a2c53e866926c122a60d981050a020f8c09e918904ae466418c97d301ba07e404081b3020a221608a84d58ff6232c454433b8cd2422a0fcc13d07c60ef48d48257052a07741a2919923120c64be98a71230a0c5ca068315080e1354b4491f30bfe197419d84930efa03740ee863703f210ec35997910f72060c0a386e7146e1fc62d592d9246a2dfa373c10515f9135609e83e3077a46a412b829503ba0d148cc918906325f4c5389185062e503431b9687080e00745ef95a1067607e4249940d07c60ef4203801d0d1a3a6c12b82950c6e466435987b909a90c661de825707c65a1c18a8319265212b226ad1570fe10cee2f185212d5e148a18cd27300ea007218ac257027a0ef41f183152d8e) (q (ReplayFast.packedGroup 6 0x227c4ff89931396561c21e929709e228bc7028c8f13822774bf04a2f8182270a50ccd871b6a0c1470b49cb913e36842ca859b0bfa183c396920f25523e0c0848e4a932736840e08d3b1a5e28644ee47ff941e368474540258f06182c2fe87ff004a10141e083fd2352163435b9536804b00940aac1a3036900960128783030a05541f5851723520e9c4c98a2f0b565ff24c9c5a72ffa2714ab087fd118e58820aac9cb02aa0edc4c949cb939628bc4f285ab2289264e286815514b2264c4f04a598b4e5ff20aac1551389031646589a8804b1ffc0d1801300360094010810513a6296450480c514de28f40e181c7036a2fb44d98d092c3e0d7cb018a209a13071c1e683cf14425cec4f74bedabf2205c42283b103960dac13783812c3d29be0d18405196127ee1d995f293ef0ff468d91a8933f358c4fd836513ed1ffe41687ff0302227c4cf8d8d1457070c0e08ef11dee086477f499f8382266c4d589a3018a3bc477283051dfd227e0e381c126ad1ffe41683e51bd2068c3c181c3038a07043ff8d8d1dca3bc46bf89b3134e266c4d5850d2fc2037444f8387078a0b244d1899f060a35c244fd1a9079628aa3ffc7ff113d28ae4d989a7133626ac1d585a724f1227e41681c302f6227c4d2899b13560314774489f9b1a35fa3ffc3e5034612d60e181c72c0606d20d1c1b32eda29bc4c684b51eb629bcbb681b3096a26340d18f0c896b030406189c524d228ba0d1c4f12eda06cc5378a670b7a182c30285fd1a1228ac33f8519145e126406185b517da47d434b86b7096a0b5444f89e10ffe068a5f6c5b501860e9c1e395f3138a205c350946c94575db453381b3148629bc4c685bd1a4647d41e389c501823cd43508a2f0a322fb45154d239a125db453381b3148629bc4c68d2d24d2348a4bfc3db12fd34b630585fd0d6e271428c80c11456199c7944d238d2e182c2fe86b7145e0b5496189e09a135db453381b3148629bc4c686050bfa1a044d382e50cd249a451780c31e652fb63338f3294df1ee40d7976d1465299e1bb82ac94c307140e083c1052a0f92507c1850f0635aa502c5171e8525ee4f089412f1a25fa073d6eb01ce466a490c0f309ea3dd246dc5a91a451b3636694f48db709a4537435d829627ea19ac1c3077e10141fe8dd91bae46a20dbc1c703820f0c191414b94c214e41348a09141e1b6c19a91c9118a231c8ad87fd22ca44e46c1812b0dda0d745028921036e2fb44bd83d1033a44dc02f814b17ad0d761ae852b22d21d344bd858511b615da19ac3ad13ee0f3419a46db84d2282450786db14192986530894f14ce283c539d7a50ffa29ca19ac33507ed2fb60e181c72c0529ce46391c894c309a45378a0904a22982512c3ad079a609c5129298943b1bb46844a01aa6a17924cac5b11a3d09a65f68a1d0d9e09a45398995140109a65f686cf143a06bc13483d3140109a61d68a0f132e25a41b68268940316dc2fe860f0e520eb41fb930310e628043fe8d488d9f070c50e8bed1a5a0e1cafa81af1b0207043678d918b6e0eb41fb8a2526051b3e5f68d2d07861b3a5f6c1af038628741568d5f03825da46c08bed0786361453389d912d216c48a14d8f924a1c0c49a4d8d8182030c4e54bed9b020eb40e381c106462b8c095899714ce28a42d88d1f17da063a4cac3d1035e26526c5c3c315c5309e1e894de8d9f27640d789970d9e25a2512c6ed10e6309c1944a1d943a28941568d85838229ae53486ed22620ca2534c5b72e9128960e082ad2ed20eb40e181c714d6299c1e985b1035e265c5128a691b0a0e1c1e1835313b2051c0cd881f0ffa55344b44d8587a60ab41d681c703820c8c0959781031d29a653597cd145128960e181c703821ccc3a08a2906b20d540a3838703360c8c40f88138256204a50ec6050c1e1d4c50e83d3144a29a41d681af132a562c692d54910e129a653981c3038e0d641aa8147070e0fa46968995141a46040cd4a2587a6183c30287530386071c512836d06b20d540a3838707d234b44bd8a052992454c7854a2587a628946928a6a944b0f4c1d681c10b6e289494c8d1f0dda1bdc0958329140928961e98d24943b0f4c51283f910e245446c294c928fa2872512cd8b14e629a451287412a09362e1b38a29143a1cdca824d8594d251fc5124d838b525dc26c0c3d1079a25f26b8c3cf2c3d35267a58d09825661a2661c3a907562702185cf891fc20c2c7d94c018182062a416c6050bfa070c0e0882d0505287e43897bc92e71c041fc482daa0e42543ba87732cf60f940e181c1030205fc194835914260ab44fb8a11138624f451083b107a620b23f3d06f0ebe070c0e08fc720623ff47cd8065066e0c1401d935f24a242a43b890a688070c2c7cb43e588060f9450f8387038e0704192832302f61c5c37689730386284c3b895070c121f9c4db4a1f92e60f9420183e1070e181430781c703821d54aa081c31427284c50f8cc31f7d287e19f8d092045284e8368d091f8925ce1f2840307c20e1c0e381c112e6269419181812cf526f60e181c11ffa4cc4837497392e607047fb497392e608641ff906e92e7070c81447cf87721a7c2888e0e87cb287c20183e3002600841f289bd126a0344b5543e587ca53d41f2891d104a5bac49c891d104a5bac20183e1127a247441296eb122e100c1e582e90f9e) (ReplayFast.packedGroup 6 0x20841ae41a3804a0b5416c89611389052e07385cd07e20fbc3e081c1034629ac0a541a38382286a073c3f1034610143e081a3080a0fc407386db1489039e20283f101ce10141f887bd1b160ab20d1c3f1196206cc01281a305aa10040f684b50d820fac0d846c1838236d430586050bfa183c5368269055a1ca41ae8a4514861bdc81041b187e206cc13481b083db009416a83f1036607b225accb1036600940d182d50386071c0e084b520765c1c0bf818125ba06dc66144b5843a08640d983f1004a068c16a86050bfa09a452290c91b160ab4340440187e2070c17d8dd903da0cd610c8e1883db09a44d341b1946625020d1c3f10366039e13489c5128258cc522402581ce101401281b3196100960d880e705b610141f7860b0c0a1b04012833503da16a425a840106720cdc97d81ad034512d62028e1712ed100649e80fb13bd039e1f880e70f8232c420083d32e3a25a428b8908880307b44a089e106ab0f74136c5a91409039e1f88269035e039a0f6c02503620fc452289f514520b6c19a81ed136d00961368025096909b630586050d8206c41f8840507fa100416d89ff1aca09b40c28e75235109b60e381c306aa1ccc0a3817f038205ec0db826d2352342c50c89a284db070c0e08599006238646c4981d2e0e35a464c4025835e182c302860f0bfa215c1f881c3038e09a4073840507fa10041aa87ff0e6600946c741b187e2182c30285fd0386183c0d8885705c210141fe84010ffe256c4b4892f124a24d41dc83db04da25dc8d48dd927f624f442792f684db24bc00981c1004236d470b80d11aa62b8c136893892b706c430785fd0c16181442b82e1080a0ff420080250fff35cc6ba91a883631ffc17081850026008420283fd080206c48d480d112b6282c4e94d35830a0fc4009802112d229144ec840507fa10048d480d1141703046aa47ffa4c627dc0d687fe93ef06b44a0497d8b5226a24bbc40507fa10046a749618a2e17aa44fd48730a90fe64cd8a0b0d3e3cd20d1c1c312fa25bc0d1897687e3006c1fc83fd1282227c4b083f107d224f4a3e897ba28e26d21f8c01b07f20ff44a083cb038624941d683f1127a0fdc438915b22a23c2ca71961a87e3006c1fc83fd1282227c1d6896107960d9c1f8983110e1227e1fc83fd003625041d6897b1b3a134a1fcc89f003627dc200894107f221c443b886f1b42552469a4da1a392256a4fbc89f0f0638148d4489f803627dc44f894105b2283c16d8935124a17b4497489f8036070c0e383ef1b3a227c4bd817b12c20d4c1b3893c9b3b25040e181c712720d7c1b6893d12c2580c15681b493ef006c3c186050bfa070c0e089291b4227dc4a08da314ce25841b88d9d2352574c3408e089b3b006c4948da113ee25046d18a6712c20dc430285fd0386183c1718d9d0d0219a41f3817f206e3f2c49e8755067e431a6d1c01b125236844fb87832b7a06d417183eb235127de3c1840513ed368620083c705c9367600d8961128224a43c186050bfa070c0e082e505c61a041e38db123520fe41f38871306224f26ccc3eb131935de0e181c11aed364e0eb94b2997314ac9878cb90ae9013e9fb804f0aa90d468f983509b1b170c3d44d878cd6022423a4d8183ba2ef26bfc0f901ee00a40b996f4869b01bc022863b11e50d261a68349074935c608d805f0f8d35be3c9929e9ad70bc4a9c4d6380fa2f122c5c2270b15201e08d880685e71d1c1798356806f1dec01b87809aaf18b431587a09aa30a646a4cfcd09b134ee34e96389a5f107c8064d2d826a347a691c3e707320bcc0cc49cd939a3c0243ac3a910e90a060008280845b00041164d09830a5e1a205c03d0815199623486649987267c9b24c8f80025f6260ac00128912fb60009420978b0004a00497b878a25ea45fc5b9117d2e862e08d5682df172c0b74a6f877e0aaa530c3e124b129662dc94908acb0f142b2461b847e186a38fc5c30e3d18a63148c148faf18b43eb43a187260e82525c001280d13062608bc483ef18c40fb4a3d8d52597217dc0011b6d09b613682fa94771e0cba9430d87aa0c3243ac35f10e920661d98818945f0f9c5d04a09827e5f024f7c3912d29279614497da848b0ea412249dd87ba5dea4e0c62b20550e861d08a4a93570bcc3754993879e15fc276952b114e0dfcb27498d8f0646f24bfc3ad1aa125ee0e381c12a4913566b783e4834707b482d41558b560eb4bfe40e792f625fc4f0402581d603a44bb401b83461e0c009801b004a0f1c0aa91a9030a56f46b7840514de0b6c16b92691a36576428b89ab12de030c073415582aa0ff41ff898d14c105561e58025078e07140e0815507d60fa44e0850109aa0a7434b86b11326589451d89e4932758944f044d582aa0fac1e583e91382140401283c7034602dcb8f85c30d6235b44c982e32dc2020426a81169383068c5108105141228f41d4835f07e221c48a889c088330ea420c4025802600840688024938358044f749938f4e1ea43ba87c2804b00944c983d3004a27040d18105198645324e5c3d31289264e0d18992938325143ff4993947a1ffeaad89c485bf16c409a836d1a3d00963c183c1141e29841fe8a6f080a46a468d802505b225bc4cd85ab0a2e5b32012ca0f14c20ff42028783078246a401285c30f4a29bc2fe801305be1ffc0c0817f013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba41b18210937b1ab43d449b98132083404a8020936f3494bde47d98b521f648eb49b38f82020a4a1c48721ed208e3338768881b10340d98943036610348ba8822934f127401249a5a2ca1ff47a58a1d22f525ae2e3930e928f070c01084350aa11c8e39191a28fbb01348bc469b8f6a49a2206c7dd0d36251c27d840d081e25aa4d1c43b14b1260632d832c92c713d4274469b87a61a6a3eed76d0fb9254e2189574929b10a4b6e97f102561e4cb86818a8c831be432048b58e6e22d4a64493d8ffa595a497c2eb2f091a6e3d8916f0d351aee214892f0dda5a6c80186970d764a0a49dc4f529291f760d987dc914f1bd4951469b881a103c34d47dd8fba208e0d789808fbb1f7441187b91262250c41194f5123e1f8448b893d12621f743da88a70b6225344b18953181e5d1449d493187be103c07488278a065252411c8a7081a103c41184f10a32209c4a648239262208c1ef9665103e16c449e48238fba208c93489310b7a17942e385910b1e0f7c0d989a3139e28d48ae9664934710a4c0e928303026084ab1482392620f7c206840f01d2599441191ef134613aa498c7dd114e253493489310366494c4a148a7881a103c453496ba9324752453c4f5293253d2413c0e909d6229c413983890d70ebcac547dd92d621ac3ee49898b7626223eec1b30822103420789430b6e140c3ee49a389ea140c4a6486b8b6e104420785830fc22f723eec0e90fba21aa4b5c1b312d64b3452349a18b9652e24cfc3bd2561267632d859c932703ac1e78501132649e44d4837f2a2e23123a9d5430ea5266e17d81aa932f13cc5834983820a2c4a4bcd0c91db6087c82b497785d629324b7c0fb0afe33b24b4c80712b747c44fd494183a65e3a49ec40f082220fa49cc3e7273124d61dd8e0e925f16fcb79917b0256243cb6d93b292531a9401249258da646cca7a49098b7a1ea246ed8012dd90c061808c9f19f61bf468148db85aa3a7a46bc67303a6453c4e095fd04b61c2c01248cd858a02a4b744857aa8a213e39987aa905b0e04135898290430f3c93c48078b4e2372373c6e719211ffe87c85611fbd1fb67e6871d28791f9e8d187c08f3f097405a47098e123aec10d8ffe8e13086410f8e948dcb3fb411290348db7095c16946cf872246aa363c7b10a0646d2360c64f1996010c30d46138c9e1dcc33f460f8c661a3c0124013802635fa305c01318f518160098bde8bfb004c36344d58026300a25ac0131371100e00989788127004c049440180262f021fcc0130dc90fc60098708805f004c0174173802605ca0b0c01302c10f960098a2e85f7004c5384283802628e20f6c0131475071e00989a0838b004cad641c3802626720e0c01311ad039e00988cc8053004c3cf40258026184a010c0130051006e032932480270094009906305060e1c0f683ef004a070c07381c10c1207140e3837106d6267c6bd8a0c80270bec00d828303da0fbc07380250386004c0e381c100420f0c36780d1145606d4060960313b2270c1aec36514490bee0f682fb12d236140f6802501ce24e41b5906285f70a0c0e281ed01ce009400981c100421e6c1e283c712720344497836b30210a0e0e281ed004a070c07381c10c120a0c1f2877505f6006c49c836b06ba3fcc835818108050bee0e281ed07ca0bec1f787c087cb070401281c301ce182430282170bfa1a021aec0e7004a070c0e08d771afa0c1c6bc4283804a070c07381c10c12071410b86050bfa071ca2b832483db00940098021050607b44a0835d077e02dc06997ad1ada1a5cb1c896883db071401281ed07fe37ac26a41ed8506006c5228d8b038a006c0f6428381ce0094009802107ca27140688941018228aa0e2c0e7004a26f20dbc03b100d039e012909507f20094073882d038a0f1c0db87c0838b0fe40db802501ce20b40e281c71bd20a0c4c687c085070094073882d2f5a0f2c34b83f9036e039c01286050bfa070c0e08243048205fc141877306b2284c510893d00360fc21fcc02501ce18142fe81c3038259ec04e817f0302090c14180310fce0ffc26a43f19422236c51442ad8b8e48320dbc0e7004a18142fe81c303820a0c01280e7105a070c0e082ad291e06da134c5a909f2482c8eb40e7896a269c20083f9136e070c0e380e707e20f34b0189a481cf12d44d3840104d226cc073899a896b070401283e5077e071414b869707f2283c4db86bb06b90fe61fc8401803624a21fcc96f07f2269c1e889b704d21fb44d943f9936e00940e281c107ca0d741df80b7052e1a5cb1c43f1875e00940e083f7187e21ca1aec025038a07049a983e4866b0f1439642fb94ce09a20f6c7bd055a1f020d8c21920ad068e864903b043a40120a5d0552032086c76c40e7aab624a2012c02507e2039c2e6814b12d2068cade8a4503621f0415086050bfa183c0e38cbf1a6245d41e18d4d1cea294a0d8d55b13b1068e0a583f1004a0b5c4ec83ef01ce25a428b8d3514be265a0a5c0e7004a052c0d881a31282249416b9549125e24142ab41a38362052c51980e70296068c0d883f1004a182c2fe81c300260704010840505ae1ad406883f920221a7c6b041b1829627dc073814b0a2e068c0d6802507d606141f880e7029616a42e681c30f82269c2ea88c7036246a417d83351bb106c617283f101ce17343e081c10786) (q (ReplayFast.packedGroup 6 0x53145364cbb8ea21d3c95b4cb184ae0b5414a4a6794ce25e2654c7172345150e37a8542993b1b0c88a4c998ede0c9a648c0012f85321e05a9551094224c2511cc5f28fa3112332cecb0cca288c86b4c7b87a60f74c274c738ce219dc012499b87d6266a638c5310aed319eaaa811698633bb4618927098b71d144da4c4d9da63de40838f26987f55e451e4c3d91124e72618c6ad0d4e24c2613d21b28aa47325f5c5310dd52e360b59410942305a45084b858f8629025adc2f1131929ae07d8c56949b0e44a9c430d8e720c3250ec52b0b7e535250cc6fd0dea2d7a508c15f004127ae1af8a9493af01dc01047b9990628bc61c41ef83de5802106c9c50b9a04f41369269149a055410682d72ce9083610685cd027a27141369269149a1484535420d835a055209ec26d02aa27143dc87b7027a083461880c11862041464e89d719fe10140d68c3f172a5f245f5866903960dbc8328ff32d223bfa4ebccff19760d8c3ab8cbb2c321014836420d827a05544e281ad0a2e16acaac85d514322ce209ec26d02aa1edc3dc89c507fe10144eb8257027a06b41068c9d172a33fc1d995491a42204465d89fb0f32230c67a420d827a095c3db87b9078227ac50886b12346230c3ca8e9f041a4dfc6728402942316ac52685d5118a55245ad8969170927ae2d589a9118a4544aa48c7093af055420283ff04da1edc3dc89c5035a30fc50885ab13ae287419789a90b562314463915b0ffa60e4b7580e301be27ac61e8f0b30a6046c0ab813116e9275e61f8c4d13ad28465c691a30d6230fc7718b77142216ac6268517184d313662688c5135131368ad91512dd631cca3e8c4c971b30fc52685ab18b617545c688c5118e456c8a887fd2dd627ec6398c3d28fa03946264b97895e52fc1944b8d8046319a5b3c1d323320a643c996b8942328742d28b8c93af1d5c5cb8b671422275c5ad4a6b938a29ac0808f7898e360f45cb4c5b970a169c50e4c3f98e25e9c5ca4c278bae3ee44624c1b83fa1eb2601ce872d261a940e34155aeda05525efc1c70ef526e628c8429091905560aa89b913892f761048a5290830f1c715453b947a00920aac9c502aa337c0828841193905564e2851702aa09b44e285ab2ab2175460d88c7078e1ff429d8ccf24d21ac48d187c324e21c5c66b97a5190d14ee4e2826d0b5626a446288c70ffa226c29d4bd782362f0229dc5ab018627ec968956d084e1264643869710d23b8c29d8cd69783055c5bac80d00152c3e1e985ab22852bc61f382eb06ae23e496e49b58d5a1a9c01247018e0226d2571d74b19512b4e32e875c9387471417b426d938606cc1368ce304da271456992cd17312b4e0d789c295870ecc0c849c384da34044e289c3144a2e624e1c1ad04da34044e2851702aa338a4bec7fd12f909b613681b313852ac631c92fe950f01b40bc4a718ef61e04360819294cb351c95e4a33a38a205250dc4350aa9270e13689c52e3a26e60d7917516e909b6b8e826c850726e4ac2426d84da0a0c4e289c3305e06b443c8b94938727144e181ad0a0216a4c288a1a938716a41df82d7237e25f646389a885070a0c66f89c512fa258460d497d99be271428b8ce11386321c8ce890f10de25f24e1cce114ca16a41e181430baa2314463915122ca51f48bd89c3195120764d4881d2fbd0a0e519826d036a271414196331835297e8bd80b70256465a141c18519be271428b85a90f82175446387fd22ca3d2c8bd812b0dda0a0c64393c519ae58d401b8cc4850716a41418a5d1951291e2d485d523da49ea403ca5f100d28ce52389c486ab1ff4b61426d946606b44e2835507be09b4bd38c7094db3f3426e4a6b81d256d2533c22b1d5128ce4e28cdf0b5228ca532cce111be335a52fc8c70ffa47fa3f1c7e32dd50d561aa8b94949b145cbae4a4791c2333a522c78524b920a63e3882894870f0c8bf440d881a35c251fc40d17ad002e206800a8fab10343ea47c7881a1f1a2f9c40d0be5234e20688d28fa310343e847cb881a1f2a503c69d0b66598444c889d22a2243450387b09477122c32d967094734414b3690da946b178c874454188361502323c7ab0c8e13a2519c0fb18b528be24d916f2c0128ae27886ba945314044b74a258b56349a510d1bf118d0d565cc83551695287607d8b4a84cf099c8024a1b92c22ce250cd549118928465cb873916cd283e0799281244222a24fbc499250203cca5349d38786074c1758a64938b27dc58789d31389283693489132345282ea4591ed0be127de2d589f7082a2bc24ffc3bb2ff927de4e981ad150d077e0ef832493e7017c07685e98ffa45944f943db87b613fc07985e893eb16dc61348d9a316243c43788d893a7274c3e98ac293e710341dd85b71e960644a93811b006a506a19ec3df22b6454419e886493c30ef40f0c2eb296e1042027c1e128de013a4efc2eb25f1274e4e98ad30766277a4e9c9d315620edc4efc417161e06cc8a68af093b327ccb1049d3939e5db457849cf85ae04f24e2c1af150d26461c38fb892ef103437b805f233a5bcc487811b026245040ab94f92756202a208c81f122e586c7858733028e104a207c71712ed103620685ab0822103c9e7495d8e3a2942498c7490e8a0092206c40d12625db451f4931881a257420681ad126226424e1c6ed29dd270634791f48423) (ReplayFast.packedGroup 6 0x175c73088c522a225bcb2683e92a8652a44f888888f1b17340628517170903164b68253018a16ac27f956714ba29fc4978ada818b1f9c12985cd0b56145c0da80c50f191f9e2e6825313821b0c51e81b50fce35324e0c96d0b56270455e8aed0a16008a3bbc71714aa35942c385850e9201543bb8449089e48c24e0c96d138136162e58165133500162e687c304a61f0438b8783000a49b42e583eb068a0594b78899a818b1fec0624a43820230f2198c3311239270628085ab0baa231446387fd113603ec62c842718ad0cee2e0833a89d703a40758b44800b17343e1896d000a2af42d582530b9a1f040118ca919fd00162e687c304a61734a0481b502ca172cade83c32d0220643e08ca90e2e001427585210e921dcc4da89c101b65f74521400592da094c2e687c11952145c38b81b5125e05940ca85251b0a41f4171821703a60014194877303022e44b3b4d998786464257cc4f315f1363e2c396449b1305dc0b88c3c9afb0f341e78aba9af3193cc024d7589424cea6b2c9b52b991f9e3f389310e36010c3c04d5389fe41626a6d2f50a6205942bc8ca90f821dec3bf871b0ca20094683c6c314792b76b8185788a0b2b742828ade99c3196c32784929937026c0c14c8b89fe4432521c9f10786604c2c3857508964b244448c91148527063b7839130023264a20977289d7335c275407b8a5615cc03d930e8f8b16fc29587c5036925262e681b504a616fc29587c5830a172c61f852b0286059497a920f26d2024c4d0442587d61484af883450b960614295853904ca1f140b292f501b626844cd80f91862196c43081dd0862026ca23845b201a438468384249143354c430d583013a51c240cc52b028618440b292f5134226740c1480181f62d1a3dcc6510af11e361f5940902ca036c17d80dd027e20040c145d183a652ca275cd4d0ef912c62e1840084a7094c27585ab12da2b342bd8aef07f6231c3fe889b22ca614c095981f15da126427985d115ea467457b83c70b8255d420d84b10d2e27048fa45d195da2b340958aef07662e846608af68af75574bd244eb84a6272c275857b0ba216ac4d488c70ffa27ecc29812b303e349c5b845d184a615ec29584eb139606142e585010b560ecc4d488c5118e45443fe916513f6614c0c8812b303e218497a84410cb617446bc919d19aa1e0c2e085a10aa6125c38688a101ba35922e8d2f50e6655f4a898ca48af713ac4e5857b0b5626a446387fd2f4a35f22bdc4eb139617342bd85ab1352231c3fe91652f4a35d466d919d129233722bdc9cb09d614042e685ab076626a446387fd22ca614cbd28d75032204ac05b857b19ba1e343768a5d194e1d3467044eb9396094c28085ab0baa2314463915b22a247f43fe85d11916326c40c8c8d0f0617043dc852b030a172c2d0849728fa31e4aa1817501ba13ac4d04c9b939632144e585010ba2322c46f8c8d0b56175446288c70ffa226c2138c8324d227062e687c2903320648ff8c828ba3272c28085ab0baa23148ad85d10f735de45aa45d1939614042d585d5118a47f48a887b92e3231e2213c5ab0186126496885d1084d07b64e081ec89d711042754819afe2212cc0f47b9aa8605d444680dd088213ba2bdc16517421ac42e19269234626f43b792f50af2060c2bd972684a717343dc85ab12da2bac56684f90baa231c64d87fd2f4a2bbcc29812b22ca0ecc6c48af710321e3412986ed0b7e155428e923d2019362e5b997a516a9362629585c1078e1c545d09271234651a23dcc5cd0f7206d26becd2716e5288e0678c3c92df25bc5114d018e32060a3dcc5cd0a021ee464dc5230f864432618c1650b964bd44c0857494d718c433f47b98a02173429187b9186244323dcc5cd0a4614046808d710bae326c46381650ffa35f42d58a6b13f61ee26becd7d24d136164b78c549ae317343e0910c9a0335c428085cd0a4606542eb8c9b118a05948a88d85081200167eb855b221615e4680921b000a411c40788390035361610b82e320f935fe12b8d989afb468c35885c30fce5544b7e84db019e45e264dc1650b96061412b83eb01b626346bf8d7d308e326c2ba4d7fa436357c19686010e9205bc17b4d718a02173429187c102ca35c42e58d7f0af254cc2ba87491986161c2cb853309b6033c4cd8c9c9aff17343e081651afe1c6403881829ae317343e08d709aff48b491886010bea1d2439787769afb06842bc4d7ba1123d840858eb69af3030c6694d7780964b026bac9fb30a604d46664ccfa54e333a6a8c0cf1ed235426b9c047261930c60b287c1078e30c2667cccf161535c62e68cfa9adb057c0b48a11111238026b4d7a515993596aa187549ac3061cbdf47e78ede1f9a6aac531198526f61e387131379354e17190889a9f1c4c0124d4d878e19c43ba8d35936a1ea2698ca7b150a09445464c3d987a03340104d25a5022af2681d047066e42c2680cfd70af2442c19f921b208d27ae68089eb152534061b58365159533fe2858aec99f7149451b910c820f3c9476881071eed2e46903824705c50bd617a9538943328645c84cf582ee05c40104ced81d22d42674cced191633a437e8cda99db4bb464686f51909338ec23921b1abd33863e0877a99af161ca074ccf962a1bf456b4cc5873258b2661c6af0d52009265fc0e7092130f661e802094db))) (q (ReplayFast.packedGroup 6 0x19c426a827d0f46316c3bd427d8b121c1c3ce964b18e5015636189ed24d2148408087050f060b6c53386830ef617fc32887170af20154c30828f07fa05fcb2d815f2896341413e40558b0e161402a45e7a78605fc0c085e709022ed2384c8ad000a1b0c37582db00e617344a48709147a279c63b85230ce227f263bc0730a023272384c5ab0e1127063bf89c10f012ed65338bb4940f40345038eb9043640ca503c2251d4122b62d580050d861bac16d8073077e17344a48709147a279c33188ad09e2148c23e8c732a661d142c285910af2175446588e70daa1a5c0cf8287019e35b2456c00500e61b0c51e89e705b6596cbbe88ad18e61d14b408a3102960a241438d48915b14044f2904b115a42da4f3c2db2cb61dfc3c0977d126218ec0d14709800a0b6c375894902021b0c03985cd0a4214047bc85d519da232c075965b216e239cbbe89e72096198c10f86d51da61a740bf96ef18911b9650387090dc9299e3a480430d0506c6023982a8347068c0d88221044e3fc24bcc97914ce3afc111903a98cf4034613cc27044e08648244c27a166087481949e7a16e412c4f38221222127f6bf88a3d07e106c60d8901a93db1c143bf93210e9224c44da84d504b627f2466d4330ae5153603a806b049101ce00283bf119a153412b89cf05ae0f8c3758b8513da1b8c4748bc5301a4af48e1807700e6079c2bc95a1052d2f1616b8257077e531c39e46e3970a0f8c16b8257077e19f445c809d002a092400082c5040201d451e91d9004a24c437183a493db2e1416b89cf04ae0efc5e28a650e7a27b414a4bc5970a19f46d0809d000200525c2c3e305ae273c12b83bf24e6274432c87c5238a470c35f8199095a1e1c14b80cf019a079c50881ff013a1f9e0c1883118791f164e892730cb20f8c16b89cf04ae1edc1df8d651a8e47148e186bf03321e1cae2829700962f144798e9f1b3915362a681010dd706b4002454d8a9a2334002892f0d861bac3f38a3d035a596c04b809b2efa30f4299940902be1f143ba8773061e31ca3e2c949010218242d585010f8a11fc2ba85850b2229b42ea80b718cd1f9e49785cd0a021f9a518c4811fcd1f9e29087c58d86420a375c0050d8624bc2a688cd077e1f1451e81ad2cb62524bbe8e9b0cc61dd43b98c732e5614c4375830f0b560e6461e80cf1d0a0a6c27886970baa232c47386d48f8b0014361892f0f6e17342d585210a023a1405b81ad25ae5e4c3e2812b2d921f9a4f3c517146125be2c2859109b9252628089488a9b233400285cd035a040416d867d013a092c0eb82492c4e241c3db83bf0d8625bc22592072e6a1d340b595af13ce0bcc0c182f10e5e153461e852123c125be24884930a42131c51e84c512620a6c2bc972b02be2222466cce3000a00c44668b85077e0b5c1f18c2712de06b44e7825724be37a41d284b328960bdc3be85f90c021a0a613c2571b72027c02297a292df338c4e883e305ae273c12b97d302d2060c38c896f0b2a32e25c2c0051ab62e125ead4230af12eee112900c970b17342918005119a06b44978b852cb65df461387730a0225245dd8e8517aa033c0668f3d0c622844a0486830af2113c61e4c278a0200141ff88cd035a24bc5c2965b00620efc3618a3d184e06040bf89491a5e3794022966b013e15e400c87490e8a24c4661863d2e0213642599438929316acc288948984f3a1405b80cf019a16ac50897b92f252eee0bf8bb5a7e615e2518c5ab12921f8c5dd880717692336018800505b635341f18c77035a36846d180cf019a497c50882571462008461388cd012a15e43b982489b470efc45c81ad07c6095c16d873d1bd232c435483a51262497c042c9cf19c60bdca2591c50efa021400e4da187c6273c12b82db0f6e0efc6d08d47258200444838549080619e40fe86b31bd2181c17b93269b430f8c12b82db077e1cf46f48cb10c6e1acc1d286070d1a1e5400e82f728b608bc0af818298ef0f8c12b82db00620efc93989d10cb207fc30c8da1019e033461e8a11106231dc0c18cc31b3e52ca6d0c257196212b49ce81d518ee008230cc25711b627441f189cf05b600c43db83bf1aca367433c80850c3252ca6cec907257e034c1d2801f2896532a6b2c3e304ae0efc39e86370c3318643594d4d800a0b6c2e686c30a4614048414ceda5ae33b2418c187106133060e996b9233131a6858925122112e1651b907c94bb481c9658578930f4c844c34a078e123a8a4e1d1db2d5219f4bc789c18c7624c24b7c3e3077e49cc4e8896f238a470c993948492df0f8c12b97d324e600644e1494980462c62497c405000922862918501189918de14d8637052922365228cc2903331dc6614177840e05dc935480184ae03f495e800f052a0a6ca6286370d661a349cc41198b3204641d247e781d248d23e2cb51140e20023c6c93109665c52212cd410ca65b644464253a40e1dcc3298c690af1031657a8adb15de08445664005800a094c06288bb12da17342128af70f8a0eec6608aec884b03144a485cd036a145c0028253018a22ec29585cd0b96148440c8165084a15dc45094b8818b0314002896d0b9a1e345778af509fe237c57b926914811e362e681b50f1a16ac3f3825304ae50246c280d91b311f9e4b687e70b5626c455e47e78a02094ca0480050b9a25b40da80c50786) (q (ReplayFast.packedGroup 6 0x15d40d185850b2229b20efc1d7000a24bc00a889100aa06b40808501129222b41fe83bf0d8628f44e18d412efa05ac1ed81830af25fc4803834b0e32077c65d49c392f2052c7b78001051209e414386311d161a041d286011356193c0b5816902be4d4433282f6929322b46268ed3129242da0ebc0050a0217342918055125e1a1c00a889124d244440d681011ef2075c334866b01d63192322c2210c8924be00a8891000a35340d6810105b602749348dc51af602dc26584f121d6074c418c5ab1061224600a86c30b9a148491b415182a215e23f8c0eb01d22d3a3e8c9ab0d01038e2fd8eda81bf038c06f87d08ccb02d46c0829c8907095c8dd82f70aee166c1d240158b9a001402a8015090612cc0d68665003a01d495e81f90e7919962e6800500aa005424184b3139e06b416b8257077e0b143dd81f92346230c39e82970c7602dc8e292bd0e5a025403b82ab265210a4246812b09e261ba259d27313a219644e782d704ae0efc3dd91c303f247148d188c30e7a0a5c39688db050a07fc0668d3f038628440c14483800a00541f182d704ae01541df85cd1bd2120c0b58a4511fe12cc13e89b50f7512ce2418015000a27441039273077e0b5c6f4825707c629142568e9f02d623fc02a85cd0d7e1eec8e186a7052e012c4794483800a0054497827d01ba0b5c6f489cf035a0f8c12b8055077e17343dd898d0f262994290850111d2497c14a8bc505ee12cc30091c5003a01d485f822f0cca124c96c844122b2120a332c257112248b43328579028e1fc2497c015000a49cc16b8de9139e0f8c12b8055077e17343dd898d238a0bdc4c784ac920f519417b48ff84120752241cb6b07b223fa13ec2d704ae0efc13e44018df22e4a1edc5790cba4ebc65f401587b6100400a8055000a173448381ad020210142908483030205fc04b809b125d120e29081ad020210143dd91a30906009c74d94452b525df2241c5c323461ac423e8483275e5cac9a8857909ba057c51149c1aaca1a024d5c4490c9e15e24c3c585262d25261438bba925f30f4a0495390732230c3dd4907802a0014456c1ad12911f8e249848d0c5e4a6a2f3c531269110062e6852307b724bc4e0425b84563ab20ebc5ab03ae199c5d98b2107b62f6a0ebcbb90fc62c9a00ac0051ab600520eac75106b105462988754802b005404e8d4c80ff096405a404980da01c4a5c401583ae00141ff82db00aa173400a80490f76468c3588f691b1226ac3a88d07005101260eb8015000a01542e6852b07fe0b6c1df80491d0a37a429197f108526074af597150f7600a422486750921012616d80cf019a28440c181c30092112c48340498af201fc32e9805138500560eb800500aa173400a83ff05b60efc0a887bb0a42170416d83bf1d0a05ac02492bf0d86271c0c1813b01a622240568a4503aa33842248675040a19820eac5c1136a1ea434a802882a300c42928e850f7617040b58049257e27f42bc85c10e9e1d444da85e70f5223e412d8028809314ac02680490aa100560eb800500aa17340a881d507fe0b6c1df85211d0a4afc3dd87830b821b0c20093391a8e005400f825903a60a4c1d2944b0f5110062e0852b0aa615443c98401092619d4014980504b64d4434a4401a40e4cbc1244151800a0b6c02a85cd0a4a054474241d7946210040eb816b013222b20ebc401146200141ff82db00aa17345cb87bb0d861ac47b48a3d1b1226ac3a78751004a19ec0eb4401880202745cb48318bae231c3fe94f9158628a462144019462261c00283ff05b601545cb8bb5030620c48d185c30d621b0c51e8a5d2c4e19d42004a5d8e3258f452e857908fa0922418c00505b601541df85cd2f2a59cc41841d585b600340ea8014976b0b6c0b4815f002a075461e4b97930e17342914a6b8e9e0092384c5310e1128c66758986842b08542ba4015802a090433a921693570d644d5835683af075c00a49ab85e2080c61e494183a62e5a483d207128105466a3803107fe0b6c4d5860113fa241c327865302a2152412092e70f76034c13f898d003e0bda483c3ff05b60efc48380152c4e4afc069827f003e20524fed21b128127b6225807e915b025445648319ed20334508818310621c640e9962725ce57f49038d290af1279e90d947106b1271e225820300fd20c60678c3d14ba0904000827f106105c60b88d6a9387468c3dd49c18a0241f24d5d2170bcd261e280800505b641f24a0c5e70ca20922456c1811ad630f2384c74f1355179e1248a6b04810aae12482410c624a4a039c9c70aa5015600283bf00e60aac02a427d8e7a35dc14b405580aa01cc93485cd0a02148464e405580e600141df805527c6173420381ad07221b0c13e810f115a2504bbe8949130e19c44fe85010a42179c38449878f023a6c304809b282525061df81ad02021b0c9f191db0cfa270c04e8a3d0a423a141248d47259509f6002805500e60efc0d681010d86101c1c9839127c622b413e977d1292250451e89870cee31cc498968117d628c4ba385010e12132c6e24987938218224a0c5cd0a02148488a48ad8a021734291805500e642223ceceaf20c6087c8144709aeca418213ec67d04f91356831908b044240a213ec77f12821dfc3c089870c765e3a08cc3a5023212cc2bb405580e600141df85cd0dd61c2436189ed00aa) (ReplayFast.packedGroup 6 0x264c62983cd128905661e78158961f5a0c4a78ac9161e2ff2616c3c3030a0fa417588af2e265c540e347478e8e30b26a6c71d021e618c3c0877b05de477a6a5c6c92115287e2e18a54857716dc50f803905764dda4a3c5bf128d2fe60ae8bf89a9303bc02f85e8934f13649148433134d34fe008800d02f134e6c268ec89a67014421d4d3187260e641a94d2f8eae601432d89a0976717045d94d2d88821982694c5290ac5345e3499484945b0e245164d1385e204eca664d078b6234b2682c66906de33aa67fc2eb2eae1a049a3864f14c133b615a8d3299d741947478ff288e30da42384cc5a946246a660cb8500512dfe1e2985f16fd300e26c84db086a127c0104bc1a7ca300a097c12f178112c635584b0997f0e641778198997700840e188b890c70eec34e85b313b517ce43185f2861b0c349ea41f187a607c2151c2a306851f463e8868697bf1c5c5ef485190a2207a65cc4f529ad32762bc8cd70c0a47d2238c6690ed90176238805d19231f2cad14c77827204fc0104c5b8b820ecc1e39853032204ac05b85530f26469a3bbc5b729bd06feb408776837b06f40df8864913f1bdc1da889e8a8714a42a149dd8a525394a45493b83ba0082428c5291a71213624c893a8937126c42889dc861b246c426891910b60c324fec9fd2c4531362dc855286fb0f4439c8367293a53f406e8919123e0b3442d87e103d60df41a14c1b8776344a425c1d32332330442584ae97775f1c5dd4beb8a52520ca644bdb8b6a1a8406495f928e618320c6cb67031a25025ddcf0b3072586c08d80f10e722f025dac44109d11c0639c870097670f1c3d48ee32e8d2dde5bb97468d5b0f1c356862d0f512e5e1e386ad1b252d6e12b83e716b52e1624a8651091928fe08d8a3e96d71bdc1b694a4964f051c4b54a478786291a548c517157d29b61bd95f294cf09e4257499f84ba267a52ec2fb096928c617583e9030a263412c83c32e2a28c2526c39907160c9a523c1d319612916afc8aaa946734544624a318e2e5c4cb2481c702e650a2511c4990f5613a42ae883e94375d2c39b8cac905b51fc5a197c716d50cf61e98a1f075e4e4c19e882d1acd27fe3db8a5492ef4674482915b1e1625dcc1c48ff8d4223fa4fec52710d10eae1d583a9154d27b6b8c8c0a91ff0eac773838111fd27a62868a4693a307f4123499f87ce4ac24c7c6a31519254e6b08020928752ac3d548ffabf20324b7248db8772282a10ac2150ae522e62e08952884b140467f4253884a094a40ac1872a41200628a8d868fcf00f49ac47c594ce1a1a18dc31b19211e361e18cc48eb70f9c60d46e3878653da313c1411435186623d89428b2b0f844cf434d8c56472a117c22f069915363da8d16841b001410644b584ae236a259c7711a5112b6adf8d6286330f9c18c448387ce12d2205c6250815009e2028026886f0fac6a543fd844e10da1edc2250c4d09f605a802083ff0f1439087a282ef199c20e8474810b16a44ff40558942606a00ac3b325e5001600283bf07fa0b5c1f18407000a0ff41f182d704ae0efc2e681ad139e00540b588ff0b56015404284b324be1eec0fc88c323461cf40fe879511725514201854d016e0f6c35f86131b721cb434981832cce04ac2789792810b05ac47f81ad07c605dc1798ce319862e1495e873c80ab0ff4002801502d623fc16b89cf035a0f8c12b83bf0b9a37a452280550f7626d439e827d052e603446d804b2c85015616b89cf035a0f8c1df87b702ee1d3440087c4803b0d2c542401587fa005400285cd003a01544e781ad07c60b5c12b83bf0f7607e4259878311861cf492f8403301a12b40b491c50b2a120a02ac9cf035a1edc02a80dd11d207fc2958085031216548ec8a1100ee15d2042c1ad00aa497c47489cf07c60b5c12b83bf095a1abc3c68619301a0a545e282810dc6021230cd1c52bca0bdc3ad8572895b0f8c16b8257077e1cf44f48a33301907fe8ac8d3080ab273c1f182d704ae0efc93989d1170a470c8e286590a4600c466184ad1aa20a5c06681e71a7e28440ff87e6803b00141fe89cf035a0f8c16b8257002a0efc2e6852109fe01543dd861901ba09f4474925f14ca263c3c98de9052a263417b91c5003a42fc96c461987c60b5c1df927313a2470c8e289c9095a571440a4055939e06b41f182d704ae0efc3db861904fa497c5328de90c6e015414a46198f6e0f8c16b82571aca2e146a386192fa5263e8ac8a8a902b0f8c12b83bf0e7a27a44c7881486ab45941aa49c78ca215ca4e1ca8b2ad229f24a4c761223924be0798ac6920f2a443e98a748f5b1a7458643fd800a06b400a81df8b56077c27f83fd01e60ff41ef87ac915b011c21f48919f4e08847ca4831b03e1a040bd89aa86ab530c1aa40238a22008a3d6d20307f91baeb958c3c8c3713fc7d243fd804629e21edc74f0f590d2ebd28a7a83bf559c53c4055920e0a0200ac005002a29bc02a41d79eb2042c7574055800a06b4080889103ae001400a805503be0efc04d809702fe060461e8a4d080d077e375810100aa24bc00a889124d200141df85cd1b8a35ec05b80cf019a13c49f18a110a465df44f68c3d281220c202ac1d7000a24bc00a889100aa077c37581010136025c2808c3d2812057c45681810a6602046b585ab135259bc46587fb022e02dc886847f0c36)))) (q (q (ReplayFast.packedGroup 6 0x340e2e581652812266c09f96d5065131f61f585cb02ca036ca04899b027e0264b064add8b4a4724294937c948b2914576425b84b641fa520d47d152906960d685cd0f862b740aa8d03034a08062e684ff148106961e285c30f4a1c3c25887a70d4a009410088bb0b9a069427f8c7c9a2b0e9412e8161030531f63ab9119209642dc19c8c7c834b1c3c25886a5004a08042e187830a4612e404e8baf034a091c19081829a0706b42e687c319530b9484a4add8b960594a04899b027e3c4c0d682e50b9a1f0c56e84ff2ce92b7617285cb281205944cd813f0b9a1f0c1e285c309621e9c3d286a50e1e070465483eb2456059456e82cb0caa3272654c3993066060a55ccae9157255646094c7d8e6e31be608955b15cd257e0a3895e98d72fa46054c6584020092629d1f32f36314632e8578896317d42fb84b0989744d435f48db91b62a324d0c9a105f5312690e82d2988f08043398248988b119487b4a538e160c7452941d783ae41f2621c58729b90f9699383e498830b34164864d074130ee1cc838b2c9130e6569877e843f415410f8ed8986f4f343bd430f8ee619cc187802497f750143724a53a44e294a5fbcfd70ac243b25f9c979280a052a5f4c3b70b56063a5efc5cd08b613e482c4baf8cea19ec01241a5830a06925bfc1d92c2212ba5a5d47f15290c9e1f58185264e07041934b43a96e2a8c3fe9561296e2eb25a0d4f930922ada595cbe911b22e9a58cd3d70ab20b320a8c1510ae900261de8008958f09749ce4abb8bf217d43ae4ab98a2e2ba2548c6692f55173e35195f90b9e2c3253cc82d0335276e34f89da947f2dfc0df4557a372155a46dca8b14ee236c5424a059836231a4f4ca8d2ab62cfa4ddd061080a42da10ad20704291fa65838b0514162c0239dc00515ee1a8c55547058776553cb2985d323e220b22e7d1f10be111ce55588db15dd11162d485a517250aa634f83b913b507868c585e8837f06fc55c81bf02b228945a041bf855205642e78473037e11141de820d03c25f341ef85a9140a2aea239c1bf088a16a41de820d08e6175446288c722a251fcb608b42837f11142d5956716a21edc06a89930e0a06fc3538b472c422d2c5ef88c51a2a2d0a222c4170889144e2858a90888b1114595896114f111162228a2515922a944c989d9157d11165a88b2b132627645a3435594f211ccaac42a98b9e1fa40ac8355169e0ef41548c6f0a262fec10684452391144e56389e92ab231ac27885130d763192154c3bd055208342f88445918a231c8ad94b72c8e0bac628435582b21fa42e7873b088a26ec0a1820d0b52174c462915b2c8e232c44b88c722ca1ff41de83bb06aa52dc0c88d6722f60b6c17580b70d2e1bb45d78abb11c23124b209835188e106c40049bb841a16a42e988c522b6591c46383bd22ca5224a5b82eb189511160ac87e90b9e1cec1de85a9147e14e446c89bb154a0eec28b85d5118a231c8ad87fd296e0bac5f983d7088a20b40ce4a3f947e2fdc5528ac18a2e237a51fc3b914162584560473b94f20ef42d49633165608342e988c711921f6c1aa94b705b60bac58c8b430cd21cec1b4876c905b017c51f818e8fd305642e7841716a230dc5a585ab169e174c46288c722a222c43fe88ff105a0f2c1bd8565031e2d24095951d14a2051c38784130fd25bb261bc33b169216945a795690be22d0c462816b22a2213c209412f876e612405d818f006a04ba2e7c15924d9169e0b5875106b2197c2bc44738a0229e21e7c4eb157905665bf8159079e06b461c43cf835a11cc55e8c570b4e14342e78c37000a30b40aa8c4518f60f3a2e7cabd08e6315c28685a718be30dc00281550b9e231446391510ffa29b4a644c37957a11cc62b850d2ab22fd2239c1ad157a11ccaad8bf5185a08346228c09866251fa239cc0918c20eec62f8abd0b56556c5fa820d0ba6282c46388cb18b21ff48b28897028653e48bd8d67016e1bb434b96410656140462a8bb10112110c2394c0998be2af42d581850f06556cab48bf5188a468c1f482eb115e580c390870f0cba000a4c9c5c313fd0aa64c98ac683eb07d41544bfd8dd20bda5f8d0e92242406491f90fe927b16a428b89350baa1a5c463893d2e4d2b8e50d8ae296ff0cc4b004b0f99c21d724d6cd031fad26860d093c8929f1cdc3a08ae68f1f45943fe83bb29f23d2c3c780b702561a5c60449458e6e250a43bc36718f921be1e18d4c8ecb44b4861876522410f362e186b116fd096612c939c82b305641e6894518822ae41e9886f2f7a2fc44a7820c90df05641e6894518820fbc438887722a221bca8094fd28fa17c40aa8733186e5eec61d494582b20f344e58ac707de16ac4d0894502a926862d58165135a55a439993e71575253e280894f0bad264eaad8bfa929f23148a89500928b1cdc4d648ff8e6e582a410c52b02ca268443092f483e30d940f843cd879a208410689cb02b22ae46548a310b562afc6be8abb0a160f3a410c3cd13965a0c5528ab9078a1c5c47f8abf1b1a1a5c1e9961c879f1d04b0443cd879a208456c8ab90b520ebc1e748219326253c62143cd961e30b41e688211afa0ebc1fb887307860fbc6c8917d06a920861d785a907de145c70785d50d2e231c3fe91652dbe44e46c182e302561bb450a43cd961e0f340ac8ac8879f13fc41043cd985a) (q (ReplayFast.packedGroup 6 0x6c416944d78b9a47cc15a82130ca612442919236863b34fc5f98079043d04e609c8143063912c69fb8ab1065104e62d5831d027213fcb6783bb08e717543769742804f0f8c47480fd3012079412e89ef2f3e009a204d1f318a2084a1aecd3f30120e44176835c81c710240718ebe881310249fe9004881308942fd901a874f0acc4748bf2843f087c86142358b9a013447881a30f7633fc11a814306f2323c18e423587ce17343dd840719fe0bac9048001046a25e472f82b081f35e6424880f886f30bac75981d918ed096e8f9825b268e1d6431f425b84b65a34013431d827213fc59588df06390d7669f817930124ca403c934e86633a6c013825b23e65a3218ecaa12ab22eaa11ac5ab09fe2d0cc12408d846a17c446288c722a21ff40468a412ab60c7212dc5cd04b50c76a3e8ba2811b02345d5425b8a4613fc12d89ba84ef2b9c46f8ae0846b2a74aad8ba684035d5c34241d98312267a0d8d35d1499068e2e6804d036905b657a847315ed04e65d6955b154503e654c955b17490236ab08aa0809b013407c81ad0b9a02340c081390afa03e417c804d05d65cec0d6808d0272058c96e978526da1d7c7598181041222bc0c2876f045e1dc40b6809f08b6430c87f901922423eb4321858a82db011c86190192242089c5f8413985d65cec0c0816325ba082445785cd0f7e04e4194804528be0de49a6413983020bac0b192dd041222bc2e686df26b61d4c1bc8c9b053e186a046c04d05d6058c7598185030604ac09c813f18ee266c12e859315e20e9c8e485ab23b9015e18f938e809b06b407c804d00ae05b404e809906f205542e6851d1ae20cc40d8405782da01342e6805704021024b548cfa80af05b402680f90b9a080463e870b0e3a023402b84b10cfa33ea046c71d0e360fac0c2808d0eea311c125800114a505b6100804d04ee068c18e816c83631404a3f8504834701341008277035a5dac2e6871b0e1605b40d8945f0812068c28e93a328f608d488641a38b56068c2448c8a834705543bf8ad31476068c27881d90ba905b60d680f9009a035c204816c84ef03e42d580d7035a0fac2e6816501b6340c1bc80dd027e583464d8047008a147413b910d084a3e44280850506ba265a13bc0810dda1dbc3ba8579271247cc13b84d7084a1404ba4899689af173428e8c67110a0fd454d42358a022be20b6c6b902d9080607c81ad0b9a1efc026820084570ac44bc416d8b9a13fc29082e5222605b4167404d846a03e40d6804d09ae08aa2bec32928c21f043c044d78b9a5784b548d52864f102c44187e6845708d40268d0304560c760c08329008a0c72115c0f9046a06b40268d030b9a08ac18e96b9065204e43e08c3705ca10da18ec1e5280a2aec3be422b809a06b409f8c3b07d6060cb0682e52fcd076646387fd118a45445a5956128fe2e8a02bc1d900ad01360d682f9046a08ac63e8155042e1c743af80f90b9a01340bf8095013a060404c8453006245e418e87c11fca43fc5f88561064d0c7638e83eb030a0c7491383a5264e0974068802102525ffcb93404d835a08d41158c7d0e3a1c2c07c85cd009a015c25887750cfa354a258c24b048e023461c405787d60614000831d244e0c8468a404d98fa055438e86ed0b9a04fc0ec960d0f822f7c8618ed920323eb47c180570dde43a456e842d009a228457d4327a77244b2115c5cd01f206b4193421f9db2087c11582130ca64482204c5cd035a03e43e043278f8232a213ec52309ad08d611a80f9035a0c9c45b837904f908c611d8231188109f62d5875702aa17343df85d3118a454413e912b225a1d8c8614379a8123612193c0f9046a0c9c3ab81ad02aa17343df85ab0ba623148a8827d0e6e44b2193c3eb0b96059406d940910423614344935d027e02640ec8c9b065a15f42c385970a621c9c319863930461374123943b049509f6a3f8c6e846b03e40d685cd0f7e32a207cc783078a03e417581631d66593496e825d041231dc19340f989fe06b411a80f9034b16ac2ea88c70ffa25b452240f98a0208d406b8cbf034a1c5c68185cd0a4209f407c8d4484fb175c46887e1118a454411a80d7034a1c5c65f88b71a0606b42e6852101f25d9c1bc8617243a09f409c818105f65a9213ec717116e293cbaf839905da1adcb5682fb0d1e09f21bcc0d70e2e340c0aa83f5054e0c3ea3f8ca481f3027433e84932d4a1df432d80f9241908d627f81ad034a1c5c6818155046a16ac2ea88c70ffa32fc45b83c51b1a0c3c2e684090a4625b41bc4409918e1ff446288b1013a19f43be96b10e66110422c8563030614a4095913915dd08d62808234861f5be4b0286111342266c2688ac702c108d61e281a50e2e363465f88b7046a5be4b0297690c225d144d0899b09a2373c0bf96a4846b175c46387fd118a22c48fe9151078a069438b8d8d0d4a12c450f8cbf116e06b468181550b9a356c291837920fa08d4204877c846b0fac11d830f0ce608d4b5c82fb18910de617c8717116e0f146c694e70d4a12c425282170ebe1e2488490b121b60de4312885f10fe23b420586ff1f4631ac36b817b18ca26b26adc09d0cfa1df4b588733088216062b1858109d132fe0d68cbf09fe17341728d518a4241f265fc1ad034a1c5c1e283eb09625afc6c682e505da32fc07b80f905f631dc19480452c19) (ReplayFast.packedGroup 6 0x240c21d899d0946266ca0f847701620854742824705b90c764ad85d4806f16a42398036834b050421a97e3276904de57b813715d1054e5ba815281b3036427f81ad034a55644e58027182e25a45ff41a5835a036427f81a481b306b406c831d0b56556c4e58277183d0c762d5841504ee2bd206ccc09035a0c6411581631a26173413e80d9063a16acaad80fb13962fd218ec99b0b1e16ac2df80270a2e556c2ea88c70ffa306c4e58c2117fe1c5418e985281b317341158c09035a0c640b18d1304fa0fa42d585cd0662163c2cb81ab25ca036463f43318b560cc420a8aaa866316ac1db896d11b20fec57b88c70ffa1c540c7831d82564da213ec5bf001e00340a08435128e060c2cb8041013609f218cc5ab063216acaad841518150c6620a8ada84ef1cdc07c426b8386607212dc6c305c20f2211ac97d2f4908ae0d6822b04b6272c11a425b835a08ac557925315dd08d6aad8c18845716944b6857b004e06b4566955b17fd04dea3f9147142d03e627f894281ab0dac26940c7af9a32ba046c9912d8101364ff858d13261edc06a87170f061dec3c080430c2e1adc30386910b2a1d72013c2f9147e01342e6924f0b9a0134013808d026e1c740a1841701f2294406340f981f217340268027011a04dcbb5823504da472446288c722a251fc11540f98b9a0134013808d026e5dac11a826d082e050c598895d239228cc597408d81f20232071c3d91099023620b804d01c6023210fd55b1515038e2d58417004e01342b2821f0aca038a046c5cd011a031a11ac143143a351433e809d24b6060c2b88521092508ae8b2918b157102363dd808c8363308455591ff182d04deac381b481cb2db4a3f8b98818f2cc45bd896114fd009e11584170b5604dc013804d036208d45974027809a08ac20b8b370b5604dc1e28783167a17c4ab488c511922cbc45887db06f253bc37680c7004e2ce2063c3e701ca2e345488b16804f031c013422b92da08ac20b85ab026e06c4026823516c6264c4ec8b64846b0f646cd422b92da013420b85ab0456556c2e988c511622a141f3804d14fe009c00480c701ca04f2115c417009a087e2d5955b1385084ebe68ca683630f143c18379081d068e639877c826f04dc0d18417009a29da0d1c417026e013446c8a8c82db20b4785408d8012023209bca25026d04e63a68b8c826f01340d189e92ab60ef402685170bae231446391512d825c6459740e583fa57d2063c2eb0632257cb0b402781ca009c0468783078a031c02685ab2ace270a072c0e52392232c3fd802701025aea072c027011a1e0c1e280c70b56557c02680e3967a55a459740c785d6087a046c08d01f2009c02682f90b56039429c814302da174c46387fd02720ef4c1982eb01c6259c55b8ae916822fa41eb80bb018e594caa78149081a04da071c2f902860ef4c1982eb0b56174c46391650a72038c2d58aa9125a0f5c38241398b56174c46391650ffa2bdc09c8a4482db16ac5468a770d462a0c47e9165027353fc3c740e5811a16ac07c802702da0ef407285d3118e232c46887fd11ce2d0405b8139162a2adc2e783b717d21fa4095983305d60bb457483d72a9e037456384ff0c165f2c57f41398b561ff45a080b722ca0eeca5b8f4b1ace0b9c175812b0d2e12c409c85cf04d61fa443684d907ae13c413b4139955e522455a40e5809a236c046c0e5028603e401381b1077a60cc175808d0272556c1098c1281c7038cc2541398b52174c4639165028653fcb67408d809a27a402685ab01ca0234463892a811b1ff48b294f922f604e404641b18b5606c4aad85d3118e45943fe91ff22f6305c09cc6ed0f1d0396aad80f901ca06c401383bd307e04e407285ab0ba623148ad82eb2fbe304a10fc379306506c6aad8c2081cb04e42d585d3118e459407c81b101ca084e2d5881c81cb0f8c2d585d3118e4594462955b01c9082e192800106f103960728c0d291230420d8d55b1832522460f4139809a27a40268961167a2b0459b40f987de068a071c6ed2d9d023606180c1166901e68f982130ca6124a013c04d0b9a23c409c8783011a009c09f81b507c601e42038d1b17e60abc18d805701c6233c3d140798b9a013401381b502721e0c478837902f60234202807901f23a6c34389ab0d0217e4390862b0eaa335cc0940f9a3e61024105857902a25c0cc02858505de59fa03cc5cd009a009c09c878311e20de40bd813f011a04f42e681b5080a096c5fd9816804f060c04681390b9a013447881b501f2009c03c8169043d009e2e6804d036a060c02685cd11e204e404680f9080a0d740b48331080a608c58c929b004d03e61f1878305d653bc67f96e70e1e03e42028d1b045503e674d8de917b9023609c87830b9a013447880f902860de404640f98272060c02680f903620cec04641b18b9a0134478835d05ca101445d808c81f3060c2e688f105d63acc904816b27ee06d467f80f9241a082432d8a608273173402688f103460f8c3dd8407027206c409f8bf3055e309472f831a836304e42e687bb046a0134478818300f206c429596cf0e4a0c740a589792d6a1a049d785850ca24e5218ec52b06a24d1c2c296b501c501e669f980917e60bb403c81788363173402688f10962060c09c81a307c61eec2038235074e0c740b484d7029625e431893d70d02))) (q (ReplayFast.packedGroup 6 0x552400e8a7312d22e0a0acc5ab0ba6231c3fe85d714e6199207dd81f06225fc206cc6b10e7900debe68ada804703ec0d6896d00462af42e68331041a03ec01180d90c361f040ac83b318c216ac3ec851718be175449a88c70d2e1ff401b8214841b16ac1064331804616ac07d81590a2e175446387fd037e0cc2106c02301f6056428985d5118e1ff42f881bf87a61062011c1bf145203ec0ac802301f605642d5844507f5008e1ee804f074e08342d588ff00463d0c57584f1084a1aec276466592d2333230dc5cd141913b60278af715ea0d041d3444587520f7493b43a794e62bba0efd1fd09d906fe0d680fb8b7e0e9c30d81df0a2e105c2e684450b5603ec2ea81bf16a2231c49a87fd22ca1a5cc298a5f158511160278517068228a45a785ab12890e9e2df81df082e199422280fb037e2d441d38b488ccb105c0ef861b009e468c3768a29037e26bc5a4461b83be105c51481bf12d22d1a30bd47914fd181e16a821e83b30f0c0ec837905d64824759893a8bf70bec12c81608bf309640549182857716ac57a82bb19a5085662a85ab30a62b0c214812b016e08522f8c3b32d9517ae4fd8ca48baf35a457745cf84ae0b5c1df873d1bd222322dfc20d009d16960d68a7a8b17030c60b4589afce34022bed00318fd15ee89e8ac28aaf13449ce4543871261120ffc2eb078a07fc39097b48a3b05749db451199ba29cc646450d8ab6055a285c50b2c1114162d5985082cb05944a342318c6208c2280c5bf180513e61de8cfe89af0e645bb44758b5e150a22cc55b143507b62c881ec86ab061c5ad4351830a35fa18ec12717f909660668258854b17044a64269873219920bbc50702ed07b62c481ec846b1164430421f87862502027c417043e03640278027165a2cd41d99621118e1ff4af99590843f105c10f82690b5608d42df80d9009e29dc59f8b3308521aec27885d5127a281210fc269046a036402782a5082e16ac0138b2d14ee2ce459983b31352087cc0f42a5809e08d415280d90b56561c2e988c522a20c74c2a84f8863b561c1aa4269846a16fc06c804f063a11d426b826d0a5609a42d585d3118a231c8ad8c1b06a113e66938ab484d3009c5968b3f04d22cf226bc5ab2ace0a9427c845b0b9a148c11a83c10e3e0c7406c804f167a199c8819293220d11d618e80d9009e472446291510b56559c1aad27d16790c76152823501b2013c8e488c70ffa23148ad958708b616ac2df80270b9a144429190b1063a0d441dd8e0f29f2306c34b80b729b90d46bbc8ab6863b2cb47c28b3e8557525c4bb405d80ba11d2027c417009d09de4e6900c843f204c463404f846a036402782ab2ab62a3418e8a2b0bd5013e15282352b0e0aac06c821f009e0edc2d589d92ab62a0c13b89c506aa0d44c0f42778b5609da027c0d9054a08d41558027009e561c10f83c113b2556c53d8a751506072c800871f0d02193c26b88311389135e39b901686ab5804a3e83550a0205ac42b42ab81b2143428882ab0b56555cab087cf15190aae15280d9046a143426b85112b0e087c2eb88c522a251f4b00850105560d5416c81fd22e2215a155c0d9054a08d428685112b0e087c2eb88c522a251f428084d7004e240c28282d903fa215c0bd817f02d61554ac282ab277224e2282c0d90b5626c41aa44d781b2143426b85050a2219ac2ab955b15191436aad8a8089af0a9411a80d9004e561c1e085c10d0e545426b821f2002556c53a450596521f3c5904501aab629f21a5c9051acd08d611a834b155e145c2d585d5118a454411a834b01b253d459b4235846a1694ab342358696036453b8027165a169411a44f3b08224121a5d55b0696036420b8a848697556c01380d9082e1694aae834a89af556c53d44b1a07e438c99e8fce88e701d403c440f99b6107466443c983fa5d821d5c03d037220a4a0b43a7924647221aec3872f510cc60df97a518b10c764c78a828633057468942bb8a1a0c72152c0d924d905960c4816484d717042a9425b999a04d46414121828a061c090422b99ca0f9c5fc8020842b5c9c90741b18b7e154c2aa852f086a266a0adc16302b505962df85a1093e251a06cc1ad045603640aa85cb02ca4c3c12d821504d614042d587330baa2e0446387fd2ab206c2135c25b045603640aa8215004e00542e58165261e1ccc1358997084a0f4ca7e891722a213cc5568acf1f0a0a9415d426b84b608ac06c8155042a172c0b2930f0e6616ac5c0873b15d9085611580d902aa14ac12d80270b9a170413582150e2a2e8429084ff0a9e050409d89031b0a40340ac82e1210a0c1c830426b8456170406c81550a56172c0b28575261e196c399825b004e16ac13583192d8a550c19883cb300a10943d7855307560d4640989168633172c0b2930f030a14ac2ba85c10f064cec32d8c3100ee02c425181c30c0e22e43aa8d13004109ae2d5852b2afa13fc8f4831884b706b411580d902aa09ac16e85cd04b50cc60b296c507965822135c52b0b9605942ba83eb01b630c403b80f704d50b7629585cb02ca15d4987865b030a1e0c924849d00525fc488b8c3126925b141c38d8c842b172c0b2930f0a5615d40c287830b824cec10a95431a2630c403b80b1197508562e58165261e061429585750b821e0c99d865b01ae34bc3aa85530a9e17e430381410276) (q (ReplayFast.packedGroup 6 0x5eca052c631047a1a0a01cc5b7075e5b8c9bb94a5007221c443986f30df61a6434e8849037a1ff47a5812d02620c0c43280a501961fbc3e387c911a603c40fa43119a92066a187c451293619443bf42bb8852599c3c9854e852b0a545ac86f516c10a5637b84008503252437688bd0ec2447a13ec7b1123e1f84b0a42159a720854881846b21c5085623797e4841b3aac830810d1dfd081e0858f5483cf001460e8385191106fe0028ad515e60db458841a38202068a0d8c005158a1c0c54441a38d8614840028ac51606248454441618e0e1e4cb25802482b328645cf4153a1161d9c83141378b663562082c4410ae903e61f38207269e3aca06cc5af13b902e61e989b6810b07f4bea404fa54211d2013c0051305008e0028104803b00140418af2800b25b42df80d90b5203e405c80d90b9a00740138023139e1e243e080f9100e16a412b8005009e0fac04283c3194a145c49a85d50d2e23144638d9922a21ff48b294f922f602dc376829d00020d1417d825902c2266c2c2859129d61eac0cf87330ef22b8a07cc01d004e008c12b8005009e0fac04285bf139e302456d40d9803a009c0118257000a013c1f580850b7e273c2d580d901f202e465740f981b216ac00e80270046095c002804f07d602142df89cf0b9a0f3428b85d5118a231c8a891fd14460c3a06cc5ab003a009c0118257000a013c1f580850b7e273c2e68af715b60f341ec87410a162bb2042c3c3185a59340b188af11ea5bb2027c01d004e008c4e7926c803b007406c80f8803b03e40ac8807077616fc02785a9010a007401185171396383c2ea8c830d2e231446388cb22a21ff48b2889728fe3d2ca7c917b026e04ac05b86ed063258d4c1a8c81083610d44009567177e29745aa40f981f216ac042801d02a6068c28b98512071068e04280f90046013c16b83bf0b7e561c0d681a30d62469c05b85ab003a472420b88c716be1ff430188fe8347007407c85bf009e008c16b81ad010a16ac0a985170ba614140d141538b7e007456c958715ae23fc1ef85a481f300740ac81530b56021428b85d5118a03e446341598b56007420a8acc82a7272c64640f9a3fa45442df804f0b56007430d85171396288c641408582a6021406cc159009d02160a985a90ba6231c3fe83bb07463d2c8b2917b003a06c429e95770d16282c30f88c522a216fca3f84ff010a06c437885a90f12272c4fc80f901b21cfc2f98374810b054c00e8085159906c656889cb1909054e2d585d3118a454400e8023009e16fc002947f02a6105c0d881ad16c208545a941b1809e008c16b85bf003a06b40d1c8c522a251fc46387fd14f62d845ab8b532be657b41bd94c916bd054e2d585d3118a45442df947f009e001400e813702a64de420a8023009e095c2df85ab003a17342888b5524d2468c0b180f90f861dbc65e954526da0c420a9c5ab0ba625b4463889b0ffa231400e85d7190a109c641413798f2272c56540b987b21d0428b9608803b007405c8153009e00148e488c522a204dc0ac9549041904de2df91c9118a4544a3f85ab118e1ff4c29812b22ca013c01185cd026e3e148bd89330dda2b6c2aa85eb086a06d49b4858f0a5e068a09bc5bf239223148a8947f026e272c65741a38bf606c20acc02305ae0efc51091c882a7054c01183e701721734027825705ae0efc53781ad0b56472446387fd237e2b0c05b873d052a37a431b82811a46105c54689691716173c0fc874b04120d640bf88e9188e2f120a9c96d003a02e40a989692392231c0f38cd50b561ff4c29812b063217343e090c30a2e0c2418281b5221a44ac80c81630a46060c13e809d2825054e8e488c703ce25b457b40b98172054c011804f0b7e16ac8e48417118a231c8a887fd28fe2b0c05b873d0d6205644b481ad16c905660d68a7c82a7007405c804f0b7e054c2d591c9118a231c8a887fd28fe186c0df85ea82a716fc2d585d3118a23448a887e128fe056456d40b9804600742e6804f0b56472446387fd158602dc05c82d70e7a1ac427f8d508173013c2d591c9118e1ff45619853025a04ac01a88c5078e17042e6861b057625a405c815312261f0c3d48555137a1a9c2a981c70a5a1df44da81a30ca619cc9e1923d197a55243728b2282a7013c30d8023078e0cbc2e085cd0f4a47d438689b504125524198816309fe14847ec904b00ca06ec0a94331837e2dc215dc04f0b56472446387fd0c36614c09588c5078e17042e682bb0e2a49c44de85550d4e154c0e3852d0efa26d40d186530ce64f0c51b8525247a32f4aa48a0714e90aee02791c90c3623148a8896d0b7e49f415d401d803a16ac2e988c70ffa5e941d3841506610e9e011804f0b56174c46382d7077e105c8df81ad17250cc600e85ab0ba6231c3fe97a519ba079e7c280d98b9a1f04861401d803a079c2df896d004616ac53991c9118a231c8a887fd28fe2b0c65380b701b2013a0f3c5bf03ce0ea44b241e78ab6007401185cd009e08541d383c704ae49a48d186b10b56174c46288c723fa1ff456180b705360a743e182d51f9a18ec0f387750a2e479c86e8045092e2ed4248431191860ad43ff42158782013c12b84c923461ac416b95652e8e364c9ad875b0e5908360d680e4803b16ac2e988d10fc200740acc3a903e500760ac85ab0ba6231c3fe88c5035a) (ReplayFast.packedGroup 6 0x14f4473834713a1079e38180c1004617ac1d882652c26204440b9151108a5c643d887ab0dea0e04399816304de55140f340db87d61c0cb19861f004617ac06d80dd0af6140c30d891505ba16c435146afa9ea4bdc8ac89f3122d1ab63408b850d0d16be85a90cb0d924312279c6af09e5165634984da8a9b118c76a44f388564bc21f2c46f18890ee658f87d317610e762de86ac8697539c21c91791b190c961b883f2811b02341fb42fd8a9a05ec5d042e78a5222d216cc7b51c550abe2de8d0e84eb5c6437a4271a13e313c84c4267846e310212fc6dd1d5d082e757907708ce422a0f1d725231502fe28c837a811b0bac438808d10e5016e175820b29dd015e1c080be809b16bc0e585d6804f0a1416c875500b6015c16b80270ba6144c0f1871d06c20da42f8850b0f6e264c52a81ad0df6161c2c28637009a54ecafc41e387821e0c13885f106de142cac381ad0de618dc65a97a480b70b643aa840500b5076e8c5850480b7141402b851303b6078c16b85d3004e099c02d871d035a18dc2798d6680b7097c02d42678ba617c40e5901d0e7a487480f425f87c60ef417583e50649016e289850b121619a42f883bd241213e4736837880af101428980570be20b5c2e980272a61015e2898027077a015c904832900b61c5c202827480b7009c1de805706460b9c19486ed24121c740ed82d70ba614141dc8405035a18dc1eb85b71dbe1e44482826710c9015e0ed812b05fa015c1de82d7080a174c3f286fb01ae0324788405782861bcc2d883bd05ae009c0ed834b06f204ac28981e30ba60f8c02b824d055e097c02d80c90df60e74c0c89930f2609d21cec1811d2d0d2e1ce87830f0e3834c0c832484eb142c18a866921aa35e486441db85ae174c34b81db0d3e14141e084050f4d09c61bc920880b70edc4238274804f0a1416b802728de548c02d85d303b61a7c28281c98782363202dc0270be20b5ca3794632a4610148668faf061244ba013c05b0046141416b85d3004e00040e4869f1ca60ee46b38905121a45444228271049a1654b8c871c80b7008c0e483bd004e0b5c2e984050f4e3a0437d40278046009c0d68636804f1a5c02d80272a920d2a02dc0230d2e016c16b85d303923a0437d89930a1619a43664117822e44ec0c542d985b206cc3aac2850e351cf62fa97ea852b0a540ac4581a08a3ef42b0905e87ff487462541db859e54a437d86a10ba501ae8ec806b00ea0e6c759800d0e7a37a416b83ff0366061428985810b4a076c2c1473d85b237a22fcd5bb1a210ffe68594051a190a16202808284070e74000832282e70b5c31b8023040613b41df91bf122e0ffc14282d70c6e008c10184ed077e46fc472891704ae05cc28187ab0da21b4c3999776850b0b5c31b8023040618720b9c3bf05b61e5425a867304ae0a1412891bf0dde245c42b8173238a05fc2fc8c4719851a6616d82838e1618dc08086c31101080e33983b3099219948d186ed0d620efc39e8257019a5d1c14b81c90d32245c48c88550fb65464101867d0cc60a0a34cc6b10e7a033406784c90cca49a493e813d1422215c1ffd7190cf9080e8d186ed09921994101867d06c65f12101d1a30dda132433282030d321cdc3b44203a4d20ffc7fa83b323461bb426486650d621e0c1df863702d6080c399876b06de160c3aa870b0e7a12d44ba94b3257a0b9c0e493290f5604ac8e7475587ba1b1a101c6b123462fe41ab83590732135c0fe8203050a4a2c61e457b818616d4287857a8ea7110c30141bf837e1c8639087530046142a3a9c753037e1c841b380230e3906fe3aa8725037d1d5601187530a160dc428982eb2b7a06d41f49603040a494c2e983c303a652f4b8a92090dda070409596f30a091d4e39287028e7f2dfc130802085fb0bf4013416d922e2474a4e87fd22ca2094a44816c8e7716dc44f42ef85de579a393c487008e10f214fc65f053d04963c198131dc60492002c00513651876002861c8603001418046e7800a1b9a02dc00500b50c5600283148e4b00145244083800a020a390c0050f991c7e00289588e3b0014572471b800a2b12385c00516991c160028cf88e07001457946ff800a33da37dc00516051bd60028caa8de7001458446f1800a33ca377c005171d1a8e0028cd88d3300145ca468b800a337a344c00516f91a160028b868cfb00145b44673800a2d72332c005173518de0028a888c3f0014673461b800a3342301c005198d17ee0028c048be7001464a45f1800a2b522f5c0051911175e0028c9e8bab001465045d3800a2aca2e7c005186917360028b3a8b7f001461445b3800a30722d7c005186516ae0028bc28b5300145db45a5800a2ea22c1c005164916060028bca8a7b00145e94525800a2fba28bc00517c1144e0028a9e8a2300145ec450b800a2c42282c005162513fe0028c5c89db00145ce4475800a33c222bc00519dd11460028afc888b00146314427800a308a212c3b7180110661ef89a5122e207cb0d819b0e662c9a10ecfff2172087481a441780d65a2a20ac77d0f7905ce0b9919e880329b4b3243fb8f66246448d91eb23de16021d3d127260a44b21d1d70b0aed0e162da84f5093213a42ae858286f716f43da85e486eb1e143c38024866318c4ad54303800a2bcc572835f15a907d60e38cbc826301c422b412d800a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1205dc8e109da02ec2ea40ed8bae199437f80bb996a27ea047c02300050176041800280271d7c0018725035a002e3af800300460024339867d06c61ce400580830eae3fd4836400b801219f400180230ce60844377836305d20eccc18881110a627ec34280fb0d12140c3339836801345d4001c71f0026142c091863700061c7400582f9001216dc1dd8315017500260058003011e017409180130a0a22ec37986370e3a0f5c28583150f5e527448b8919123a1ff444a87db104a3c2c0a4814d00120edc2e99269139e068a004c1470b621c7c0c8818f006a028c0958471081a144c64887ef00123c6438d84510cce05dc3b680cb066624da005c0030e3a023c09186370026142c2f883b300160c540d883e305ae3482005c5f10766174c2f8871d0c6e142c18a85ed0362009c1f18d208007002c2ad808f00ba048c31b80130a161c7c00185f1055614141e093e30fa6009a001c05d0016023c1f0832f0ab6048c31b871f14c60bac4f08411004e14143fe816b067607fc3c184130de61ccc3a787510b62586ca4e8025123a03c44128f0b025e174c35380030b1a54da005c08f00ba048c31b80130a16271400585f10e7614141e0863702da1cdc9f18027054206c2005c50b02da0cbc39b871f14c6009c4f09855293a1044282891901e203b43fe88bb23d61bcc8c9800b028e0dfc51381eb041d05b6be6871c80bb0174047c12303690176009812300ba1c740b6871b004e023c2f88199138a18dc28585f12f92144c334836f0f76552440897a50de614ac0c682571766316c0fc85b50df50636289818d0be1023e0b680270e36017438e81230c6e004c17583bd00b60f8404783791bd24c9c4e782eb077a1eec4ef81c10a2613e4c1982091d35066631b850b2f92615439b851312320dbc33487db0ed9063636685d282db048c3e9863680170f84175814706a60d5c32e85b1031e04ac099811b14a2002c9ad880d0a19017609186370026142c197805d033214141e083152f9a0c34b00949d138a144c48b891925ee1ff442d81db0be20cec37985b102da0edc2e98347031905b62d881472c0224643ed89170ffa0c34289818f032204ac05b8f1902da11442e98667126e0ccc3b641db87ae0ecc17483630546527a0ccc0130f121eea0b6c2db05b902ee0b6947c80bb048c31b80130f761c6c1f18027065e142c38f83152f9a0e0cb0d89c50be2245c48c891d0676273c3fe88950fb6209437985d31e1616c41db81470292063c0c8812b026602ec23885131e32114433384fb104614fc02e412383b6066409141db824606b438183ad002606fc457873307e5048e0d68703075a004c091419982c617c40d68703075a004c0df850b03ce61642f983f28027076c0d680130e3a0aa40ed8703075a066418184d283331c0c1d681f10a260f0c1aa871b033214140e994b30e6a32c20f8c70306ca134a0ccc18507d60f0c12b96870f061c5c1a296f11b0a0bec4e2819903e2144a0ccc2570786074c16a8b97033252ca1aad6830e0503561d697711ace1bb434b8a15297a04aca46878c80270d5438181db070a0f4c1548a310be20eb41e680d523aa247c3f089710a2612d40fe854900250f36ba6871a81ab0b5406a8512870b14141aa82a903b61c0c1e98c2d229617c21aac1ad03b50aa62e981db035a494c381420f87ba33143d941db83b61bec31b8a0f036a18dc0ed86fb0e36009c1f188d510c614120edc6370e3e06d40ed871b05521414264835483b706d431b81db1326273c28285d3041e462a0edc1b50be20ecc150802707c618dc0ed8a6f080e174c1e085050b6e276a0edc7b72a921414482887903b6174a154c5b705521aba1aac5ed0ba50c0603b93a882b305640d9830082b30c041aa81af02b10d566518ce9075e461c56b435187660eb42f540eb81d203ac3854341867e3cfa091c1bf0e060c541f940e381d613fa069c0c30b1616fa00ec0d3011216cc3788351003a1c0c39280e3079a468ca25876f23461c1c2e189bd0d620f1c1a88163197a551410484d719da0092071c61b0e06038c01189fb0bd5038e3818811103645448fe97190f5646bc37a838501ba550c34540d3811216cc37887830e060fac00f801106aa0d1437a85eb0a06038c2e587250d165c643a089170ffa048c30d852101a6030c79293cd1e41048e1a097a50d45038e04485b30de20d4409183550dea049c3c1870307d606140d580dd01c60f6430d88270b86200a378c0050e05153612e9571016a0b248e191c51a2d0f96b3b83e50a9a3b1a36ec24b29e20902366c1cb19d5189e2c1836f0cc9187e0e58d048be705543998eec8b17030406486fa8aff01444d1457b8182162a028ca5900a261a20eed6b303ba58ba29ec3d307ba13fa1a3c2db061a144a16ec84b16ce14120f3c7030de6079c09a85f084df325c1af8cb683cf06fc4ca86f283bf0eb4b9c818f0be604d437841178d5624a2089c0472639036e7e98439008e060a044c7030182022427f850301d6044c48a87f70afe077a044c1e70d462f6c30d80db02aa1c0c28180c1004617ac1d8801d1226022437a9719122e246c3fe91ef2a9a062c2bf812b09d258d43a9408983ce1a8c3818bdb0c36007448986270a06030401185eb076209940b183191336163c88b9369120610a409581810c06062c08b8089102e) (q (ReplayFast.packedGroup 6 0x1c14980d6800f002c00182ad0c7a014c96380012b7e486c23b85e5045a00bc090816f087e001c0fe865f0b3a01f40f5817904ba02d4347920d004a04dc11a8622826f097405a868f0b2e5204029801f086e18f400192c7087e04dc0bd896b190e1ccc83481a1037e2b3456b837d14f506fe43a836315e9068656d8ae706da2b2a09bc55303061e4c1f88147037e08341228aed15ea2bdc09b8ada82f3002c00182ad0c7a014c96380012b7e00bc090816f087e01f4010852f2a9616820b7c65f00fa134425e84cd158e000c0d080208243000431e8053095a56fc116921b005e05bc32f859d02f20af496382ad0582060c148944102420bee24e86be8523197c2ce8183058601f40e1854705210b06000863d00a612b4adf822d243600bc0b782c3057a01f49d4856914220a46148854c848b0f441228ae916d62b9a15ec00b000505e6000863d00a656fc32f859d000e486c00584ad045a00bc0fe816f05860afcb13831b03060b0c03e800302f24ea42a68a1082f306bc03e80d10522007c2b48178852356fc96382ad099e4ef42d0420d8006106456c41bf94fe2a2c53d8859151905be23b80f6805f014cadf921b08ee08b4256816f058a00bc07bc315212d00be32f9371005e5104266816f057a0b04005800100a656fc31e865f0b3a02bc0df858f01ee08340f4829110310836176831b2a7106fe26684bd000216842988cc312060c6c0c141a1a41a0ab46b0416f805e5104005800100a656fc32f863d240e05bc0d081bf097a083499d81010b964f9c2d08d5503d1083632f9370837f18f490d800b005e51040b781a108ee197c9b892070cbe01f499a81a7988653ac26d8577093a29aa0d0c5bb000505be903865f00fa4932057c5690ade4d22017c0af0a8e00bc0008053001604ec07bd5bf00fa00840588003055a1682057c65f0b3a060c00080532b7e197c017807d034205bc07b402f801616e4001400b8002014cadf921b08ee001c31e865f0b3a08b403e83011d0a00bc21f80af0016481c18c8021016208340d39367037d0836029802f0c7a10fcadf865f0b3a486c23b822d060205bc74241f185220d220dfc5a103520402005d5bf0cbe01f40b781a7030604ec0e182fb0162152c156800b0369069e0bd81a101ee16e400481b481ef154ca2180f682df14ac9b840af805e18f4029843f000256fc32f859d243611dc11683011d0a01f448195830046068415680af01ef48bc93740af9a7a4dc2017c0010c7a014cadf865f0b3a486c23b822d06023a1403e802f1206008c96382ad015e1684906849d093e48bc012802101fe069c0d082f5057a0c6a057c00100a656fc90d84770c7a197c2ce822d060200bc4818023258e0ab47428597015e35849b840af805e240c02995bf0cbe167490d8477045a0c04742807d004202bc0d381a101ee48349038567285102be02995bf0cbe167490d8477045a0c04742807d004202bc017890302de0c6c160810082df3a140c1856926e100be00080532b7e486c214863d0cbe167423b8007045a0c041068e85095a074c0b7801f015e02c40a281f10b0e163c62186a919860a44358802f0dc21ba41d2877d2e6a06fc20a811e83e311dc742865f00fa0c440f8856f030507c69a485a1080616ec1df960d036905be32f859d08ee3a1403e8021062203f407f816f058a07f451e893103e10c4623b93711d090c0602995bf0cbe01f431e8001062202a401092c12d1e0c042678fc324190c062998535060214ea18ad0830d92426a156c65f00fa0ab2188c0532b7e08b432f859d243611dc0eb4207a0c2081c755410b9e1e042c3ef8ee0861b2f444778b1e86074bdc53f42dd8fe224bc54542d79356554a155c70d2cbd0aa6356821484972ebc1254215842a125409742a38a0e04ba141c5bd011d0846000923d287a12dc92441398272596a107c443025d07fe23e95c883f3253c4e241f1835e06b4390410b8216042473f41e789260f9409741db830a168405881aa83835e6409741b1883a04ba0c5c0b113ad0136011804d001217ec0d8818a809b062c17c81cb06de0c141838009009a1edcb7985ce831706b4011818b001216920c5c5ab060a16ac1d880c10b0632d40c541b1839606b40d1d1750ce504be097976d15d6180c8ba81af16dd0666061971a825f06cc0d6808f0012066422886e70d12020c202963308ea1edc09780132f4e1114be4861f0a2106660048426831b14ac9b7417387a21ddc438887322b605ca0bbc3f710e206f42db885910e61ff48ad8a7922c100e67c2803882e70f44188965482db0f7c8ad91511e161ebcc2a81470e6625ac0aa41498d4253ea097c12f2eda3322097c1b308ad04b61f3803102470d140ec411f8b0e3af207dc5c7140103c621d8d2b087103b68bc863901ce49bc24e843a810b0f9c04240bb8b9a58cc276400980ba023c004800301da06b47fa9175042e0efc33981730d0a02ec4fd87b7102e189c33288e70cd2143c832811f0da9002602e81ad1fea002414140ed835a002c04780030b061f4c2d580270b52095c43c95490a4a204446189fb0a2d002e00181ad001604b400581ad0fa61a6205dc4ed11c21a12005c003035a023c005825705b63a7c06e97c90ce605cc1d989850d09002e0d6805d0006023c00580bb035a00240b940bb81da1edc05d870510f2) (ReplayFast.packedGroup 6 0x41da1b1d33b29350bfe3de909485070e1460b42778cf60c52139d073055641e212fcd330a9617d4125c1cb002e48b211dc5730ee6079a118c19302f1080671d82931c9d07f63da8e86839717dc21984a283934484149910c8207040c2c385b901ce06d2081c103033f43a488683011db1039e618954281b7161c0b58585011e15dc3a685bb0b72036c2ba85a70506177c07382150966067c04785b902d6177c2dd80db01ce41c483e83011d5d067e0b582eb243657d446e838704760802073c08f02d60442025c4ff003a06d2013c2f90b9a012c07384ed0d3e419c0cf909d0dfa0c1c17f80a71fee240c2be85cd076202dc01383dd28a5067e2e680e709da1a7c1d886ed0f162434422819f016e5444013419f8b9a039c276869f01823c1a073c04b05f2173404183c10f6e170c6c686650392140c96a870b07c6039c24e819f21ba072ca8a95470792004c474823104be12aa0e5c6650b9a604431383630cfa02740fe84ab0495067e48184b704ed039e2e18c7f23ce136cab2943f033e039c2e241c98b9a4b54013404b8b9a1a142c586a11e0e4b0c013c02705f2173405b808303921edc213838109da3fdc34f804b04e6551c421909d11ca1bf436880a709e25a6c18841c98e16009c0e582f90cca10dc83383630cfa035c133909d0dee072427644378e16009c0e585cd05f21a7c35084ed0d0a0f046c6843704cf3d8c133443785f201aa133c3e303fa12acbb082410c5a601c1334381804e17341d880b701061edc276869f20ce0c1c3c592ef120a0e04a6741cb8b9a0be42c187310395109e04187b709da0ed49338684884b079c2f18ed921fe0b248904423825610921e4c2a1004e0f24009441d8dbe3cb220ac7931b1d104e75782af20e110468459071055a41da135c6350d6609ac45641cb83963fda203ca2f0c35100e30d849b09fd1006937952e87f751cc0cc43f997ee442a1f8cf811e8215847b843eb9ee63dc415e8f7a87cb3db47b882ad1ef50f867948f17055a3c6a1ebd8692ff631321dec0ad07790f3618d8144831716e429594b9031616821dec4bb09450ede7428002875f171c924438f823e221a19fc01b067e1d0a1c2c2a7155a16fc4388385035e2cd21c2d15b07a659921aac16d10e1098e7e490af0ac243020dec1b30005067613193db09b503665d585ed1771029e053976d16e5029e0d986ee809f16dc1e883af2912013c06c8529120a243c099835522b606f48a0819b033a53e4053840d094e5062091c3e702450e0e3848116809f013ca45437d85460de61489102857710a43c182bb02ca153c24e80971981024600185c914fe024457b94f5122e0df41bc8aef0b0a163c106409186fa000c1bc8aef0122171c4e285c914fe1ed4be68bc115b50dfe28c928286fb000c2e389c515ea1cdc2e48a7f07be532448c91eb06fe2bbc294856306fa16c4270436f841e0c541b7437f8006171c4e28af50e6e02442c885850b1e0e9c1be85d90f7a0aec18a437d8b8e0df2048c37f15da0de4577800309ea0e0c89391c3070a53b40488e86870b2bdc9c292b2870717643da910715ee470c9c2895486ff000c57685c7138a2bd439b84f506fb0e9c2ec9107260a442a1bcc0030b9229fc6ae80030b9229fc1be8d2530720de40a385c7138a5f3456d85db0bba16c429487fd107e5e941bb84e3159a120c6a1920d21e90df600185c92f1629fa1bcc0030b920c0a1bbc3df09ce15848aa436f87be1cdc1fd4355914e57ea1a4cb1f238e2de2061c0c316e10d1e53f8b7111c22dea0c3c189030e182a1a2c12f05222a821a1c04701e104462c38cd728e2221a074c0c301d213dc08887f70ff2456c3fe8400868316e428d429b87860a6a0dfc5c7037e52e219ed05d1fd20cfc899433588b6108a199c45b088d04be335812e866311b4097431d8a1204ba18ac4fb025d0c4628a812e860311ac09742e788d204ba164c467025d0b06232812e857b118c09742af88c204ba156c45f025d0aae22e812e852711bc09742918cce04ba0b0c71302c102d605a90f683bb0f0c0ee427d87a60b9a136c3d304f907b62cf81ec84d3170415541ff8ca207fa12fc6530661080e1c78202849f18bc3934245855e023a11ac283302508b61bb808e841b16dc60d420b8b6e0cf20f8c38904d107a61ba83f8837f16e42e3896b0a5661a432d8551245a003407641a1825e097c081820a82f34c3c29588cc82df05bc0bc8f45066e3d9a0bcc339068105be79d8f5082bf47d419a87a0829304f40aa953704d904de295807b261e057c0b241218e8a31c2035c6730cfa19943e180090b9a0ec4c1889050cfa1994339836305d20f6439c949f0f5e246442d834303d6467412688fb11c619f4332867306c61ce427687830f86000c1e080090b9a093c385802707c60b2403583a502925f4418e8685025e0484a57876b0b06198cb3141218dda1be4bf786ee816b3f6c2b0911e80fb193c52d402f8b760a646ff84da801713f409740078cbe18f402984ad2b7e08b4000921b08ee002c09080f700fa00bc00192c7055a001c9038137087e02d43478025241a128c384874f01661c44aa881f103d102d605a85a0826f4b1c9068137004a12746b0802104c2155c02a41378e121d3c9479551093e33d2090c0070d8502d6295920c800f0484af2800100a6002c017812102de))) (q (ReplayFast.packedGroup 6 0x2e42bc80f50112079a07ac16b017215e40268ce301ea06bc046818101120c5496c910921623e8c1848ad722ea2d7a07ac003017205ac2bc801d009a338c044831125b245d433240b982d6279c90d816b06b2486c3a8856d0ace0cb491680f50171039e7e9843b0396152a05cc0eb042a00c405c84cf1a8d02e607380b91d0a092474d80f9120d02e667180e7017217840d982150ea20134384816b0f7a03fc1e38d3481ff0b9417082471a86240a05cc0b9036a10141db40f599c6022205cc1b500126082044c68704ee472a026c16b017200c402685c70bc602244b594b90ea251c4916800d286a03b610a80ed01d7080468e408982d602242bc921b06b1022605c80eb0f2e01342f18751286a0224a38922d042a00341a54089817201340758751286a1d3c3cb87930bc606cc0d78ce302d6221c0f385970302035404496fd287e1cb435f863b01ea035c6a38a6500820fac04f879505ba03fc188910681ff0df401c40f583ce03d4b158299053a08cc69840f587ea0f8401c828324a615ea075c0b9009a06cc67187bc81ab011c1a5404d803a06d406a808f01ea14ac18c8003003a02e40188ce302d60024291861d062226ec2138793034a551c806804d05a2059428089872f42099c0758f5681eb035405c8ce30d7a50fcab287930a4650d435f80f681ab02e420280bd803a06d205cc05d19c605ac2e380b9017a16e445f930f297206cc3a787511302486c0c18143145a03543948c752e66091c8e180ff25ba03d207fc6cf01eb0b8c85240d5a3ea045c28f40bd8172338c0b5818303664e9405e81c1042a486c2ef83590e9e1d444c0922d0e320c7c19096ed1a86091c1c98395072e4cec0f6860f23f617dc1de829d05c242646e28344817b02f406a834d0af1035631686510cfd02f62e380bd243648c41ac871923ee12ca05ec62d0af215d43a784b30b0e057a05ccce302d604444f385791fde1d3c05c80bd1aae0d340af40bd817205ac2e389e70aea165c2bc87510e9e3fbc0888ce3017a045c8fa815f07120e1c31c835323ce60ec20840bd82d6171c088851f0bc902e60b589e71fde338c35e816b13ce15e43a780db0b4e171c2f28ce30a3e02e408b91f6817305ac2e385750b36165c2bc874f0302080c7f782eb23f610047c58633070e5c9cafa983b212902360c094ef06520e1c6cf95f481130bac04485a70b8e05acad494ef24125b9c6cf96ed06b24b741c9874f10f6009436189e72eb21a52044c5c702d6050ca5c89e72b51018e1dd9527121a239c44e890523fa454434e85b5093253d427a8d3b0f56191cb0088a929ae21a436584e9017a0ab42ae806301ea1fd41994039807206f4576403982c62a0c1d68039159e0224583822d160a1c0456f808d06e22a6c4ef974d157d02360b18a8300722b3c0448b07045a2c143808adf075a0f441f7894b00060fcc74e958b14ae1ccc4e2887122b645440b68b010b62347c9bb813301462e345dd8abe8113058c541894b011205cc435408980722b3c0b18a8301122b7c1058aad075a4e4c2db836530822a6c40880d481130eb40b18a8307a200e40468ace807306f4576803901120b7c5804089800600e40b18a83037a02245764039837a058c01c8b0715da2c1400187b5150602e4683897316021cccb4940b982c62a0c57683a92e9a2afc1b5835f15362b7c3cc80b9155900e60de8aed02c62a0c01c89f5155900e6576816315060f7c1da826500725c12049c4db18861364aa8849d0126221a027cab5009e27140de8aab075a03fc557816314ee1c0416f8aa9154e05dcba68aa482ef058c53b89df171a2a3c399832481ff2ad402789c5037a2aac07f833b154e474c60740ff809e27140018ab7035e106453b408986aa303a027c04f037a2aaa027cab501122adc78a816314ee0f440278176811302245538ab501fe2aa4a80891702c629dc2b28aaf0a5209f42d8971109ce20fa0b1c1af000503fe55a897b2a010226c2c8ab4803b06b400e8725000500760d6801d0e8e000c002805d122617040448075011e034e1a8914c811326f41e387a90d4e26d40fa81c72f0501d604485b2803b000c0d6872507d2058c179805d0f8201d4aa181ab027a16142c8801d0d86034c1ab854306b20e649b680ff040a0b8c31f40ff81fe1ea434a8d4e81ff000c08b89b50a42140c170907c81a706b4001801d0d860fa40b180750356161402e872505e61f043a5876f01a61ea41e382e1211d034e0018117136a0b8406980d71e1100761f4816300ea06ac02e9543000606b4047872505e61f041a8801d0886017409e854306b23394aa2936d041218fc2c8858505ca4abc0b08d3480eb06b4001808f0e4a0d440b183e900ea172c07f914d003903fead782f119c61d344f8965b204a3c6203ac003035a023c39283e902c60bcc02e87c106a2111429e8cfd0a6e06a403a8cbd0e66110c35185eb2f025e9203ac53d0f06023c00181eb00ea03fc0ed85a30b86100c1fb883d03bd111602e813d035a023c1a88163003a110c1ac936d056618fa221c73308730f4c8a494fc855f43a41578ed8886f16ec9c044278006002406b80d31e0109de8e18277220e19ec29185e30cf219ec983912688270cdc7f243e38a460f2676c8a35055f0abc87f43c1a57a48bc26e433f8c920cfa1c2d0db1d920abc87643818826) (q (ReplayFast.packedGroup 6 0x3aa028c1a900ea040c0b28199069a062c1a887830d621a9435580af01aa036402792f7028e1f444d58baf1e3201440a885310896063463b9253018903668ba819881ab02bc0cc834d2e160c92057c1a900ea040c0b283510f36036405780d50152036407480af03320d340c59471050245d4bb68af4822745d457340af81b20d443c1807503ce085407594e7015e044a06cc3510f0601d406c982903ce08541a08117089610b496d80ae81b301d41a886ab0d621e0c07481a903320d340c5818102fe026c04e82e503ca036408b853105ea075206cc4490af21cccad0865d0c12036416680dd2939036606c815321410dae6749187199d0d4603a818b0352040c0b2834d0f7907560c6834d03522844010857508960d5c1a994e7042906360818189234903a60d48075020605941a6818b266d01d61a681a900ea0d441be81da80eb066403a9175007101d634b819900ea198c05984990b6a020e0d489fd11c61b2a03ac18b06d602cc0cc834d00ea4b640408082816713d428180388107334c0748af480eb06a41a6807506a20dac0cc818b042a079c31a843f0882044c0a385710502334c5e78af480eb0dec1b5834d02ee062c0d481a50a56076cabf83550892112c1ba837d038e07040ea847b02f604ec0e1930f03124cec0c6868f098202cc3cd86b7004a1c2408c83ed00ea32c40418409045101d67e6800700e90df63c994670d7206340a183c3073637a4144832286f70dec0d2852b03b651ac1aa879306ae03ac0c6437b86d6062c18a834d0d2e06a41a892d919a6103c51c436b86d64b340cc436b80721a5ca9f418d835206321abc1a928e2576a1aac2df02fe079a1a9c1a9004602244e343519ade4a7c08881648333062c0bb976d069a06a40cc87bd06aa0d1a0ccc18b02ee5db453f8503069a2de434b81a90f0604440b287930f364b4c36588e311ca45443fe889b0f621eac0cc805b0e662dc409b8d8a869b05dc0c58697035207d41a6835106a62dec1e997f286ab040c0b24353a2ea0d321a8c34d0d2e0eec2db9166869b06a40fa817703161a5c1a5c34b1ace241448891510fc25e24a7a8a7e86975db457b43438a560a821a0c1e7042a1e0c0d48341085a112c08b92db0bcd0d064d59828867700e45ed804e864b008c04487b8831b06940c6432181ae02ac8a7431fa236441c15e90f88627196c9ae8280861b41dc83e82ab20e102a605490db21b20af487140a9815243b4156910281530aac17390f6800702a400140bd817a000a046c08d000502e605c80028127024c0014309886e000a17ec39d00050bde8fb800283fb07f400142f38686000a178cfef00050ba61c7800285bf221c00142dd86fe000a16cc34100050a868098002850b0ebc001428387ae000a0dfc1bf000505b60b68002805f00bc001427da3f2000a13ad0150005099e6268002849b2624001411f823e000a078c0f1000509262bf800281f703ec001424785b2000a105d4ed0005081617e800284071a6c00140bf817e000a100c4f3000507d61bd800283df28d400141ed9212000a0efc96b0005076e45f800283ab34f400141cb9182000a0e3ca5900050706c348002836b61b400141b39bfe000a0d7d2c7000506b697880028357480400141a98b8e000a0d2c5b90005068e2e48002831706cc0014177835e000a0b9c519000505be3da800282cb179400141638bc6000a0b0c5e10005056e2ef800282b3177400141338bb6000a088c5bd0005040e2dd800281eb000c2f180b881cf000c32c85bb1392165401240e38e6e10e2069c5f50879016e1ee83d9168a016c5b140c18d3a2dc205dc4172579023e03893a881070c3454b407585aa0922035c311054600e202bc4910381012e2128002804f26e400140058006171c0c54003800a000a011c68704ee19fa00ec0430c5a1dea009ceaf058241da004d475240e59bc0f34005800a004c0048023003a0ecc0259175004e173434b80c12fe6015cb28404b850a0012011c023000a020c3db801305f206b48ba806a8047001400481ad22ea02ea002c08f009606d4150808f010601d400e86f507aa008c87780050a06038c361840701ce209c36381ef2346246c24b866303d61dbc8f781611a5a13ba011c08f000a020c3e1801d0dea0f5400982e900ea061415082f906a2038c20381ef28b2468c0f5824d0e0e1dbc4c6815b05ee33f40b74013811e020c01185eb01a617543db85d7002600740d140d38046023c2f580092c6617ea047c08f07de034a073d1d504e901de03b922e816323bc5f240a9816202a490040db85aa5fe205ec533110d02361e394d923ea26d436f8c7080bb301c1898c2e80a34c441c1404d80ba148c02685e300b90136046805d0a460174026816b12d63fbc52c8751243648b4261801700a212dc01883ae80a32964c3480510b8e00c4073408d80ba01343848ce302d6148c06d808d0302279c2bc87510a3e02248958fad218644841848767017a056206dc05d02d6036c07a8425079203fe089975481eb486c0ea922c81b701740268ce302d60034ad4871901b602e42128dff2436237206dd7550792486c0448358817b045c9e540b99db228d4198912080bb05ac05c805d017a171c45f80fb071e17943a894710b76036c9168103001a1c640788214817b02f402ec0b90366017205ccce302d6) (ReplayFast.packedGroup 6 0x223c25884551f9e01942ad857921b2192c19987c481af3f3c197833718a640fa056cf6d002a02b402081ef00a2436c87280c927e21b2487140d38ace195c0d495790d7d03260288041002a05fc2bc82df05d2363c6a3809f09161dcc9eb40ad9e2e01d40f790da81030884adb407589e2042402884d907ea00e2017c0d101ae02b413a4017801e005c04f401582fe060404e8075094a00bc0768163002a15e410b808100ba08f43b88edd225607bc31290191f6200fc0e7882f2476102c7d64081864a01760f780ab21fd005604a8099013a00bc07680c9004201d40b184f103020d0c081804d02fe05dc0c5808108aa51c491683570efe18042fa801502be49a4265876500ba2ad49298af480bb42541708ac701ba04543fb87f922b61ff4bbc80a72c262cf200ad22d0bfe17d400a86b5187a040402cc2d52129005622a94710efe48b49ae83132436040c1e09727187a02dc00a805921290056194801501a607cc43987fd24a60172069cce9067a32b2017c09d012a02640bf802f28e248b40ef80d2805f025404c809d023e032403a84c703520714108959702c612dc081817f030205dc0c582f1049e45e43d08169187a00bc4df810082d31e04194801522560dac14a411f813a02640bf811f05e2054e127843d027f470c18f411f813a00c404a81c5013205fc0c0922d037e034a076c05100ea02740bf81a91b1e0d5c2ba40c982fe032206cc59706ad03262998357017902ae156912080eb01d404e851e80eb060404e809901e20d0c0268095042e05fc0bb818b019202ac06c811f01da502403a80210142436c8588fa31fae046c1bc8b89196e26b40a68d9f07564032076c34321623e8c12d80ed04dd047e04e8311015503b61b688768157060404e809901e200e40358181068602ac86d40c9835207d40c0809d013203c41a1817700d6032401c80ed22ea2e2a076c09d01320604078834300d6032401c805102fe05dc0c5976d16e23334bd382512c66315c6418c1705aa074c50a88d7048609c43b7972c81d32e2c66a8d3729e9032607480ab019242aa075c1a9034a14ac0ed818b0302576c002960f00e503a604e8051094a0a8c34e817d0156437a064c1a903ea062c06c809d094a05f402680950132014457b8ae906be2b64a04806b21be2bdc1af8ad9075a129415182cf03a60f0c44494b3053a0a5c5648be704663dac9fd903c8157036404e804d00a206a40d88ae1015642c406482db15de0d9c58581f50f5a4412064c4a5019102ae06c809d0362129405580c981ae2abc0648f1c815702740268ae100a203a414c80ab1e3d03a60e98ad121620d7c0de8aee815702ac0288321052e2b441df83c715de25fc58640d9813a0c74337809d012a0364252817d270e02a206cc09d063a441a06acb712fda3292057ca130a062a5203ac029009f1944011402980ea608c03a80292812001402881a9009e193c4cc980501124ccc0a88235015d013e0bb8075005250240028051035215e42b99351028e05fc0b4853101aa013c533811f26461ef411a87970b3603641f682e30d8604044c6964b03e22ebc3ee8d8f00d60e1206cca6705aa1a1c3f182a901b20e4415b832303ba30f4a2040d9846a26341698317257a58ba027c04f01b2198c28186d281b3238c47580d922a21f8415389ec81b3238c472915b0ffa5de4b0980a681ab01440d48573023e1ef411a87970a62166c2cc85870af205a40bf814726a205dc03a80292812001406c80e901d6035433a8baf07421a54076824127d6075c027c04f25ee29f45458a7f06ce09b2076c317074a0b1c83b907d09ca3d62075c3ed2f62090418b83a50e7e2ebc0ce81a081d31a1c3f1934705524fdc25796ff06460e441658c7b077204041d681f310e2456c074872b040e065c8b640e9a4a62a3a06cc2350f2e2824444821f0536008415480cd178d035698386dd287a09cc1c240af813a05a424681a90ad612cc1949441031a492a03ac029035205ec2bc864f02a100a6a04800500a206a4026816b0b4e0bac16f82e90af2161c2cb85990b3600a40c0813f091a18bc0f4843f034e1f443de9617046a1e5c480807505a2090463b826111f101d613d86c3285500a62d3816b30463c6434040058a5606940d48075015e06040bd8141261e0bc432d800500620d4c07580ed267608541258248800b02bc0bd82f103524c3c32d81410276050c0c0807503b60694028844b03860624014821527be10bc1ba800526761ef425080ad0f1207b401286bf24aa0f1c36b833b021602cc76792d9201a30ac1ed8f228053062432d81a5283e071c3eb87831aea00a2057c0750a56070415080af08620354a0f81cb05e2193c0b5980481ab14ac15080af06aa11ec06a8571030503560e0852b054218e4057835508920dd421881db0352077c508818924de128401487bc815f14ac15081c100ea06a4018835305e60b641aa80eb001e0034362926e80eb14ac0d48075303e0704150803106a610d409b83550cb64e24076407583b614ac0d281a9030205ec0a1813b261e01d4bf8842905761f5c10a407582f60bc40d4930f0cb605040c081db0a560144026803106a603b4075921b065a08541428433093a00948e287bd03da0e1c1c5925505a62e4407b405183520d3403a80e900a214acbf89117038200c41a993490302)))) (q (q (ReplayFast.packedGroup 6 0x2f676c9121066243a2024c049215d02ee00a93a281633c6c15e8f28815b005c0bb91628143017c0bf8075036a0284327939b047e0c32050c18b014208fc9ba40a1820605940d480818c7e055203ac05f001e017c09e8075047e1a1c0bf8773062a0fe203ac05f027a01d4343817f0ee618fa03ac2770c2601b60bf863e80bf0e1402f8ec305563b1a034c06d1a7e027a033c18b02a901860bf826280bf0e14160830121b1012685c82ad215900f60d48a110ad60632017c06126bd00560c0817f002a003c01f82f10af20b7c05e85990b3614c4017803d0092017c242860b00a2019480490430c323e84629979d069e00ec197984704ba0ff472690fa80cb4fdca2080cd0611017e024802f001e05fc00a803f009a314c8214049807a00bc007817f002a00fc178824f008e06040bb80491f2a017cb87943d22f20ca47dd904d1e9e3fb408d81b900760c149468227105e2a4c06f8b1a80bf05fc0078015007e0bc4127802f00921214028904f209a1b248234049807a05fc00a800f007e0b7c298859b0b3215e4178824f017a011c0c0855b182a01bc629979d069e027c010832f308e09740508e4d0652017c7ed8fa7201e019c08d804880bf017c7c68fab044e0c1c26f405f8c86017c7d98fe100760ff202fc067022900f6017800f02fe005401f82f1049e06042ad803d206a3e747e490af2172314c08d80670c860cbc0764049a68606e401d8b74807b00bc0bf8015009a314c81a402f802a003c01f817f030200bc01e90ae807f011c038847b013d00f602381a90ab600f404f804900e2093c8bc8fd51f4243dc45990fa807b11ec30c8fd50c8a3e82017c00f008e00540bf818108820bc4127802f1f923f6c110803d090a01447eb86c91fb900f67ed8fc908820bc40c5804d287a45e415e830b06523f5c4c581630f0100be007817f08820bc4127864b00d207ac0238015030205dc2ad802f066e00f4199804d2e1e50f401f95b701020864807403f912220dc79c403d866e07ac4478893101a20ec0ab937302362242017c00f02fe110417880bd0c9601a40dd80150302156c7ce811b005e0ccc305889301421f5401a803b1e223ffc7c79062805f093c85c82bd2162058c861400f82fe02b401f800f02c600bc03a805f007a01941568fe5066e42e4360906280cb00f40bf803f005e01d402f800f01620cdc6cb8d9500ca3f52058c03d02fe00fc017807500be003c7038e0500ca42ba01ec075005e003c0b180ad02fe06042ad847f017a182c050803d1faa0cdc857403d837601a432583331116104c7ce8fc9007a046c3e54075801e058c01f905480cb056c032402f801e058c01f9055001e058c0bf802f1fc9019606c933a805f06ec0078163015a060400a817f02ee156c0328075009a3eb408d802f02ae203c41c807f234202c407080ef14f902c67b2933d1ef501fe34387c5003a2f5203ac0650376003c056817f0302156c23f8489017a182c050802f1f3a3e847d3864b06664c6499e402f807a2f5a007c00f220e00bc0078051007e02b40bf81810ab601d48288fa91fbe448c0328621095200f408d934b066901d6007803f20a2003c0bf90bd066e3f7a02fd73f066e0ce47f1402f801e02b488382e70556446c22a90f8801f00540bf81a9001e1154326857905d2047c3b98150801f01440078161221a44943649120801f003c0bf802f007e00540bb818b00be02cc1ac90b124ae26b4089916c80bf017c32a86bf238a1e1c8dd84c32676047a02fc1a90b2e1a4c4528574805f01440bf810304ea13642cf955101a60322007c05102fe003c081827507fe1d24aa8400f82ee003c8b1803f1abe014400a817f1e3e0fd403a8039005e01fc7da805e80ff411c88189ad04422f2202fcf1f02fe06040d4806b0212182c7988161102900be7b98f7d0d923dea007c6c3238606a40fa803f1abe0144056801502fe06040bb818b001e007c0c4801704ba0b5c35f8375094209d405880bb0072017c17294e1005e01fa02fc4d520c63e4c5e4402f80be00ba05dc3f501763dcc2548f7c8163014413a86c304ba062400f800f238606a40fa8d5f02ee062c06e879f005e017c01c80b127ea0d2c254869d135a319c5e640b1835207d40bb818b0696352c83e405f80be140c83e405f816e06a49fa82b90516046419486ed00be03a453480d480bf143c88289ad18ce1a740588b1c807f02b40c0801502fe062c0378c53009a05c404d81870c16017c9d880d7023e12041a181a9007e04843a6813903ea1df48e1872e807f4fa494482bf0586196419783430352057c0b280fb0222470c8fd88f320324484861912b007e0ff20afc0510686471435f91c30a9a1ef43c3932b005e0f1c0f6411f809a611c9eb848a81af005402f93b10cb206040bf8c53009a0d0c0c5816302b612248e891c5243a470c0af82fe80bf06040bf801518a605c4026860b0142061c19780ad0ab63ea485e8fdf007a046c02f847f0af243e432e806701ad017e2ad8051220e448c31084a9066a21f4404815700be019c7bf90f90902047a03acf11216201d47b2411f853e03da08ac11b01db4c2419940d7807a046c0ab880b101a20143e5888f0fce17bc0dc8333201208bc87d40ada1ce035c00a93e90159035e0bf8015215a035c0c08f9f1f9e046c2ad903f00ca055c407880d1072) (q (ReplayFast.packedGroup 6 0x1c432d865f042a09343048405015e0604358828d276a1ef43be825506460bb430540718046008410b806d02e601c2057c40505c901c610a80152ce101b63288479035606b424e8c7327a5008603680070042062c038821705ca02ba059c21705ca0e7a038c21705ca00549b6860880db062c01184790ca2008400381730206085c0368025226a0b94038808f80a24db2038c4552dfd01b60b986770c5a18ac23c81b500da115410b82e52dfd01b610b8d4105ca1ef46c693d702ee0d72010c02302e6040c05980210ca2330c89a8c73004a0bf40b9885d0369008605980cd019e001c0118173042e01b403880210316060400a817726da023c247860901e20a3c1c88d8f084101b6059806d004502ce10b803f000e008c23c810302e6033c066842b097e02cc9b68228816706a4c14844b06ea254a02ac103004a330ca014007842e008c02a8006808b040c022405582e6040c32884790c620094022c49d226a36a413e4007804605cc10b800700e211ec0228015241a17d40f280a5027d001e0c58001004605cc0818217042a001c214842b085a3f349fb8d0d1d364fd4a9683c304f2310c9c094eb09b630fc24b80250cae196c224844d02aa492c3368bbd07960b8c6849189056e52ec0a380b3017e0154072803714fd015602a80e501d6031c0cd8851042503ae3a08b6281cb0eb41fb887110e6456c8a8819b296e0392059c21701660356085916d0336456c438805512ae2b8a02ac0551e5d02ce03985ae814b0a2414381ac80f7009451e81e48047085c011966b00f5008e01180a5002a01ee03d8023023d029690d93a30451008e03d921b042e616c22a86510d0618c4052802300ea5bfa052c07b042e572c021804e80f7085c47b8217007e486c052807b0cae4c7c9c380b3001a03540758db101ea470c21e40f5835210cc4d3852b06ea133a075c63d287a4fd44d340d5a63e06a410b803f243603ac686821080f703ac06a84b7014a085c00081b30c7a014c7e681e5147a009432d80f503520a1403d934081eb062c5f1821724360b8c07886cf072a04cc10b84b70a9649bcb4f40d5814a085c08180d501d618f40298fcd03ca50f49fa8723188653ac0b2840529aa1ef2075c217007e486c11440d5842e00fc90d8dc90451029610b803f01aa131405240d581aa03dc0b190a481ab486c10b803f01aa18f41cf40d5a70e003400c931f0352486c10b803f2dee10f408e85f9249102ce31a8604814b029484540af815e3fdc11282271d6102be7fb96fb1d55017e246805e814b3abc149907c80db05cc10a4005800a02740364005807613c400280d5006a005484582bd20ee0d6c90f817f0b8a284c1ac80f480db00ec2788005014a01b4006809b01d6114c20840a5807e011c01d84f1000a02bc05281871bda00d41888344815f06940b0924304e10296002803b02fe062c00a81550c7e060484590950d920564846908f0c6a1a3432a937f03d2165c25e826a80db00ec2788005014a04fc03640a5800a027c038841080db001401d84f1091600540bf8a3b26da0d64057403ba0fa058c84a40058316046c036803b000a054201dc06d0ab64e840c0817f1f3218fc83e864f011203243b880a50ebe085c11b8ff720c63e4c01d925120f600ec1829251106640b2036c48920fa01b40a0400589e2062c002406d89e2062c0598005890e093c31795e9006a00148e5806d02a902ce0c580b3023700540aa40b381660544240809d20e2418c252817f1f8218fc08d93af064e42420a8c4f108aa0c320a0c1811f3104fe10a848b002a4db426a40f586222b9a01ec0f5028206a401e413783161ef499b87972c550326244864f01921a0a07ac1a9068610d401ec03d026d02e627889f7157901fe0b180b930b60aba03ac217002a01d410b80f50eea01fca1982ae80eb058c538404384ea06d403a865130b650cc021413d85fa27048d14139a69210fa098cf2f14063c6a086c639035e504c6e493f509b64f82055d0ff015643a2083c10309b503e60ac84ce81d7005410a40d183160012042c9eb15b62a5c1b08acc80e701cc1b8836515cd01ce57a836915b501560838109021a3a2201ac18b01760c540bf801502aa0fe401a86550c9e0c7a01ac15507f2060402a8131006901560238152806b03ac0aa83f90eba0cbc0c080351f4605dc0238433134e0c64012980700aa28f461e86c3012a01bc07c947727ea20ac633807280ab0554c03832f07f20344753826100aa085c3618e9f04724034039c0730ede4432039c03b0ebe31a201ac0eb02aa0fe402394e709a218d490e8131022e1d74012803506321a449ce8021012a1a0c18f4035865e3e8c07584d11e3a00d402394e7020605dc3af81012342085cb0b808505d657bc80680730a8a31a2039c3f900e64432098c52d0dbe099a075c04702fa35cc9e0843b03fa17d40758131027d04861079100823f03d410a411d893a127c012844f004104660d48230822b094405341138352059207dc1030cae0ffa078c2e50db60b8a076d329050503a60b19124808706a4090849d2aa2010c01240e1823a03a432d949b01c248b400680f081d3040c25b836281c3097c7e940b181623c72009c01320f9037e8868ed9058243fa06cc2fb09b5035e1428be281ab422c173907081a7448487482e7221903262fa80430045) (ReplayFast.packedGroup 6 0x3f340298001090e00740918020803b001c0c580110c7a085c9fb8013002e00240b980551f9a19c401486530c9e1934243801d01e23a140fc90a2803b001c0c5801302e6040c0bb80110c7a085c9fb8017001201547e686710052193c326848707960fb400f8dc929d605948b591a3288a060c0a380d500e607e48674009802e004c008821727ee014c31e817302ee062c00393f5003a00140f3800907da00860b986c300f63384329835902ba059c61e4009802605cc0038217002218f49fa801d000a079c7e680530d86002403d82eb19c232ca004c01d042e004c0b98009002218f49fa80050f390076008821727ee09fc31e93f5002e3f34081801302e600040c5800702460084be98db92fce00740f340218022085c31e93f5002605cc003801f000a079a00fc3950022000410b8fcd27ee048c029863d0206004c0b9818b000e121c00e8bed0f39007600e8155161e18fa00ec11300fa15e200bc0130852004410b93f71f9a014c31e817302ee00040c5800724be04040ec8257002e079c239801d00ca03f48cf801f21a20084163807b19c226ac0404021830636f41e6401f84ae040c26d829b0b3e0adc18d9328803b004c0b9817702020044000821727ee3f3492f81d9002e11cc00381e71b92330c358864d0ce247348b59094802f040c009817302ee004410b8097300e48bc26d8dc90009004e0088001000e085c009957b002e3f349fb817724be04040ec804b287a3f340bb81432af61a1c3f680ed0305005e00f805e802700440038217003a004c02f80a9002e367ca3b868728c207dc166861113c9004e00e8011000e085c7e6943d27ee1c8c01082171f9a4fdc1e1943d0286014c0c587bd021e00d40c183910736079c5f6947701e2004a010d43d042e3f349fb810302ca58143438023063d00760088001000e085c00e863d00a63f34a1e93f7096e050c1e181630266008c03d80211b3e05fc01284c324de53ba010c0210095009600a8d9f1a9a1a1cc07402382ee062c10b94770d86012c09680151b3e01a40aa93cd04c6160411080b480431a1c08c886e803b001c00e801f82c60f8a00ec18b002a05540b18019841e43fa00bc18b042e0b8c00283808023085c0088017003201bc32993ef003e1a1c341939b003a058c021401f802e004400c89e302ee085c03793ef0ca606040c581730136000c00f82e5198630f46c7851c803f001400b4019802e006400240038006458a00cc0170022001c10b8019042e05cc056821702e651dc064818b05c600540aa817701e20f9c034895104c6058c10c85808033007c00c864f0042121c01a8686804305dc0c582e505c600540aa818100420a3c146827d093e458c0bf86cf07e20d641fc826302620c8c0848084804305dc0c582e505c606046c784d9300e0334050817f0d9e04a4305401982ee062c172801905c60094661862f05fa06d426c9807014203c4639916a803f062c17295a5003317dc2ff849d147a1aa4665837304e9005e0088017000e008400c801f18e6085c011802b2129008e00c814a803f017c3178217268e052a00cc007002e009c0088021042e00643f1801f00be18bc10b934700fa062c17182e50f7a1e0c8d1813d026e00a409184bf02aa008c4a8803b1dae086c829403b831605540c5976d08b1008e0c5821705ca1ef48d18137019a1ac40818177233e03c41ca81590249007e02f862f042e4d1cb7f40198022085c003802100be18bc03e8017085a009c3388c73004600ac00f83a10032575407382c5058600fcc108559308e00ea01fd637019a08ac2c480788077062c0aa8021042e004400b8c73004600ac003805f0c5e009c216867100fa007c00c80e71bd20b0c16283a106ea18fcbf3815d0a6e03e200fc18b042e094cb6c80808033085c0158de9000e017c317837500fa0e84a15805102b204e429b801f003208ac2ac402b83160b8c17282b51479008e00880070042017c31780170ce20dd4639821700fa10b4013817703165bfc68582e305ca28f402a82b929c24c6c07c81270dd614da00bc011000e008402f862f042e005a010c0110316001c010802302aa085c0b9868700ea0e02011c01102e600842ad807e8043085c0b9862f002f1a0c32986e48023001c008801703ce131c02b401782fe062c00a815500220104003821702ee601c00b806f013e05cc2458f470856134401082630cba5e741d0802528564abc002402180de062c00a8155000e085c1138005016a0b94957865d0a750046008801780ba087411393a68023001c01080050022001c0b9848b085600840c5801502aa085c17182e5056601547a3865d002e089c0304017831600540aa817f016900460038021030200540c584a5042e005c097802300de027c008802b008e0f8402480a91f4e403c2788305037200ec17182e502ee4abc1598265147a0f9405180cb0fde1fcc206882f03a218a430a8fd1004a08245434023825e017200bc217000e008400b801502ee458c0118163025e00fc02ec21d201e0864826403f80de4fe402e4023815202c41f58f47008e042420f9391184d00860f381730095001e04780070cbe085c038803f004600840368228811f062c01180710856085c01f802100da001c0b98103004a015424e80b3011e136a038c21700460084036800702e606ac0d68591093e))) (q (ReplayFast.packedGroup 6 0x40c0b28051003653e405b8107188608ec03b96a48037000c02888e116e2204440d9151122258043d5971922f62d143998b630dda2e34026969b022a2d5200bd1750007005c0c5976d00062bdc0b7801a8007000c03180388037062cbb6801b138a2bd493e801b138a000c01c891b23de001c48e849903165db40bb8a7f0b6a4bdc2af88668037002c0c5976d000600e40bb8a7f0b6a1264a7a92f7122e246c0a38020802f062cbb680030072006c57a801715de007c2da817714fe218c0b68af71022226445d8a45159a0074c29869702560d0c20d8cb8803f2714bb6818b00362bd439b83a6802f5db40c5801b15ea000c01c85ad02ee005c00f89c509322faa00fd76d031605dc53f801b000600e42d68539003e0094062401f8016062cbb680030072006c0bb8a7f10c62bdc088816509e216b457a83c5048a0bdc38786330d2e02e424c8bdb25ee45640418aab028e0374334808d003e036c54b40258016062cbb6800300721264a7a803b122e246c010c83f23de149c08280068037062cbb6801b15de000c01c817714fe005c4318af7045a5fa4566401b83165db4001803902ee29fc4318af7048e08141058389070e271452280371f72204200cc00b020605cc2148d8f057604ec15040058016093400240098016040c12381fd0e2a006c0b781f5071a1a943c084b90042193c0f44003aeda05dc0c58003138a006457a873714fe005cc2a8917123224748f588250336002457785290b6234a41bb883e8013002400c818b005e00b43de8429004e09a404e8001152d0026012818b00062714017801915ea29fcb8880dd30aa24648f5800907ce005c48e88250336051c0b9873708824db46948aef085203ec69882d2805f062c00c8003138a2bd40bb836f14fd00b6005818b00590066005818b003200b6126802c803305dc0c5816f15ee29fc00189c5031624fc97b915929ea053c48b916501de0782001c025031605dc53f87d3007600bc55e8001152e249c0c5803300061ef4012818b02ee29fc01987d3157a00bc0008a970f322aac4ef8acd076253d448b87fd2f4a0064577403b828e05d41814033809a0092017c00b0a621d3c1d140258016062c56d83d9127e009401980bf02ee2bdc53f87b125ee00bc8ac4033804a062c56d83d9127e05dc53f802d02de1ec497b915915ee00be48b814d01de078c2f4402d82ee29fcb858004804b05dc0c58adb07b21ec448e8825122e1ff453f86171a4a3c2c0aa8147005a1ef40178aef018a16c41e2816300a207b4012870f016e0004c248a970ba22aaa017c16301a100b600180048057062c02d401f803e327200cc019000500a608180d8804b040c049402382e61aea004c195001100860b79692803f04442fe400d8316003200ec11113a9006e0b793e4803305cc152401787be0f4c53f40139722079a005c18b00320eb40058013035205540d1801701c62a2a005c00b2eda0242005c013035205540d185930b22163cbb6850300362dec1a391b11662007448b88a330861ec4b0087ab07962d143998bf9024633945aa8251014e1d1c4a3800100162c7a00ec0132eda068c281801b16f646c459885b707760d1c2c2858f0ffa45941068191031e359c6c580b702561a5ca75896f2c5e05cca1e400b896a033406e82dd0015006e0b785030036204440b915111ce021a00dc22d02de5db400981a30b0a163c6c588410e2a2cc421185528033024400bc50302b204cc8864013aa9221c48ba89570121004623e804e801f440c0b19120801b00e40bb917516e1002607983ce800f12644b14005800e003400280bb015500160038455001a0044003800f00ce001404487712256032411e821700263f940f78c9300110016896800521fd004e0c0800680230034069800708aa0034886806b020602846368164801b001c7f2800d006a005403393a3221a43fc2b082bd225a0224890400d800e00549d1959702b600640a44009a03206dc7d640078012037c0cf800703923b62004c0311fca002405e8e5f1db2448416490ff001a44b428f84b7098a131c90d80e91e624154111801b106a20e491c87eb039a022c80c8f8301ae06ca006ced9059243fc72f803101c100260048441055e50dc7f2800d00ce001489680890c9e064c3b88edd0ebe44ac00890192b924252008c2171db23cc40169251066e005a006c2f101fd0026004800d246643fa004d0ff30b63f9402780090ebe50947c186510ab606a4008862d0ee21a0c861912d0aee4c3c10b853324364154017864905f24bf40a28fac8023156c027912b002244b43e28edd042e004c00bd73720a9004e76c90e90066013c3af8337212a49440ff9018802344ac027875f0db2486c82a833f029607fc84a4009a7825d5425b94370cc613c40189425248a616c0d48179050a3b743a681851d16375c19b892514f9001e918985b001a076cbaa40058ac23f92001c1a90499000600382170022004c0b981770002122c02f80450c62518463981870006292c00f80a525360b32000c01302e600440008007042e18f40298fcd27ee0f0c00b82590012015400e81e7002a060404b8187177a5a7c00f80050246305432a875719320b3408685910499001610b93f71f9a0f0c00f8001230a001415c82b10cc1007e0c5821705c6001200ec013002218f410b93f7002e) (q (ReplayFast.packedGroup 5 0x1c0b9873702aa1ce4399976d16c62dc41a3816b17b600a43c181df003a2cc45a28123014e149c0fd8d8a800f00040c5801700061ce439b8155009a5db45b14005805e000400b818b00061ce400381550e660344053976d16c605ac00e8527000a50443208b54800f000439b8003805e005c0c58009000e13c4005800316e216d41a48bdb00521eac5988b45122e0b543fe889b004e183468c8b548017000400384f102e60a448db4007802600bc0c580170012001c028802b2216003c00687bd16f6002c0609112801f00bc0c5801701a2029c2d88b31305a007a006c02f002e062c015801519c21e0c02880d1078e07b4c02800d02460012006c02f0dbe1cb420e862d0429001e0178017031600240068b71004a2dec2da801b02aa0d245ed8029000e2cc45a28811004e008c1d38b550256181a006c001031600bc0aa8009001a13c40b98291001e083c008808921f9003601780010316005c0818155005600343de8019014e16c4294927d122e1ff4455883f0042125c59891a30d621bb42a08274803300640c08032805705dc01780310112013c18a802b0396019c10790ec805700bc0c58031009e022418a802d02fe00bc0188315009e017c0159754806705cc0058429303a10542aa4019801605cc2148019170a09a408b403180020c541bc402f8ebe00060bb8000800f12648a891fd10d21eac2ae800680575f3c474802a805b0fe42bc81548007030c001400b80160932015d6a5000500a65178002804f27ec001402591c2000a011d2d100050086b098002803f5534001401d801615da00dc50f0005004e2818002801b002c0b24001aeda0002004c3ad087100160018b45020213ac36192d702c63e1a000c18b000645d4001800116f208b40b780050406082c00e800d1b161a5c1fd4005845a2d540b7801300120014053817b026a3eb2009cb3117b60032000c01716f22dec00188e116e258cc598801b02aa007c00080b7019e0334a7c881122a25804c218b45109e08aa000c00311c22dc4b198b31002606040008b5504a2029c0118035276900060c083c305de000458f86e3148e025404c8a428027000c281815511c22dc4b198b310042008c10080a704a22d541e1802502560bbc0008055163e19d44e98a4703a6004c4254025ade63d2c37688110056533a010c003041e00845f196a48043079c87995d50c9a00a200fc15502c605cc002830f02fe012c090947700b21b0a00dc00311c22dc4b198b31002a006c0b18173000a00c4026817b007a2d8c053971904a2245c5aa87fd22ca5a04a7c8d6722f6000405b86970dda0cac58f401b8016000c4708b710a06) (ReplayFast.packedGroup 0 0x1770002062c00b8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40634 : (runProg 6 (evenMask 217) (s40634,get4 s40634 0) p40634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h63 h64 h72 h76 h80 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3401,(R Z7516 u92 92),(R u1 Z3 1)⟩,⟨Z969,Z4442,Z969,Z969⟩,⟨(R u80 Z1646 80),Z5433,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2512 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z141,Z3635,(R Z7662 u24 24),Z141⟩,⟨Z1128,(R Z4774 u72 72),Z1128,Z1128⟩,⟨Z1854,Z5598,Z1854,Z1854⟩,⟨(R Z2676 u120 120),(R (R Z6724 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3866,(R (R Z7793 u55 55) u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1315,(R Z4869 u72 72),Z1315,Z1315⟩,⟨(R u39 Z2039 39),Z5855,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2969,(R Z6974 u24 24),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4211,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1474 29),Z5275,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z7156 u44 44) u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R Z7565 u64 64),(R u65 Z29 65)⟩,⟨Z998,Z4494,Z998,Z998⟩,⟨Z1730,Z5462,Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R (R Z6544 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3680,(R (R Z7682 u24 24) u55 55),Z194⟩,⟨Z1148,(R Z4796 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5645,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),Z6810,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3923,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u65 Z441 65)⟩,⟨Z1353,Z5198,Z1353,Z1353⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6006,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2990,(R Z7012 u55 55),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),Z4260,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),Z5314,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z6292 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3205,(R (R Z7258 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z7597,(R u65 Z62 65)⟩,⟨(R Z1036 u92 92),Z4536,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1765,Z5518,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6612,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3741,(R (R (R Z7716 u44 44) u92 92) u108 108),(R u14 Z261 14)⟩,⟨Z1191,(R Z4819 u72 72),Z1191,Z1191⟩,⟨Z1960,Z5708,Z1960,Z1960⟩,⟨(R (R Z2835 u120 120) u127 127),Z6840,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4006 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1381,Z5222,Z1381,Z1381⟩,⟨(R Z2157 u44 44),Z6070,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3018 63),(R (R Z7061 u44 44) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4318,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5342,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z6412,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R (R Z7336 u24 24) u44 44) u108 108),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R (R Z7635 u24 24) u92 92),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z4654,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z5540,Z1822,Z1822⟩,⟨Z2626,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u39 Z304 39),Z3823,(R Z7747 u64 64),(R u39 Z304 39)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4842 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z1978 39),Z5740,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2927 113),(R Z6890 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4038 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1415,Z5245,Z1415,Z1415⟩,⟨Z2209,Z6130,Z2209,Z2209⟩,⟨Z3054,(R (R Z7117 u24 24) u64 64),Z3054,Z3054⟩⟩,⟨⟨Z930,Z4378,Z930,Z930⟩,⟨(R u93 Z1580 93),Z5385,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),(R Z6458 u24 24),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3339,(R (R Z7380 u44 44) u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R (R Z7532 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z980,Z4450,Z980,Z980⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R Z6510 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z160,Z3642,(R (R Z7666 u24 24) u64 64),Z160⟩,⟨Z1134,(R Z4779 u72 72),Z1134,Z1134⟩,⟨Z1863,Z5603,Z1863,Z1863⟩,⟨(R Z2680 u120 120),Z6746,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z357,Z3875,(R (R Z7800 u44 44) u108 108),Z357⟩,⟨Z1323,(R Z4884 u72 72),Z1323,Z1323⟩,⟨Z2043,Z5958,Z2043,Z2043⟩,⟨Z2975,(R (R Z6978 u24 24) u55 55),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4226,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5282,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z6232 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,(R (R Z7181 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R (R (R Z7571 u24 24) u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1005,Z4506,Z1005,Z1005⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6564,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3707,(R (R Z7687 u24 24) u64 64),(R u65 Z221 65)⟩,⟨(R (R Z1171 u24 24) u55 55),(R Z4801 u72 72),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z1936,Z5657,Z1936,Z1936⟩,⟨Z2770,(R Z6817 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z455,(R Z3986 u72 72),(R (R Z7830 u44 44) u108 108),Z455⟩,⟨(R Z1357 u92 92),Z5206,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2084 45),Z6024,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2994,(R (R Z7016 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z759 80),Z4277,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1501 29),Z5322,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R Z6358 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,(R (R (R Z7274 u44 44) u55 55) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z7606,(R u65 Z66 65)⟩,⟨(R Z1040 u92 92),Z4548,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1799,Z5523,Z1799,Z1799⟩,⟨(R u49 Z2590 49),Z6624,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3760,(R (R Z7722 u64 64) u92 92),(R u14 Z267 14)⟩,⟨Z1195,(R Z4824 u72 72),Z1195,Z1195⟩,⟨Z1964,Z5714,Z1964,Z1964⟩,⟨(R u56 Z2852 56),(R (R Z6856 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z524,(R Z4012 u72 72),Z524,Z524⟩,⟨Z1400,Z5228,Z1400,Z1400⟩,⟨Z2179,Z6080,Z2179,Z2179⟩,⟨Z3033,(R Z7095 u24 24),Z3033,Z3033⟩⟩,⟨⟨Z883,Z4332,Z883,Z883⟩,⟨(R Z1552 u78 78),Z5354,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2412 109),Z6426,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3318,(R (R (R Z7346 u44 44) u92 92) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R (R (R Z7639 u24 24) u55 55) u92 92),(R u1 Z104 1)⟩,⟨Z1102,Z4682,Z1102,Z1102⟩,⟨Z1830,Z5554,Z1830,Z1830⟩,⟨(R u56 Z2646 56),Z6668,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u39 Z309 39),Z3830,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u39 Z309 39)⟩,⟨(R u29 Z1255 29),(R Z4847 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),Z5750,(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u113 Z2939 113),(R Z6920 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4042 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1422,Z5253,Z1422,Z1422⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7127 u64 64) u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z934,Z4396,Z934,Z934⟩,⟨(R u93 Z1591 93),Z5401,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3355,(R Z7396 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R (R Z7547 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z985,Z4470,Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5451,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z6520 u55 55) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3649,(R (R (R Z7670 u24 24) u44 44) u108 108),(R Z166 u12 12)⟩,⟨Z1139,(R Z4785 u72 72),Z1139,Z1139⟩,⟨(R Z1868 u108 108),Z5612,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),Z6793,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3879,(R Z7807 u64 64),(R Z375 u16 16)⟩,⟨Z1330,(R Z4895 u72 72),Z1330,Z1330⟩,⟨(R u56 Z2047 56),(R Z5982 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2982,(R (R (R Z6985 u44 44) u92 92) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4235,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1489 93),Z5295,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6256,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3183 u61 61),(R Z7214 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R (R Z7577 u24 24) u64 64),(R u1 Z38 1)⟩,⟨Z1019,Z4520,Z1019,Z1019⟩,⟨Z1753,Z5494,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6584,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R (R (R Z7705 u44 44) u92 92) u108 108),(R u65 Z233 65)⟩,⟨Z1179,(R Z4807 u72 72),Z1179,Z1179⟩,⟨Z1945,Z5666,Z1945,Z1945⟩,⟨Z2780,(R Z6823 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z476 14),(R Z3991 u72 72),(R (R Z7850 u55 55) u64 64),(R u14 Z476 14)⟩,⟨Z1362,Z5211,Z1362,Z1362⟩,⟨(R u109 Z2121 109),Z6034,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2998,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z813 80),Z4288,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1505 29),Z5329,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6378,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7291 u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3543,(R (R (R Z7614 u44 44) u55 55) u108 108),(R u65 Z70 65)⟩,⟨(R u29 Z1056 29),Z4572,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1812 u103 103),Z5529,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3764,(R (R (R Z7729 u55 55) u64 64) u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨Z1199,(R Z4831 u72 72),Z1199,Z1199⟩,⟨Z1969,Z5720,Z1969,Z1969⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),Z6861,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z531,(R Z4022 u72 72),Z531,Z531⟩,⟨Z1406,Z5233,Z1406,Z1406⟩,⟨(R Z2184 u108 108),Z6096,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3045,Z7105,Z3045,Z3045⟩⟩,⟨⟨Z908,Z4344,Z908,Z908⟩,⟨(R u29 Z1556 29),Z5364,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R Z6436 u55 55),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,⟨Z3325,Z7356,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R (R Z7645 u24 24) u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z4704,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1839 u44 44),Z5572,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2662,Z6680,Z2662,Z2662⟩⟩,⟨⟨Z317,Z3848,Z7771,Z317⟩,⟨(R u93 Z1292 93),(R Z4853 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5781,Z2030,Z2030⟩,⟨Z2952,(R Z6947 u24 24),Z2952,Z2952⟩⟩,⟨⟨Z554,Z4192,Z554,Z554⟩,⟨Z1431,Z5259,Z1431,Z1431⟩,⟨Z2235,Z6164,Z2235,Z2235⟩,⟨Z3080,(R (R Z7138 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z953,Z4403,Z953,Z953⟩,⟨(R (R Z1627 u16 16) u24 24),Z5418,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2502 49),(R Z6476 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3375,(R Z7500 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u65 Z25 65)⟩,⟨Z991,Z4486,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5457,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3671,(R (R Z7677 u24 24) u64 64),(R u76 Z181 76)⟩,⟨Z1144,(R Z4789 u72 72),Z1144,Z1144⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5623,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2736 56),(R Z6805 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z406,Z3883,(R Z7817 u64 64),Z406⟩,⟨Z1343,Z5194,Z1343,Z1343⟩,⟨Z2067,Z5996,Z2067,Z2067⟩,⟨Z2986,Z7001,Z2986,Z2986⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4248,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1493 93),Z5301,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6272,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3198,(R (R (R Z7231 u24 24) u44 44) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R Z7583 u92 92),(R u1 Z42 1)⟩,⟨Z1027,Z4532,Z1027,Z1027⟩,⟨Z1760,Z5510,Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R Z6600 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3735,(R (R (R Z7712 u44 44) u92 92) u108 108),(R u14 Z249 14)⟩,⟨Z1183,(R Z4813 u72 72),Z1183,Z1183⟩,⟨Z1953,Z5688,Z1953,Z1953⟩,⟨(R Z2784 u120 120),(R Z6831 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z3998 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2136,(R Z6056 u24 24),Z2136,Z2136⟩,⟨(R u63 Z3006 63),(R (R Z7046 u44 44) u108 108),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4308,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),Z5337,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R Z6402 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3306,Z7323,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R Z7626 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4602,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z5535,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R (R Z6640 u44 44) u55 55) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3793,(R (R Z7734 u44 44) u108 108),(R Z298 u78 78)⟩,⟨Z1232,(R Z4836 u72 72),Z1232,Z1232⟩,⟨Z1973,Z5733,Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4029 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1410 u92 92),Z5240,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3049,(R (R (R Z7111 u24 24) u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z923,Z4362,Z923,Z923⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5377,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2469,(R Z6448 u64 64),Z2469,Z2469⟩,⟨Z3331,(R Z7376 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R (R Z7656 u24 24) u55 55),(R u65 Z128 65)⟩,⟨Z1122,(R Z4770 u72 72),Z1122,Z1122⟩,⟨Z1847,Z5587,Z1847,Z1847⟩,⟨Z2669,(R Z6706 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z343,Z3857,(R (R (R Z7778 u44 44) u55 55) u108 108),Z343⟩,⟨Z1307,(R Z4859 u72 72),Z1307,Z1307⟩,⟨(R u39 Z2035 39),Z5809,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2962,(R Z6960 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z564,Z4200,Z564,Z564⟩,⟨(R Z1439 u12 12),Z5265,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R Z2239 u108 108),Z6180,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3100 u92 92),(R Z7151 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z959,Z4425,Z959,Z959⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5426,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6484 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3393,(R Z7506 u24 24),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7517 u92 92),(R u1 Z5 1)⟩,⟨Z970,Z4444,Z970,Z970⟩,⟨(R u80 Z1648 80),Z5434,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2513 113),(R Z6500 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z147,Z3637,(R (R Z7663 u24 24) u55 55),Z147⟩,⟨Z1131,(R Z4775 u72 72),Z1131,Z1131⟩,⟨Z1856,Z5599,Z1856,Z1856⟩,⟨(R Z2677 u120 120),(R Z6730 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3868,(R (R Z7797 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1317,(R Z4871 u72 72),Z1317,Z1317⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5866,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2970,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4212,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1477 29),Z5278,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6224,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R (R Z7567 u24 24) u92 92),(R u65 Z30 65)⟩,⟨Z999,Z4496,Z999,Z999⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6548,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R (R Z7683 u24 24) u55 55),(R u1 Z195 1)⟩,⟨Z1160,(R Z4797 u72 72),Z1160,Z1160⟩,⟨(R Z1920 u103 103),Z5650,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R (R Z6811 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),Z3946,(R (R (R Z7823 u44 44) u55 55) u108 108),(R u65 Z446 65)⟩,⟨(R Z1354 u92 92),Z5199,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6008,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2991,Z7013,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z756 80),Z4262,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1498 93),Z5315,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3206,(R (R Z7265 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R (R Z7598 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z1037 u92 92),Z4542,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u39 Z1770 39),Z5519,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R Z6614 u55 55),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3756,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R u14 Z262 14)⟩,⟨Z1192,(R Z4820 u72 72),Z1192,Z1192⟩,⟨Z1961,Z5710,Z1961,Z1961⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6841 u44 44) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4007 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1382,Z5223,Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z6072,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3023,(R Z7064 u55 55),Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4322,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5347,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z6416,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7339 u24 24) u55 55),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3587,(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),(R u1 Z101 1)⟩,⟨Z1091,Z4656,Z1091,Z1091⟩,⟨Z1824,Z5546,Z1824,Z1824⟩,⟨Z2628,Z6656,Z2628,Z2628⟩⟩,⟨⟨Z305,Z3826,(R (R Z7748 u44 44) u108 108),Z305⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4843 u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u39 Z1981 39),Z5741,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2928 113),(R Z6900 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4039 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1417,Z5247,Z1417,Z1417⟩,⟨(R (R Z2210 u44 44) u47 47),Z6132,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3056,(R Z7120 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z931,Z4380,Z931,Z931⟩,⟨(R u93 Z1581 93),Z5387,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2481 80),(R Z6460 u24 24),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3341,(R (R Z7381 u44 44) u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R Z7535 u55 55),(R u1 Z18 1)⟩,⟨Z981,Z4452,Z981,Z981⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6512 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3644,(R (R (R Z7667 u24 24) u44 44) u108 108),(R Z162 u12 12)⟩,⟨Z1135,(R Z4781 u72 72),Z1135,Z1135⟩,⟨(R Z1865 u108 108),Z5605,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2687 49),(R Z6747 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z360,Z3876,(R (R Z7801 u44 44) u108 108),Z360⟩,⟨Z1327,(R Z4886 u72 72),Z1327,Z1327⟩,⟨(R u56 Z2044 56),Z5974,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2976,(R Z6979 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4228,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1486 93),Z5283,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6238,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7204 u92 92),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7572 u24 24),Z35⟩,⟨Z1009,Z4514,Z1009,Z1009⟩,⟨Z1750,Z5478,Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,(R Z7689 u92 92),(R u65 Z226 65)⟩,⟨(R (R Z1172 u24 24) u55 55),(R Z4802 u72 72),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨Z2777,(R (R Z6818 u24 24) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z459,(R Z3988 u72 72),(R (R (R Z7831 u44 44) u64 64) u108 108),Z459⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨(R u109 Z2110 109),(R Z6026 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2995,(R (R Z7017 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨Z776,Z4278,Z776,Z776⟩,⟨(R u29 Z1502 29),Z5324,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6360 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7275 u44 44) u108 108),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,(R Z7611 u64 64),(R u65 Z67 65)⟩,⟨(R Z1041 u92 92),Z4556,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1800,Z5525,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R Z6626 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,Z3761,(R (R Z7723 u55 55) u92 92),Z270⟩,⟨Z1196,(R Z4826 u72 72),Z1196,Z1196⟩,⟨Z1966,Z5715,Z1966,Z1966⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z6857,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z525,(R Z4013 u72 72),Z525,Z525⟩,⟨Z1401,Z5229,Z1401,Z1401⟩,⟨Z2180,Z6084,Z2180,Z2180⟩,⟨Z3034,(R Z7096 u92 92),Z3034,Z3034⟩⟩,⟨⟨Z894,Z4334,Z894,Z894⟩,⟨Z1553,Z5358,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6428,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,(R Z7347 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R (R Z7640 u24 24) u92 92),(R u65 Z115 65)⟩,⟨Z1105,Z4686,Z1105,Z1105⟩,⟨Z1831,Z5556,Z1831,Z1831⟩,⟨(R u56 Z2647 56),(R Z6670 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u39 Z310 39),Z3832,(R Z7762 u64 64),(R u39 Z310 39)⟩,⟨(R u93 Z1281 93),(R Z4849 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5772,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2942,(R (R Z6925 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z548 76),(R Z4043 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1424,Z5255,Z1424,Z1424⟩,⟨Z2231,Z6152,Z2231,Z2231⟩,⟨(R Z3074 u64 64),Z7129,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z936,Z4397,Z936,Z936⟩,⟨(R u93 Z1593 93),Z5403,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3357,(R Z7489 u24 24),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R (R (R Z7548 u44 44) u55 55) u108 108),(R u65 Z22 65)⟩,⟨Z986,Z4472,Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5452,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6524 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3651,(R (R (R Z7671 u24 24) u44 44) u108 108),(R Z167 u12 12)⟩,⟨Z1140,(R Z4786 u72 72),Z1140,Z1140⟩,⟨(R Z1869 u108 108),Z5615,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R Z6794 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3880,(R Z7811 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨Z1332,(R Z4896 u72 72),Z1332,Z1332⟩,⟨Z2048,(R Z5984 u24 24),Z2048,Z2048⟩,⟨Z2983,(R (R Z6988 u55 55) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4236,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1490 93),Z5296,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6260,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,(R Z7216 u92 92),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z7580 u92 92),(R u1 Z39 1)⟩,⟨Z1021,Z4526,Z1021,Z1021⟩,⟨Z1755,Z5500,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z6586 u55 55),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R Z7706 u92 92),(R u65 Z239 65)⟩,⟨Z1180,(R Z4808 u72 72),Z1180,Z1180⟩,⟨Z1946,Z5669,Z1946,Z1946⟩,⟨(R Z2781 u120 120),(R (R Z6825 u24 24) u55 55),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u14 Z477 14),(R Z3992 u72 72),(R Z7852 u64 64),(R u14 Z477 14)⟩,⟨Z1363,Z5212,Z1363,Z1363⟩,⟨(R u109 Z2122 109),Z6036,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z7026 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4294,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5330,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2337 45),Z6392,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R (R Z7313 u44 44) u108 108),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,(R (R Z7616 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),Z4580,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1813 u103 103),Z5530,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3765,(R (R Z7731 u64 64) u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨Z1200,(R Z4832 u72 72),Z1200,Z1200⟩,⟨Z1970,Z5722,Z1970,Z1970⟩,⟨(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R Z6862 u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4023 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1407 u92 92),Z5235,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2185 u108 108),(R Z6098 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3046 u127 127),(R Z7106 u64 64),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z920,Z4350,Z920,Z920⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5368,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6440,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3326,(R Z7358 u55 55),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R Z7648 u24 24) u55 55),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),Z4722,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1843 u44 44),Z5574,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2663,(R Z6696 u55 55),Z2663,Z2663⟩⟩,⟨⟨(R u39 Z320 39),Z3849,(R Z7772 u55 55),(R u39 Z320 39)⟩,⟨(R u93 Z1293 93),(R Z4854 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2032 39),Z5797,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2953,Z6954,Z2953,Z2953⟩⟩,⟨⟨Z555,Z4194,Z555,Z555⟩,⟨(R Z1434 u12 12),Z5261,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2236 u108 108),(R Z6166 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3083,(R (R Z7145 u44 44) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z954,Z4404,Z954,Z954⟩,⟨(R (R Z1628 u24 24) u64 64),Z5419,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6478 u24 24) u55 55),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3378,(R (R Z7501 u24 24) u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R Z7556 u64 64),(R u65 Z26 65)⟩,⟨Z992,Z4488,Z992,Z992⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6536,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3672,(R (R Z7678 u24 24) u55 55),(R u76 Z182 76)⟩,⟨Z1145,(R Z4790 u72 72),Z1145,Z1145⟩,⟨(R u45 Z1879 45),Z5633,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2747 56),(R Z6806 u24 24),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R (R (R Z7819 u44 44) u55 55) u108 108),(R u1 Z408 1)⟩,⟨Z1350,Z5195,Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),Z5998,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2987,(R (R Z7002 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4254,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1494 93),Z5304,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z6280 u55 55),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3199,(R (R Z7237 u24 24) u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R (R Z7587 u64 64) u92 92),(R u1 Z43 1)⟩,⟨Z1028,Z4533,Z1028,Z1028⟩,⟨Z1761,Z5514,Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3737,(R (R (R Z7713 u44 44) u92 92) u108 108),(R u14 Z255 14)⟩,⟨Z1184,(R Z4814 u72 72),Z1184,Z1184⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨Z2785,(R (R (R Z6832 u44 44) u92 92) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z489 76),(R Z3999 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨Z2145,(R Z6058 u92 92),Z2145,Z2145⟩,⟨Z3009,Z7055,Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4313,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5338,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2357 109),(R Z6404 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3311 u120 120) u127 127),(R (R Z7325 u44 44) u108 108),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R (R Z7629 u55 55) u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3794,(R (R Z7741 u44 44) u108 108),(R (R Z299 u72 72) u78 78)⟩,⟨Z1238,(R Z4838 u72 72),Z1238,Z1238⟩,⟨Z1974,Z5735,Z1974,Z1974⟩,⟨(R u49 Z2901 49),(R Z6873 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4030 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1411 u92 92),Z5241,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨(R Z3050 u127 127),(R Z7112 u24 24),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z924,Z4364,Z924,Z924⟩,⟨(R u29 Z1567 29),Z5380,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),(R (R Z6450 u24 24) u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3333,(R (R Z7377 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R Z7657 u24 24),(R u65 Z129 65)⟩,⟨Z1124,(R Z4771 u72 72),Z1124,Z1124⟩,⟨Z1848,Z5588,Z1848,Z1848⟩,⟨Z2670,(R Z6712 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z347 u72 72),Z3858,(R (R Z7779 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1309,(R Z4861 u72 72),Z1309,Z1309⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5844,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2964,(R Z6967 u55 55),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4202,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1468 29),Z5266,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u108 108),Z6182,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7152 u44 44) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z960,Z4426,Z960,Z960⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5428,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6486 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,(R Z7509 u24 24),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R (R Z7521 u64 64) u92 92),(R u1 Z9 1)⟩,⟨Z971,Z4446,Z971,Z971⟩,⟨(R u80 Z1652 80),Z5438,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2514 113),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z148,Z3639,(R Z7664 u24 24),Z148⟩,⟨Z1132,(R Z4777 u72 72),Z1132,Z1132⟩,⟨Z1857,Z5601,Z1857,Z1857⟩,⟨Z2678,(R Z6736 u24 24),Z2678,Z2678⟩⟩,⟨⟨(R Z352 u103 103),Z3873,(R (R Z7798 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1321,(R Z4873 u72 72),Z1321,Z1321⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨Z2972,(R Z6976 u24 24),Z2972,Z2972⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4216,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5279,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7162 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R Z7569 u24 24),(R u65 Z31 65)⟩,⟨Z1003,Z4502,Z1003,Z1003⟩,⟨Z1736,Z5474,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6552,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R (R (R Z7684 u24 24) u55 55) u64 64),(R u1 Z200 1)⟩,⟨(R Z1169 u24 24),(R Z4799 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨Z2768,Z6812,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z447 65),(R Z3982 u72 72),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z447 65)⟩,⟨(R Z1355 u92 92),Z5203,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6012,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2992,Z7014,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z757 80),Z4266,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1499 93),Z5317,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z6352,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3207,(R Z7271 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R Z7604 u64 64),(R u65 Z64 65)⟩,⟨Z1038,Z4546,Z1038,Z1038⟩,⟨(R u39 Z1784 39),Z5521,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2579 49),(R Z6616 u55 55),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3758,(R (R Z7719 u55 55) u92 92),Z263⟩,⟨Z1193,(R Z4821 u72 72),Z1193,Z1193⟩,⟨Z1962,Z5711,Z1962,Z1962⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6848,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4008 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1383,Z5224,Z1383,Z1383⟩,⟨Z2170,(R (R Z6074 u44 44) u108 108),Z2170,Z2170⟩,⟨Z3028,Z7066,Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4326,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5349,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2381 u78 78),(R (R Z6422 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3316 u120 120),(R Z7341 u24 24),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R (R Z7637 u24 24) u92 92),(R u1 Z102 1)⟩,⟨Z1095,Z4662,Z1095,Z1095⟩,⟨Z1825,Z5548,Z1825,Z1825⟩,⟨(R u56 Z2633 56),(R Z6660 u55 55),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u39 Z307 39),Z3827,(R (R Z7749 u44 44) u108 108),(R u39 Z307 39)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4844 u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u39 Z1984 39),Z5744,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2933 113),(R Z6905 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4040 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1418,Z5249,Z1418,Z1418⟩,⟨(R (R Z2212 u44 44) u47 47),Z6136,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3061,(R (R (R Z7121 u44 44) u92 92) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z932,Z4386,Z932,Z932⟩,⟨(R u93 Z1582 93),Z5388,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u108 108),(R Z6462 u24 24),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3351,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R (R Z7539 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z983,Z4458,Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5447,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6516 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z164,Z3645,(R (R (R Z7668 u24 24) u44 44) u108 108),Z164⟩,⟨Z1136,(R Z4782 u72 72),Z1136,Z1136⟩,⟨(R Z1866 u108 108),Z5606,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),Z6766,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3877,(R (R (R Z7802 u44 44) u64 64) u108 108),Z366⟩,⟨Z1328,(R Z4887 u72 72),Z1328,Z1328⟩,⟨Z2045,Z5978,Z2045,Z2045⟩,⟨Z2978,(R (R Z6981 u24 24) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4230,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1487 93),Z5292,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6244,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7208 u44 44) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R Z7575 u24 24),(R u1 Z36 1)⟩,⟨Z1016,Z4516,Z1016,Z1016⟩,⟨Z1751,Z5489,Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R (R (R Z7690 u44 44) u92 92) u108 108),(R u65 Z227 65)⟩,⟨(R (R Z1173 u24 24) u55 55),(R Z4804 u72 72),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z1940,Z5660,Z1940,Z1940⟩,⟨Z2778,(R Z6821 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z465 14),(R Z3989 u72 72),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u14 Z465 14)⟩,⟨(R Z1359 u92 92),Z5209,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2115 109),(R Z6028 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2996,(R (R Z7019 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4280,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5325,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2334 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,(R (R Z7612 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1042,Z4564,Z1042,Z1042⟩,⟨Z1801,Z5526,Z1801,Z1801⟩,⟨(R u113 Z2602 113),(R Z6628 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3762,(R (R Z7726 u64 64) u92 92),Z283⟩,⟨Z1197,(R Z4827 u72 72),Z1197,Z1197⟩,⟨Z1967,Z5718,Z1967,Z1967⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z6858,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z529,(R Z4015 u72 72),Z529,Z529⟩,⟨Z1403,Z5230,Z1403,Z1403⟩,⟨Z2182,(R Z6088 u55 55),Z2182,Z2182⟩,⟨Z3035,Z7098,Z3035,Z3035⟩⟩,⟨⟨Z906,Z4336,Z906,Z906⟩,⟨(R u29 Z1554 29),Z5361,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6432,Z2435,Z2435⟩,⟨Z3320,(R (R Z7352 u64 64) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R (R Z7641 u24 24) u92 92),(R u65 Z116 65)⟩,⟨Z1114,Z4700,Z1114,Z1114⟩,⟨Z1834,Z5567,Z1834,Z1834⟩,⟨Z2648,(R Z6672 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z314,Z3843,(R (R Z7769 u44 44) u108 108),Z314⟩,⟨(R u93 Z1286 93),(R Z4850 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z5776,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨Z2946,(R Z6928 u55 55),Z2946,Z2946⟩⟩,⟨⟨Z550,(R Z4044 u72 72),Z550,Z550⟩,⟨Z1426,Z5256,Z1426,Z1426⟩,⟨Z2232,(R Z6154 u55 55),Z2232,Z2232⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7130 u44 44) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z941,Z4401,Z941,Z941⟩,⟨(R Z1604 u127 127),Z5409,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2496 49),(R Z6470 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3359,(R (R Z7494 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R (R Z7549 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z988,Z4476,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5454,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z6528 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u76 Z175 76),Z3654,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u76 Z175 76)⟩,⟨Z1142,(R Z4787 u72 72),Z1142,Z1142⟩,⟨(R Z1870 u108 108),Z5620,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,(R (R Z6799 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3881,(R (R Z7814 u55 55) u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,(R Z4901 u72 72),Z1341,Z1341⟩,⟨(R u56 Z2049 56),(R Z5986 u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2984,(R (R Z6991 u64 64) u92 92),Z2984,Z2984⟩⟩,⟨⟨Z724,Z4242,Z724,Z724⟩,⟨(R u93 Z1491 93),Z5298,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3196,(R (R Z7220 u44 44) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R (R (R Z7581 u44 44) u92 92) u108 108),(R u1 Z40 1)⟩,⟨Z1022,Z4527,Z1022,Z1022⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z6588 u55 55),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3722,(R (R Z7708 u55 55) u92 92),Z244⟩,⟨Z1181,(R Z4810 u72 72),Z1181,Z1181⟩,⟨Z1948,Z5675,Z1948,Z1948⟩,⟨(R Z2782 u120 120),(R Z6826 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z478 14),(R Z3994 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1365,Z5213,Z1365,Z1365⟩,⟨(R u109 Z2128 109),Z6046,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3000 63),(R Z7030 u64 64),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4296,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1507 29),Z5331,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6398 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3302,(R Z7316 u55 55),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R (R (R Z7617 u44 44) u64 64) u108 108),Z88⟩,⟨Z1065,Z4584,Z1065,Z1065⟩,⟨(R Z1814 u103 103),Z5532,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3773,(R (R Z7732 u64 64) u92 92),(R Z296 u72 72)⟩,⟨Z1228,(R Z4833 u72 72),Z1228,Z1228⟩,⟨Z1971,Z5723,Z1971,Z1971⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z6863 u44 44) u108 108),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4024 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1408 u92 92),Z5236,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2186 u108 108),(R Z6100 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3047 u127 127),(R (R Z7107 u24 24) u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z921,Z4352,Z921,Z921⟩,⟨(R u29 Z1564 29),Z5373,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6444,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3327,(R (R Z7363 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7652 u24 24),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),(R Z4768 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1844 u44 44),Z5578,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2664,(R (R Z6700 u55 55) u64 64),Z2664,Z2664⟩⟩,⟨⟨Z321,Z3854,(R Z7775 u64 64),Z321⟩,⟨(R u93 Z1299 93),(R Z4856 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5802,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2958,(R Z6958 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z557,Z4196,Z557,Z557⟩,⟨(R Z1436 u12 12),Z5262,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R Z2237 u108 108),(R Z6168 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3089,(R Z7148 u55 55),Z3089,Z3089⟩⟩,⟨⟨Z955,Z4414,Z955,Z955⟩,⟨(R (R Z1629 u16 16) u64 64),Z5420,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6480 u24 24) u55 55),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R Z7503 u24 24),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R Z7560 u64 64),(R u65 Z27 65)⟩,⟨Z993,Z4490,Z993,Z993⟩,⟨Z1723,Z5459,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6540,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3675,(R Z7679 u24 24),(R u76 Z187 76)⟩,⟨Z1146,(R Z4792 u72 72),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5638,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),(R Z6807 u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z429 u13 13),Z3885,(R (R Z7820 u44 44) u108 108),(R Z429 u13 13)⟩,⟨Z1351,Z5196,Z1351,Z1351⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6002 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2988,(R (R Z7009 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4256,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1495 93),Z5305,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3201,(R (R (R Z7241 u44 44) u92 92) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7589,(R u1 Z44 1)⟩,⟨Z1031,Z4534,Z1031,Z1031⟩,⟨Z1762,Z5515,Z1762,Z1762⟩,⟨(R u113 Z2558 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3738,(R (R (R (R Z7714 u44 44) u55 55) u92 92) u108 108),(R u14 Z256 14)⟩,⟨Z1186,(R Z4815 u72 72),Z1186,Z1186⟩,⟨Z1956,Z5699,Z1956,Z1956⟩,⟨(R Z2786 u120 120),(R Z6834 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z495,(R Z4002 u72 72),Z495,Z495⟩,⟨Z1376,Z5219,Z1376,Z1376⟩,⟨Z2146,(R Z6060 u92 92),Z2146,Z2146⟩,⟨(R u63 Z3012 63),(R Z7056 u24 24),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4314,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z5340,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R Z6406 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3312 u120 120) u127 127),(R Z7331 u64 64),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,(R Z7631 u64 64),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4616,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3797,Z7742,Z300⟩,⟨(R Z1248 u72 72),(R Z4839 u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1975,Z5736,Z1975,Z1975⟩,⟨(R u49 Z2902 49),(R Z6882 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4031 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨Z2203,(R Z6122 u24 24),Z2203,Z2203⟩,⟨(R Z3051 u127 127),(R (R Z7114 u24 24) u55 55),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z926,Z4370,Z926,Z926⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5383,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u80 Z2471 80),(R (R Z6452 u24 24) u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3335,(R (R Z7378 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R (R (R Z7660 u24 24) u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1125,(R Z4772 u72 72),Z1125,Z1125⟩,⟨Z1850,Z5589,Z1850,Z1850⟩,⟨Z2674,(R Z6719 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3860,(R (R Z7780 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1310,(R Z4863 u72 72),Z1310,Z1310⟩,⟨(R u39 Z2037 39),Z5845,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2965,(R Z6970 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z593 76),Z4206,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1469 29),Z5272,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,(R Z6190 u92 92),Z2241,Z2241⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7153 u44 44) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z967,Z4428,Z967,Z967⟩,⟨(R u80 Z1640 80),Z5429,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2510 113),(R Z6488 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3397,(R (R Z7511 u24 24) u64 64),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R (R Z7524 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z979,Z4448,Z979,Z979⟩,⟨(R Z1654 u92 92),Z5440,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2515 113),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z153,Z3641,(R Z7665 u24 24),Z153⟩,⟨Z1133,(R Z4778 u72 72),Z1133,Z1133⟩,⟨Z1860,Z5602,Z1860,Z1860⟩,⟨(R Z2679 u120 120),(R Z6737 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z354,Z3874,(R (R (R Z7799 u44 44) u55 55) u108 108),Z354⟩,⟨Z1322,(R Z4874 u72 72),Z1322,Z1322⟩,⟨(R u56 Z2042 56),Z5956,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2973,(R Z6977 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R Z6230 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7169 u55 55) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R Z7570 u24 24),(R u65 Z32 65)⟩,⟨Z1004,Z4504,Z1004,Z1004⟩,⟨Z1737,Z5475,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R Z6556 u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3688,(R (R Z7686 u24 24) u64 64),(R u1 Z207 1)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z4800 u72 72),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨Z2769,Z6813,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z452 65),(R Z3984 u72 72),(R (R (R (R Z7829 u44 44) u55 55) u64 64) u108 108),(R u65 Z452 65)⟩,⟨(R Z1356 u92 92),Z5205,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2083,(R Z6016 u55 55),Z2083,Z2083⟩,⟨Z2993,(R Z7015 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z758 80),Z4270,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1500,Z5320,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z6356 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3208,(R (R Z7272 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R (R Z7605 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R Z1039 u92 92),Z4547,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1789,Z5522,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6620,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3759,(R Z7721 u92 92),(R u14 Z264 14)⟩,⟨Z1194,(R Z4823 u72 72),Z1194,Z1194⟩,⟨Z1963,Z5712,Z1963,Z1963⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6849 u44 44) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z512,(R Z4011 u72 72),Z512,Z512⟩,⟨Z1386,Z5226,Z1386,Z1386⟩,⟨Z2171,(R (R Z6076 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3029,(R (R Z7088 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4328,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),Z5353,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,(R (R Z7342 u24 24) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R (R Z7638 u24 24) u92 92),(R u1 Z103 1)⟩,⟨Z1101,Z4666,Z1101,Z1101⟩,⟨Z1828,Z5553,Z1828,Z1828⟩,⟨(R u56 Z2645 56),Z6664,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z308,Z3829,(R (R (R Z7750 u44 44) u55 55) u108 108),Z308⟩,⟨Z1254,(R Z4846 u72 72),Z1254,Z1254⟩,⟨(R u39 Z1990 39),Z5745,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2934 113),(R Z6906 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4041 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1420,Z5252,Z1420,Z1420⟩,⟨Z2229,Z6138,Z2229,Z2229⟩,⟨Z3067,(R Z7126 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z933,Z4394,Z933,Z933⟩,⟨(R u93 Z1590 93),Z5398,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z6464 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,(R (R Z7394 u55 55) u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,(R (R Z7546 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z984,Z4462,Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5449,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6518 u55 55) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3647,(R (R (R (R Z7669 u24 24) u44 44) u55 55) u108 108),(R Z165 u12 12)⟩,⟨Z1137,(R Z4784 u72 72),Z1137,Z1137⟩,⟨Z1867,Z5608,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z6770,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3878,Z7803,(R (R Z374 u16 16) u24 24)⟩,⟨Z1329,(R Z4889 u72 72),Z1329,Z1329⟩,⟨(R u56 Z2046 56),Z5980,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2979,(R Z6984 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4234,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1488 93),Z5293,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R Z6246 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7210,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R Z7576 u24 24),(R u1 Z37 1)⟩,⟨Z1018,Z4518,Z1018,Z1018⟩,⟨Z1752,Z5491,Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6580,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R (R (R Z7698 u44 44) u92 92) u108 108),(R u65 Z232 65)⟩,⟨Z1175,(R Z4806 u72 72),Z1175,Z1175⟩,⟨Z1943,Z5661,Z1943,Z1943⟩,⟨Z2779,(R (R (R Z6822 u24 24) u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z466 14),(R Z3990 u72 72),(R Z7847 u64 64),(R u14 Z466 14)⟩,⟨Z1360,Z5210,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z6030,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R (R Z7020 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4286,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1504 29),Z5328,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7286 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,(R (R Z7613 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4568,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,Z5527,Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3763,(R (R Z7728 u55 55) u92 92),Z292⟩,⟨Z1198,(R Z4829 u72 72),Z1198,Z1198⟩,⟨Z1968,Z5719,Z1968,Z1968⟩,⟨(R u56 (R (R Z2863 u24 24) u55 55) 56),(R Z6859 u55 55),(R u56 (R (R Z2863 u24 24) u55 55) 56),(R u56 (R (R Z2863 u24 24) u55 55) 56)⟩⟩,⟨⟨Z530,(R Z4016 u72 72),Z530,Z530⟩,⟨Z1404,Z5232,Z1404,Z1404⟩,⟨(R Z2183 u108 108),Z6092,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3041,(R (R Z7100 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z907,Z4343,Z907,Z907⟩,⟨(R u29 Z1555 29),Z5363,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z6434 u55 55),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3323,(R (R Z7355 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R (R Z7642 u24 24) u64 64) u92 92),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z4702,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1837,Z5569,Z1837,Z1837⟩,⟨Z2652,(R Z6676 u55 55),Z2652,Z2652⟩⟩,⟨⟨(R u39 Z315 39),Z3847,Z7770,(R u39 Z315 39)⟩,⟨(R u93 Z1287 93),(R Z4852 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),Z5780,(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨Z2947,(R Z6931 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z551,Z4190,Z551,Z551⟩,⟨Z1428,Z5258,Z1428,Z1428⟩,⟨Z2233,(R Z6156 u55 55),Z2233,Z2233⟩,⟨Z3079,Z7137,Z3079,Z3079⟩⟩,⟨⟨Z945,Z4402,Z945,Z945⟩,⟨Z1606,Z5410,Z1606,Z1606⟩,⟨(R u49 Z2498 49),(R Z6472 u24 24),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3372,Z7496,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R (R Z7550 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z989,Z4478,Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5455,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3656,(R (R Z7674 u24 24) u55 55),(R u76 Z176 76)⟩,⟨Z1143,(R Z4788 u72 72),Z1143,Z1143⟩,⟨Z1871,Z5622,Z1871,Z1871⟩,⟨Z2734,Z6801,Z2734,Z2734⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3882,(R Z7816 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1342,Z5193,Z1342,Z1342⟩,⟨(R u56 Z2050 56),Z5992,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2985,(R (R Z6994 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4246,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1492 93),Z5300,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3197,(R (R Z7227 u24 24) u92 92),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R Z7582 u92 92),(R u1 Z41 1)⟩,⟨Z1025,Z4528,Z1025,Z1025⟩,⟨Z1759,Z5509,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6596,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3733,(R (R Z7711 u64 64) u92 92),Z247⟩,⟨Z1182,(R Z4811 u72 72),Z1182,Z1182⟩,⟨Z1951,Z5677,Z1951,Z1951⟩,⟨(R Z2783 u120 120),(R (R Z6828 u24 24) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z3996 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1368,Z5215,Z1368,Z1368⟩,⟨Z2133,Z6052,Z2133,Z2133⟩,⟨(R u63 Z3005 63),(R Z7035 u64 64),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z830,Z4306,Z830,Z830⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5335,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6400 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3303,(R Z7320 u24 24),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R Z7622 u64 64),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R (R (R Z6638 u44 44) u55 55) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3774,Z7733,(R (R Z297 u72 72) u78 78)⟩,⟨Z1229,(R Z4835 u72 72),Z1229,Z1229⟩,⟨Z1972,Z5732,Z1972,Z1972⟩,⟨Z2893,(R (R Z6867 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨(R Z536 u12 12),(R Z4028 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1409 u92 92),Z5238,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R Z3048 u127 127),(R Z7110 u24 24),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z922,Z4358,Z922,Z922⟩,⟨(R u29 Z1565 29),Z5375,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z6446 u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3328,(R (R Z7370 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R (R (R Z7653 u24 24) u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),(R Z4769 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,Z5579,Z1845,Z1845⟩,⟨Z2668,Z6704,Z2668,Z2668⟩⟩,⟨⟨Z340,Z3856,(R (R Z7776 u44 44) u108 108),Z340⟩,⟨Z1304,(R Z4857 u72 72),Z1304,Z1304⟩,⟨(R u39 Z2034 39),Z5808,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2959,(R Z6959 u24 24),Z2959,Z2959⟩⟩,⟨⟨Z558,Z4198,Z558,Z558⟩,⟨(R Z1437 u12 12),Z5263,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2238 u108 108),Z6170,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3099 u108 108),Z7150,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z957,Z4422,Z957,Z957⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5424,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6482 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3392,(R (R (R Z7505 u24 24) u44 44) u108 108),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R (R Z7563 u55 55) u64 64),(R u65 Z28 65)⟩,⟨Z997,Z4492,Z997,Z997⟩,⟨Z1729,Z5461,Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3679,(R (R Z7681 u24 24) u64 64),(R Z190 u72 72)⟩,⟨Z1147,(R Z4794 u72 72),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5644,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),Z6809,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R (R Z7821 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1352,Z5197,Z1352,Z1352⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6004 u44 44) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2989,Z7011,Z2989,Z2989⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4258,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1496 93),Z5310,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R Z6290 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3202,(R (R Z7250 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R (R Z7590 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1034,Z4535,Z1034,Z1034⟩,⟨Z1763,Z5516,Z1763,Z1763⟩,⟨Z2575,Z6608,Z2575,Z2575⟩⟩,⟨⟨(R u14 Z258 14),Z3739,(R (R (R Z7715 u44 44) u92 92) u108 108),(R u14 Z258 14)⟩,⟨Z1187,(R Z4817 u72 72),Z1187,Z1187⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6838 u64 64) u92 92),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4005 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨Z2156,Z6068,Z2156,Z2156⟩,⟨(R u63 Z3016 63),(R Z7057 u92 92),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4316,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),Z5341,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R Z6408 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3313 u127 127),(R (R Z7332 u24 24) u92 92),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R Z7632 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4652,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5539,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z302,Z3799,Z7743,Z302⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4840 u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z1976,Z5738,Z1976,Z1976⟩,⟨(R u113 Z2921 113),(R Z6889 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4032 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1414,Z5244,Z1414,Z1414⟩,⟨Z2204,(R Z6124 u24 24),Z2204,Z2204⟩,⟨Z3052,(R Z7116 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z927,Z4374,Z927,Z927⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5384,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u80 Z2476 80),(R Z6456 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3337,(R (R (R Z7379 u44 44) u55 55) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3633,(R Z7661 u24 24),Z139⟩,⟨Z1127,(R Z4773 u72 72),Z1127,Z1127⟩,⟨Z1851,Z5593,Z1851,Z1851⟩,⟨(R Z2675 u120 120),(R Z6720 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3861,(R (R (R Z7781 u44 44) u64 64) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1311,(R Z4866 u72 72),Z1311,Z1311⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5854,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2968,(R (R Z6971 u24 24) u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4210,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1470 29),Z5274,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R Z6192 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R (R Z7154 u44 44) u55 55) u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z968,Z4434,Z968,Z968⟩,⟨(R u80 Z1642 80),Z5432,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2511 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40634 ok40634)
