import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s28914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 6420241635954756255760) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 954873078608461896) (lf 12685058205) (lf 12685058205)) (node (lf 1827027) (lf 1044949474571255888) (lf 1827027) (lf 1827027))) (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880969) (lf 783709904489005080) (lf 15637880969) (lf 15637880969)) (node (lf 118210990497927) (lf 9002947931467330224136) (lf 118210990497927) (lf 118210990497927)) (lf 16443547845)) (node (node (lf 96217938911371) (lf 10940022862) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526737) (lf 954868684588482624) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906611409) (lf 17181098006) (lf 15906611409) (lf 15906611409)) (lf 16443662515)) (node (node (lf 47830433718291) (lf 107214464090164) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669463) (lf 7084369473998944649260) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 130855843250256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195139))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 7379508356586416799760) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 15570526312) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 8781587028970692018232) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490004101) (lf 810737552788455440) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 900803494800850968) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 11812323342) (lf 57729259986953) (lf 57729259986953)) (lf 16577847527)) (node (node (lf 1225023080250851336) (lf 810734798842003486) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12282388627) (lf 7084324430306089467934) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 11812503588) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 134706416615604)) (node (node (lf 100615985488019) (lf 105559559266368) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 7379508373079091216430) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 17181802604) (lf 118211661586583) (lf 118211661586583)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 79171280289808) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197695665) (lf 114358336749576) (lf 141300197695665) (lf 141300197695665)) (node (lf 106994141370981130044981282) (lf 9002983993249698086980) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1206973497100812292) (lf 711652308504789016) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6936768500368374268044) (lf 86871888363550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 7674674275065304383502) (lf 128107132035271) (lf 128107132035271)) (lf 16040943819)) (node (node (lf 10134659219) (lf 86867861594142) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 810734799580200990) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027399313) (lf 13960085584) (lf 14027399313) (lf 14027399313)) (lf 7986913385)) (node (node (lf 48929945346069) (lf 117654187327555) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 95663954706478) (lf 12953526425) (lf 12953526425)) (node (lf 5973401625) (lf 7674737338654227218470) (lf 5973401625) (lf 5973401625)) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 711652309242986520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 1098975075229401096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 9003074076237361938520) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988677) (lf 107212988186654) (lf 11610988677) (lf 11610988677)) (node (lf 97318524477583) (lf 963865988238589998) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 792716007721582612) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943791)) (node (node (lf 99516339658901) (lf 94564442988588) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7896161313535881281566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 114362363281476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 208914994659388)) (node (node (lf 119307280490633) (lf 819740903752515600) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564843) (lf 864791189248278582) (lf 1564843) (lf 1564843)) (node (lf 119311374647448) (lf 936856486444400708) (lf 119311374647448) (lf 119311374647448)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 10551816850382935736334) (lf 774698305979777040) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 963886874932985940) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1107999869354557520) (lf 1663131) (lf 1663131))) (node (node (lf 9740205143287027277828) (lf 3539325) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1044936279761125512) (lf 7822230218754297856024) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8486466154191170060422) (lf 1153051256106614792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449944167)) (node (node (lf 783705509597364358) (lf 116561320050772) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953460909) (lf 954873082634993736) (lf 12953460909) (lf 12953460909)) (node (lf 14832672909) (lf 1062946279149895702) (lf 14832672909) (lf 14832672909)) (lf 1108019665060905138)) (node (node (lf 47832447049751) (lf 100062001127478) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 864785691690139692) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 127557845188696) (lf 48934106488855) (lf 48934106488855)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3490127) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 2097307) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 9076897063737167347768) (lf 1827031) (lf 1827031))) (node (node (lf 13490135177) (lf 864770297789153296) (lf 13490135177) (lf 13490135177)) (node (lf 11068316684945203691532) (lf 7896161310237346398232) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745221) (lf 118756785979406) (lf 57730333745221) (lf 57730333745221)) (lf 16577781927)) (node (node (lf 114908697059465) (lf 864780749256523806) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 7895981169550786134046) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 11812519974) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023543)) (node (node (lf 118208171532423) (lf 954873085252239432) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 810743596881182766) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 17181868148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522833))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199943) (lf 774704908015599640) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151792) (lf 135249057988616) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876163) (lf 8781587036667273412678) (lf 1876163) (lf 1876163))) (node (node (lf 9731940491) (lf 810731500307120152) (lf 9731940491) (lf 9731940491)) (node (lf 8707709974640019669132) (lf 864785696924631084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1153029266276384782) (lf 128106595147913) (lf 128106595147913)) (lf 893035)) (node (node (lf 7748434236364146507923) (lf 810742495423397932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 7084369466302363254814) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151123) (lf 15973351534) (lf 5839151123) (lf 5839151123)) (lf 7986815033)) (node (node (lf 31337759285257) (lf 6420151563962208682000) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 819754093462863924) (lf 499755) (lf 499755)) (node (lf 5973385289) (lf 9076734924254977064998) (lf 5973385289) (lf 5973385289)) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 12416589991) (lf 6420241640352802766872) (lf 12416589991) (lf 12416589991)) (node (lf 15369576645) (lf 7305793433487435923464) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 1153051262549065832) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204107) (lf 95667981148206) (lf 17043571204107) (lf 17043571204107)) (node (lf 96218744414351) (lf 900818891990171700) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 135249863294996) (lf 1925323) (lf 1925323)) (lf 7449944145)) (node (node (lf 117110136316053) (lf 95668451000366) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508519) (lf 6715398563727063498796) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 134153572876356) (lf 134704470319301) (lf 134704470319301)) (lf 17249001695)) (node (node (lf 972878684850667668) (lf 954848892573876240) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 855787295240175770) (lf 900819987475267638) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778333) (lf 1098986073030033476) (lf 778333) (lf 778333)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 6641611572038928285712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 1441947) (lf 4228309023) (lf 4228309023)) (node (lf 794717) (lf 1099008063262589036) (lf 794717) (lf 794717))) (node (node (lf 10268778631) (lf 85771571191824) (lf 10268778631) (lf 10268778631)) (node (lf 3154485291) (lf 7822239225953552613400) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 129751768203276) (lf 48933166964805) (lf 48933166964805)) (lf 7449927719)) (node (node (lf 1187857) (lf 10940022880) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 117658213859406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990906280788394124) (lf 7674674279463350894614) (lf 990906280788394124) (lf 990906280788394124)) (lf 958549)) (node (node (lf 100615582834835) (lf 105558351306816) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 900814489917128748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 135254426697816) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 864770298527350800) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028284) (lf 792710509358055432) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 8560181070686570725444) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 954852740864573456) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 783713207050420254) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852041) (lf 135249460641806) (lf 48933703852041) (lf 48933703852041)) (lf 860261)) (node (node (lf 114910844559497) (lf 89620801503262) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 7084333437505344225310) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523123217) (lf 114360350015526) (lf 44535523123217) (lf 44535523123217)) (lf 7986667575)) (node (node (lf 7895918115861830975622) (lf 117660831105102) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 819750796135940142) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1153022670682914852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 864776900563173400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 581699) (lf 828759097586679816) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1153040265150922822) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 954846689523949592) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 963864888726962220) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 8781587005880947834894) (lf 119310502109321) (lf 119310502109321)) (lf 15906726061)) (node (node (lf 83418980840614172431630340) (lf 864785690951942188) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 7822284265248361283614) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 108863999754296) (lf 16309215443) (lf 16309215443)) (lf 7852466233)) (node (node (lf 10330573028832560988180) (lf 7379382255796850196496) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516123) (lf 864790090944610356) (lf 516123) (lf 516123)) (node (lf 6510288921) (lf 891813893100847160) (lf 6510288921) (lf 6510288921)) (lf 3260711))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 7895981166252251250712) (lf 15637733513) (lf 15637733513)) (node (lf 15369674949) (lf 9002893888271801679880) (lf 15369674949) (lf 15369674949)) (lf 6778560549)) (node (node (lf 43433863553039) (lf 107214464581684) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 98966516269108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906513099) (lf 1153022669609173012) (lf 15906513099) (lf 15906513099)) (lf 1657385143260479568)) (node (node (lf 117110136283269) (lf 864790088998453300) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 7895990184446622285868) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 118760544075846) (lf 119311307415701) (lf 119311307415701)) (lf 16577847487)) (node (node (lf 253979) (lf 6420178585559972954128) (lf 253979) (lf 253979)) (node (lf 532541) (lf 900825485033406528) (lf 532541) (lf 532541)) (node (lf 778323) (lf 972886382975057990) (lf 778323) (lf 778323)) (lf 3424567)))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 999886538786652302) (lf 7822203192758487072784) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 13288128539) (lf 12953575583) (lf 12953575583)) (node (lf 1810589) (lf 7674737348549831868472) (lf 1810589) (lf 1810589))) (node (node (lf 9731907717) (lf 774708755769425936) (lf 9731907717) (lf 9731907717)) (node (lf 11745452171) (lf 7896071238244798824472) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 891809492638416908) (lf 57729796874311) (lf 57729796874311)) (lf 16040927463)) (node (node (lf 44531361882121) (lf 774706001822973982) (lf 44531361882121) (lf 44531361882121)) (node (lf 7717969971) (lf 117658213941334) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472298741900) (lf 9076734915458884042774) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 7852433461)) (node (node (lf 118208171548823) (lf 963875879145463872) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 954857685445673004) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 17181769832) (lf 122610110881943) (lf 122610110881943)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 7822320286348798918672) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744817) (lf 11812274184) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 8781587035567761784900) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 79171280199696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 900806797362266142) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 882802293517877262) (lf 114912455614661) (lf 114912455614661)) (lf 128108541542600)) (node (node (lf 936845489248256136) (lf 954870333990141982) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337380) (lf 7895990176750040891422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 17181229094) (lf 6510223433) (lf 6510223433)) (lf 16577781975)) (node (node (lf 7896026205551422750854) (lf 963886874261880899) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 7896071250339426730030) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603545) (lf 891809494383247398) (lf 48934106603545) (lf 48934106603545)) (lf 3408159))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 11745419399) (lf 6346391613663047041048) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 972874285662797832) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 9003074071839315427408) (lf 1925283) (lf 1925283))) (node (node (lf 10537279629) (lf 83569326710808) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594852366) (lf 864786796436258862) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035209) (lf 1153051256509267982) (lf 128107132035209) (lf 128107132035209)) (lf 7449960527)) (node (node (lf 99516339626131) (lf 954870334929666092) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 900806793335734302) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 134152767569976) (lf 1744981) (lf 1744981)) (lf 1693418338057388088)) (node (node (lf 119307280507029) (lf 711654512695427088) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548467) (lf 963869282075787316) (lf 1548467) (lf 1548467)) (node (lf 119311441666201) (lf 1071957878195994680) (lf 119311441666201) (lf 119311441666201)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 7084333434206809341976) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 9002902895471056437256) (lf 47834058006599) (lf 47834058006599)) (lf 15638241445)) (node (node (lf 96216999387275) (lf 105564056289344) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 963870386285101110) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906463885) (lf 101165136543766) (lf 15906463885) (lf 15906463885)) (lf 1990771)) (node (node (lf 7822230218758660702340) (lf 954862082686738484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 810742496161595436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 135253218738246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753462083774)) (node (node (lf 1269907) (lf 7379409277394614468624) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 7896161332227578953792) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 1098987172541661254) (lf 1827037) (lf 1827037)) (lf 3473723))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 6641602564839673528336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 963880277863219272) (lf 12684992669) (lf 12684992669)) (node (lf 1827019) (lf 1062963873080770640) (lf 1827019) (lf 1827019))) (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 6715425574329711493144) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575462789314) (lf 9076734907762302648328) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16443547813)) (node (node (lf 96217938911367) (lf 10469621827) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460911) (lf 963875883843240000) (lf 12953460911) (lf 12953460911)) (node (lf 14832771213) (lf 828759098526203926) (lf 14832771213) (lf 14832771213)) (lf 16577880275)) (node (node (lf 30238650343447) (lf 878307492667850806) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834291348) (lf 134154378182736) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3219847))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 810727102998806544) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 15838961772) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 9002947957855609290808) (lf 6376054863) (lf 6376054863))) (node (node (lf 10268844169) (lf 810727102260609040) (lf 10268844169) (lf 10268844169)) (node (lf 59926403964965) (lf 954846689524039704) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852101) (lf 101164599672846) (lf 48933703852101) (lf 48933703852101)) (lf 16040911047)) (node (node (lf 79724190736521) (lf 878300893987373086) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 7379472335485979164702) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 114360215797796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 134706416484532)) (node (node (lf 118208171532435) (lf 107215269396544) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 810743595673223214) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 135255903092846) (lf 135804653068487) (lf 135804653068487)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 954842292282884112) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 127552476479496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 1153055658179723332) (lf 1892581) (lf 1892581))) (node (node (lf 1206988890263601156) (lf 878288798956634136) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8707709976289488486564) (lf 783720903631814700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 7969822180245194080270) (lf 114912455614601) (lf 114912455614601)) (lf 16040943787)) (node (node (lf 12013707411) (lf 107212987695134) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7822230222052832739358) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027391120) (lf 14496956504) (lf 14027391120) (lf 14027391120)) (lf 7986913369)) (node (node (lf 31337759301641) (lf 702645114417381392) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 954858784957300782) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332425) (lf 7969930279830390702118) (lf 53332287332425) (lf 53332287332425)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 11879637157) (lf 7822131139562495524888) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115941660810297348) (lf 1107982274484158472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1153051261475323992) (lf 1876069) (lf 1876069))) (node (node (lf 11611119757) (lf 94568940011564) (lf 11611119757) (lf 11611119757)) (node (lf 131403519221927) (lf 95667981385774) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443753096) (lf 101165002326036) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911023)) (node (node (lf 117108525703317) (lf 107213927219244) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 954849988864278558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 118760409858116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 208914457788476)) (node (node (lf 119309428007061) (lf 864776900026302480) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466539) (lf 7822284278442500816950) (lf 1466539) (lf 1466539)) (node (lf 977398781112287384) (lf 972885283463430212) (lf 977398781112287384) (lf 977398781112287384)) (lf 3506479)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 10551960965571011592206) (lf 7822194185559232315408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 10403037198) (lf 4362592303) (lf 4362592303)) (node (lf 999920077649821850) (lf 140751448440912) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936280432230536) (lf 7896017195049270280216) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1035945575395639430) (lf 1153055654153191432) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047274567)) (node (node (lf 783713206245908618) (lf 117658684194902) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879686289) (lf 963880281889751112) (lf 11879686289) (lf 11879686289)) (node (lf 15906414733) (lf 1107982275423682582) (lf 15906414733) (lf 15906414733)) (lf 2007157)) (node (node (lf 84022336846697872777953286) (lf 107214598307894) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 7822284272944942678060) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 129756868477016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 819734302253563920) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 107763951951940) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 1153055657374416952) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379382255801213173892) (lf 878307490117713936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865973856059428) (lf 954846690329395224) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 127552879132686) (lf 48933166948361) (lf 48933166948361)) (lf 15503777959)) (node (node (lf 114910844559503) (lf 864777994370547742) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638579237) (lf 774706003769131038) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 101166210285606) (lf 1712209) (lf 1712209)) (lf 7986896951)) (node (node (lf 118209782210711) (lf 963880284506996808) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 7084369475098456277038) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 17181884534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391763))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 783712107270357016) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231119024) (lf 17180983304) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 9002947965552190685254) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 819738699561877528) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 900814493943660588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013061) (lf 7674737325460087685134) (lf 119311039013061) (lf 119311039013061)) (lf 7315742765)) (node (node (lf 1220629) (lf 878300894926897196) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 7822239229252087496734) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 16376004724) (lf 14430150867) (lf 14430150867)) (lf 7986683961)) (node (node (lf 48929945329673) (lf 6641512492847125954576) (lf 48929945329673) (lf 48929945329673)) (node (lf 499739) (lf 819754094670823476) (lf 499739) (lf 499739)) (node (lf 5973385241) (lf 1153051258119880742) (lf 5973385241) (lf 5973385241)) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 11879637129) (lf 6641602569237720039448) (lf 11879637129) (lf 11879637129)) (node (lf 13490495621) (lf 7674728314962298044424) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 1153055660595642472) (lf 7315693605) (lf 7315693605))) (node (node (lf 17043571204103) (lf 107214061928494) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384971431) (lf 98966516121652) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 17181081620) (lf 1663115) (lf 1663115)) (lf 7315726417)) (node (node (lf 99516339626117) (lf 95663954444323) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 7084333445201925619756) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 135253084520516) (lf 117112149942421) (lf 117112149942421)) (lf 17248936159)) (node (node (lf 7969822186296669536392) (lf 963856091828633616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548349) (lf 100062001217590) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 1107993272284790852) (lf 761939) (lf 761939)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 105014031999119) (lf 6715398548333900709904) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 12348489755) (lf 4228243487) (lf 4228243487)) (node (lf 761941) (lf 140753327489132) (lf 761941) (lf 761941))) (node (node (lf 110511187370119) (lf 734173610343907344) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 819738701508034584) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 135249326424076) (lf 57729259987013) (lf 57729259987013)) (lf 7986798663)) (node (node (lf 9346855575561) (lf 10469769283) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 10469769294) (lf 1466419) (lf 1466419)) (node (lf 1062963874826322060) (lf 7674728322658879438870) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 958517)) (node (node (lf 118207768879251) (lf 107215269249088) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 954857684640317484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 17181638744) (lf 119311441748167) (lf 119311441748167)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 7822284257551779889168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 175926223028280) (lf 792711608869699592) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 9002902928456405270596) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 954842291477438480) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577771) (lf 810734804814692382) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 17181032462) (lf 57729796874249) (lf 57729796874249)) (lf 860233)) (node (node (lf 792713258540826760) (lf 86866653634590) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638464533) (lf 7379481342685233922078) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223439) (lf 118758396592166) (lf 6510223439) (lf 6510223439)) (lf 13798700558169410289718)) (node (node (lf 7896026205551489900690) (lf 10939531342) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 7379562416274619760686) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 1153051257985663012) (lf 1777753) (lf 1777753)) (lf 3424537))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 85772108152856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 882802293115224072) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 8560262142076933308496) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 954870333587488792) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142112669538808283150) (lf 94568469757996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 1153035863346249742) (lf 128106595131529) (lf 128106595131529)) (lf 15906676909)) (node (node (lf 86321931657363) (lf 878307491996762156) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 7896071241543333707806) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 114361557975096) (lf 14430134419) (lf 14430134419)) (lf 7047159865)) (node (node (lf 10330573028832560988168) (lf 684626313432203280) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417835) (lf 900818886755680308) (lf 417835) (lf 417835)) (node (lf 5973286937) (lf 936849889374634040) (lf 5973286937) (lf 5973286937)) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 12416589989) (lf 774702705234247704) (lf 12416589989) (lf 12416589989)) (node (lf 14295801989) (lf 7674737322161552801800) (lf 14295801989) (lf 14295801989)) (lf 15906709733)) (node (node (lf 25840603750411) (lf 100066498150454) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715651750) (lf 864791194482769974) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415693) (lf 9002983966861419020308) (lf 14027415693) (lf 14027415693)) (lf 202317522370640)) (node (node (lf 6641530511650192507012) (lf 878307492533633076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 783720899605282860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 127556637229126) (lf 134704738771093) (lf 134704738771093)) (lf 140753999085790)) (node (node (lf 221203) (lf 6641539514444890226704) (lf 221203) (lf 221203)) (node (lf 4094074925) (lf 954868679756595264) (lf 4094074925) (lf 4094074925)) (node (lf 778267) (lf 1044943977013116998) (lf 778267) (lf 778267)) (lf 3522871)))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 999903581552459926) (lf 783705506442493968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581247) (lf 13959913552) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 9076689898154307928120) (lf 1826911) (lf 1826911))) (node (node (lf 110510650499205) (lf 878296495001272336) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772016811) (lf 864774697781821464) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 82472901722126) (lf 44535120453641) (lf 44535120453641)) (lf 16577798375)) (node (node (lf 1224988445433233416) (lf 878296495940796446) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282405043) (lf 6420241643651337650206) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806791) (lf 9076770944255903072278) (lf 61028331806791) (lf 61028331806791)) (lf 134706483601589)) (node (node (lf 100615582834823) (lf 963877535526600768) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 963864884700430380) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 130857722298476) (lf 135804250415303) (lf 135804250415303)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 900799096754339856) (lf 15369347237) (lf 15369347237)) (node (lf 106115557171377) (lf 101164197019656) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401323098192) (lf 9002947964452679057476) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 107212048171024) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 86871888216094) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125765) (lf 936845489046421518) (lf 119310502125765) (lf 119310502125765)) (lf 7449976939)) (node (node (lf 936845489248239752) (lf 963857187447791646) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93091568025198314593337364) (lf 783713203023888414) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 12349472824) (lf 53331750363153) (lf 53331750363153)) (lf 16577781943)) (node (node (lf 1253401) (lf 963886881576763476) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 864786792409727022) (lf 12953526453) (lf 12953526453)) (node (lf 6510288983) (lf 936845490657034278) (lf 6510288983) (lf 6510288983)) (lf 3440927))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 6420178589958019465240) (lf 15503581351) (lf 15503581351)) (node (lf 1663171) (lf 1044931879700856840) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 9076870055333542608976) (lf 1990851) (lf 1990851))) (node (node (lf 11611021453) (lf 107212585041944) (lf 11611021453) (lf 11611021453)) (node (lf 11142328850567594819598) (lf 900815593455288366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769540) (lf 1153052356020912142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960495)) (node (node (lf 117108525670547) (lf 963877534184423468) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 954849988058923038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 135252279214136) (lf 48933972254741) (lf 48933972254741)) (lf 1693417238545760312)) (node (node (lf 101715094462601) (lf 774704907478728720) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 98962489589812) (lf 1548459) (lf 1548459)) (node (lf 119311307448473) (lf 1098979475960266808) (lf 119311307448473) (lf 119311307448473)) (lf 3457325))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416589961) (lf 783709903281045528) (lf 12416589961) (lf 12416589961)) (node (lf 98531217785703672605851654) (lf 7969930263337716285448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443613413)) (node (node (lf 87420906365063) (lf 105563585798208) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 100066027896886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832771269) (lf 108861718052886) (lf 14832771269) (lf 14832771269)) (lf 7986913395)) (node (node (lf 7822230220957683957892) (lf 954870335466537012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 7822230229749414133804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 17181491270) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 135255903944894)) (node (node (lf 1269899) (lf 711647911196475408) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 954868680561950784) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1107994371796418630) (lf 1810643) (lf 1810643)) (lf 3506491))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 8117414155484147122316) (lf 6715389541134645952528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 116554675683406) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1728715) (lf 1071971072335528016) (lf 1728715) (lf 1728715))) (node (node (lf 9740205143286557491204) (lf 3473789) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432230564) (lf 7084360455804573614104) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 963880284776317062) (lf 8560262102494514708488) (lf 963880284776317062) (lf 963880284776317062)) (lf 15369543845)) (node (node (lf 6420178585566483398790) (lf 13087506510) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 105563586035776) (lf 11879702673) (lf 11879702673)) (node (lf 15906513037) (lf 936845489583292438) (lf 15906513037) (lf 15906513037)) (lf 16577880243)) (node (node (lf 47830836387863) (lf 100060793167926) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 7896026213243641315372) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 135253889826896) (lf 1761367) (lf 1761367)) (lf 3293443))) (node (node (node (lf 872488965) (lf 3440975) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 7822230214356251344912) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 16509747227) (lf 1564847) (lf 1564847)) (node (lf 6376054815) (lf 9076734934150581715000) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187435657) (lf 819744752043212816) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 963853888912998424) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 108861181181966) (lf 57729796874309) (lf 57729796874309)) (lf 16040911015)) (node (node (lf 97316511015053) (lf 819741998096760862) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308920467) (lf 774706002561171486) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465358) (lf 135250937036836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1103514964915290292)) (node (node (lf 118209782145171) (lf 109956397858883) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655833) (lf 7822230230848925761582) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 17181818990) (lf 135804116066455) (lf 135804116066455)) (lf 3457297))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 963849491537641488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 129751499767816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925349) (lf 7969930297422576746566) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720907) (lf 774708756306296856) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707655931444491223180) (lf 810742501396086828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 1153022669206519822) (lf 128107668906183) (lf 128107668906183)) (lf 1071986469458493610)) (node (node (lf 12013723795) (lf 783720904101576748) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 7896017198347805163550) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 15570698344) (lf 1728595) (lf 1728595)) (lf 7986913337)) (node (node (lf 48929945346057) (lf 5829855753602429288464) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 963865984212058158) (lf 516157) (lf 516157)) (node (lf 6510288981) (lf 8707800042780114944038) (lf 6510288981) (lf 6510288981)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 12416508069) (lf 7895918115857467949080) (lf 12416508069) (lf 12416508069)) (node (lf 11953940565910645915652) (lf 140749300629512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 1153052360986968152) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 94568469520428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458762415) (lf 819754098697355316) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663051) (lf 118757188632596) (lf 1663051) (lf 1663051)) (lf 131407344877742)) (node (node (lf 99516071190661) (lf 819750800632234030) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 963857188119035934) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 127556503011396) (lf 119311307530437) (lf 119311307530437)) (lf 1711431637323710524)) (node (node (lf 828746454143238280) (lf 900805697045331984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 7896071254737473241142) (lf 1466523) (lf 1466523)) (node (lf 119311374549144) (lf 1062957276011003972) (lf 119311374549144) (lf 119311374549144)) (lf 3522863)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399830) (lf 7895981161854204739600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9932333076) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 1044953872617767000) (lf 1810525) (lf 1810525))) (node (node (lf 9731907719) (lf 734170311808974864) (lf 9731907719) (lf 9731907719)) (node (lf 1044936280432214152) (lf 810731502253277208) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1646665) (lf 11812306956) (lf 1646665) (lf 1646665)) (lf 7047274535)) (node (node (lf 783713206245908614) (lf 117660831678550) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751766673) (lf 109961632546888) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906611341) (lf 140749300744214) (lf 15906611341) (lf 15906611341)) (lf 958579)) (node (node (lf 84023517546404981246148614) (lf 900827140743299136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 7896071249239915102252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 130856380121176) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 7822239221555506102288) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 17181311131) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 7674737355146901635140) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 79170072240144) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 963853889584152600) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 130851414065166) (lf 57729259970569) (lf 57729259970569)) (lf 1908841)) (node (node (lf 114908697043081) (lf 878307491057238046) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864371) (lf 6641611579735509680158) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 107763280150566) (lf 53331750412361) (lf 53331750412361)) (lf 7986798679)) (node (node (lf 118209782145159) (lf 109957605818435) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543129) (lf 7379517380278345973806) (lf 4362543129) (lf 4362543129)) (node (lf 9076770979996205891734) (lf 891809494249029668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 810733705034629144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620096901296) (lf 792724803009429512) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925351) (lf 9076734941847163109446) (lf 1925351) (lf 1925351))) (node (node (lf 10537246859) (lf 900803493190197272) (lf 10537246859) (lf 10537246859)) (node (lf 1433647) (lf 94568469610540) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 7969885230639977381902) (lf 128107132035269) (lf 128107132035269)) (lf 893029)) (node (node (lf 29138736029715) (lf 819749701120606252) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973625493) (lf 819742000042917918) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 16510222454) (lf 16309199059) (lf 16309199059)) (lf 7852597337)) (node (node (lf 48932092846101) (lf 6715299469142098378768) (lf 48932092846101) (lf 48932092846101)) (node (lf 516147) (lf 864790089736650804) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 1153055656166457382) (lf 6510288969) (lf 6510288969)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3277175) (lf 11208351879) (lf 11208351879)) (node (lf 15637815463) (lf 7084324427007554584600) (lf 15637815463) (lf 15637815463)) (node (lf 125908377215173) (lf 7969876220142187741192) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1153055660864077932) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603766799) (lf 98966986522676) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 954862087518715956) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 828759098391986196) (lf 15772246155) (lf 15772246155)) (lf 1657385143260479568)) (node (node (lf 117108525670533) (lf 95668451147822) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 7379481350381815316524) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007239381) (lf 17181474884) (lf 134705007239381) (lf 134705007239381)) (lf 17248936127)) (node (node (lf 972878684850667656) (lf 85771571429392) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575925) (lf 954863183003811894) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 140750643134532) (lf 761931) (lf 761931)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 122606218043535) (lf 7084333429808762830864) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 12349300792) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 140753864360052) (lf 1810645) (lf 1810645))) (node (node (lf 13490004103) (lf 711647910458277904) (lf 13490004103) (lf 13490004103)) (node (lf 11611234443) (lf 864774696573861912) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 17181016076) (lf 40136939708425) (lf 40136939708425)) (lf 7986798631)) (node (node (lf 44531361898509) (lf 13087506528) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 963886878959517780) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472298791052) (lf 7674737329858134196246) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 7852564533)) (node (node (lf 87421443301511) (lf 954868679756505152) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 94564443078700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 134155988795496) (lf 119311441748119) (lf 119311441748119)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 864770299735310352) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223011896) (lf 1152999579059339272) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348696) (lf 7969930296323065118788) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 963849490866397200) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 819742004069449758) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745161) (lf 1153011674090078222) (lf 57730333745161) (lf 57730333745161)) (lf 15638257865)) (node (node (lf 936828446616682632) (lf 107212987547678) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 783713201815928862) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412305) (lf 127554489745446) (lf 53331750412305) (lf 53331750412305)) (lf 16577880279)) (node (node (lf 7896026202252887867526) (lf 6443089987) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 864786791201767470) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 1153055656032239652) (lf 53332287348821) (lf 53332287348821)) (lf 3490073))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 963856092365504536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 891809492369981448) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 8781623070961850581072) (lf 1990891) (lf 1990891))) (node (node (lf 9731940485) (lf 963853888912908312) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594852390) (lf 810743600907714606) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668971721) (lf 1153040261392826382) (lf 128107668971721) (lf 128107668971721)) (lf 130307833233580)) (node (node (lf 99516071190675) (lf 94568939372588) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 864777996316704798) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309182611) (lf 118759604551736) (lf 16309182611) (lf 16309182611)) (lf 1693418338862825560)) (node (node (lf 84122774184073) (lf 7822104113566684741648) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 900818887963639860) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441764553) (lf 972878686393663544) (lf 119311441764553) (lf 119311441764553)) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 11879620745) (lf 6641611576436974796824) (lf 11879620745) (lf 11879620745)) (node (lf 8412670170696942895236) (lf 7969885227341442498568) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443580645)) (node (node (lf 43433863667727) (lf 100066027659318) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 100066027749430) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906463941) (lf 91269531746326) (lf 15906463941) (lf 15906463941)) (lf 202317522337872)) (node (node (lf 7822122132367603810436) (lf 900827139937992756) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 6715425585324827770924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 129755660517446) (lf 121510330671253) (lf 121510330671253)) (lf 140753999085758)) (node (node (lf 1286299) (lf 6715326490739862650896) (lf 1286299) (lf 1286299)) (node (lf 499765) (lf 963875879145553984) (lf 499765) (lf 499765)) (node (lf 680011) (lf 1062958375522631750) (lf 680011) (lf 680011)) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 999903581552459918) (lf 6715425569931664982032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 14496235547) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 7969930289725995352120) (lf 6510338135) (lf 6510338135))) (node (node (lf 10268778629) (lf 783715955024183312) (lf 10268778629) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 7822320290746845429784) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 7674521152677973508110) (lf 57730333745223) (lf 57730333745223)) (lf 15638257863)) (node (node (lf 10035389073414974177288) (lf 783715955963707422) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12148170899) (lf 6641602572536254922782) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 1153040261929697302) (lf 44535523106831) (lf 44535523106831)) (lf 134705544077493)) (node (node (lf 118207768879239) (lf 105559559241763) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 6715425586424339398702) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 134156257230956) (lf 119311441649815) (lf 119311441649815)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 954842291477528592) (lf 12148056197) (lf 12148056197)) (node (lf 141300197728441) (lf 107761266884616) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 9076734940747651481668) (lf 843877) (lf 843877))) (node (node (lf 24740152582155) (lf 89620667891736) (lf 24740152582155) (lf 24740152582155)) (node (lf 130304812884133) (lf 954849992890810398) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 972874286065451022) (lf 128106595147973) (lf 128106595147973)) (lf 13355938164705535279146)) (node (node (lf 1543675923) (lf 963877533244899358) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 6715425577628246376478) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 13154779204) (lf 5436416017) (lf 5436416017)) (lf 16577650871)) (node (node (lf 13745439023113) (lf 116554675683395) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 900815589428756526) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348761) (lf 7674674288259443916838) (lf 53332287348761) (lf 53332287348761)) (lf 3473695))) (node (node (node (lf 2617434119) (lf 3391851) (lf 2617434119) (lf 2617434119)) (node (lf 12282290311) (lf 6641539518842936737816) (lf 12282290311) (lf 12282290311)) (node (lf 1728707) (lf 1062946278210371592) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1153052360450097232) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 89620802142238) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524510351) (lf 95667981238318) (lf 97318524510351) (lf 97318524510351)) (node (lf 7969930299079227113608) (lf 1153055654555844622) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449927727)) (node (node (lf 117110136283283) (lf 94564442800163) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 963857187447881758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 17181376568) (lf 64327135043605) (lf 64327135043605)) (lf 208914994790492)) (node (node (lf 119307280507017) (lf 783712106733486096) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548443) (lf 954862083492184116) (lf 1548443) (lf 1548443)) (node (lf 119311374647496) (lf 140749837828152) (lf 119311374647496) (lf 119311374647496)) (lf 3359023))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637881009) (lf 7822203197156533583896) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821732469624815622) (lf 8707800026287440527368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676933)) (node (node (lf 96216999387271) (lf 107215269888064) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 900825489059938368) (lf 11879702701) (lf 11879702701)) (node (lf 15906513093) (lf 118757322850326) (lf 15906513093) (lf 15906513093)) (lf 16577896691)) (node (node (lf 7822230220957885309060) (lf 963869282075697204) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 7896017206044386557996) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 118761215164496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105536)) (node (node (lf 846763051944411276) (lf 7822131135164449013776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 963875879816708160) (lf 12953559197) (lf 12953559197)) (node (lf 1810635) (lf 140750777352262) (lf 1810635) (lf 1810635)) (lf 3522875))))) (node (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 7084324422609508073488) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 117654187327566) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1098992670099800144) (lf 1728667) (lf 1728667))) (node (node (lf 9740205143287027277830) (lf 3506557) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044931881714614408) (lf 810731501045317656) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1035937878814244998) (lf 1153040260990173192) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9003074085041038983332)) (node (node (lf 711647915559436422) (lf 116559172567124) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783057) (lf 109961632399432) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906611397) (lf 972874286602321942) (lf 15906611397) (lf 15906611397)) (lf 16309182643)) (node (node (lf 47832447000599) (lf 954863182198366262) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 819749696624312364) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 17181573200) (lf 65426915254343) (lf 65426915254343)) (lf 3326211))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 810727104206766096) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 16510050422) (lf 1564831) (lf 1564831)) (node (lf 6375989279) (lf 1153040264211398712) (lf 6375989279) (lf 6375989279))) (node (node (lf 13490069641) (lf 864780748316999696) (lf 13490069641) (lf 13490069641)) (node (lf 59926403915789) (lf 83569326800920) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 114358739402766) (lf 44535120437257) (lf 44535120437257)) (lf 16577781959)) (node (node (lf 97316511015049) (lf 878301993499017246) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 7822194193255813709854) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 17181212708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 134705476960436)) (node (node (lf 100615985488007) (lf 109964249645128) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 7896017207143898185774) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571270) (lf 135256305746036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490065))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 711654513232298008) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 134149546344456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 8707800060372300988486) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 878296495538143256) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 819749700650844204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 7674728318260832927758) (lf 119310502125705) (lf 119310502125705)) (lf 1941613)) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 810734800788160542) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 15839133804) (lf 5839167571) (lf 5839167571)) (lf 7986815065)) (node (node (lf 48932092846103) (lf 6346364587667236257808) (lf 48932092846103) (lf 48932092846103)) (node (lf 499763) (lf 7084369478396991160372) (lf 499763) (lf 499763)) (node (lf 53332287332377) (lf 9002947947960004640806) (lf 53332287332377) (lf 53332287332377)) (lf 3260709))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 11208532105) (lf 711652310450946072) (lf 11208532105) (lf 11208532105)) (node (lf 14295834821) (lf 7674674271766769500168) (lf 14295834821) (lf 14295834821)) (node (lf 7047258149) (lf 1153055659521900632) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 107213927710764) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 864790094971142196) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302214667) (lf 134150351650836) (lf 5302214667) (lf 5302214667)) (lf 7449976937)) (node (node (lf 117108257235077) (lf 864786796906020910) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772698647) (lf 6641611587432091074604) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771155) (lf 129755526299716) (lf 134704738771155) (lf 134704738771155)) (lf 17249001711)) (node (node (lf 972861642219094152) (lf 85771571281936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1400987) (lf 864791190456238134) (lf 1400987) (lf 1400987)) (node (lf 119311240331416) (lf 1071964475265761348) (lf 119311240331416) (lf 119311240331416)) (lf 3375413)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 774698307187736592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 10403102742) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1071986465498316908) (lf 6510321749) (lf 6510321749))) (node (node (lf 110510650499207) (lf 89620667826192) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 118756651761676) (lf 44535120453701) (lf 44535120453701)) (lf 7449927751)) (node (node (lf 783713206178758790) (lf 10469769251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953460881) (lf 116558702215246) (lf 12953460881) (lf 12953460881)) (node (lf 1062970472298791108) (lf 7231952421693516349462) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 7852679221)) (node (node (lf 87421443301523) (lf 105564055650368) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 864785692898099244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 134154915053656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 819734303461523472) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047702584) (lf 140751985139800) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332555800657) (lf 7969885260326791331908) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9597722763) (lf 107212048023568) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 774706007795662878) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333810761) (lf 134149948997646) (lf 57730333810761) (lf 57730333810761)) (lf 860263)) (node (node (lf 114910844559501) (lf 900827138461597726) (lf 114910844559501) (lf 114910844559501)) (node (lf 29140480991253) (lf 6715398556030482104350) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 108862791794726) (lf 5436465225) (lf 5436465225)) (lf 7986798647)) (node (node (lf 6715326495144419672198) (lf 116553870327875) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 7822239238048180518958) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 140749300858916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109418018) (lf 819740904289386520) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 565315) (lf 7674593206973476683784) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8560262136579375169606) (lf 1990887) (lf 1990887))) (node (node (lf 11610988683) (lf 83568118751256) (lf 11610988683) (lf 11610988683)) (node (lf 25841409253391) (lf 954857689472204844) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 8707800029585975410702) (lf 128107668906181) (lf 128107668906181)) (lf 892973)) (node (node (lf 46732801155093) (lf 864785697394393132) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 864777995108745246) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 2097328) (lf 14295916691) (lf 14295916691)) (lf 7852597305)) (node (node (lf 48932092846089) (lf 7084234350616960499728) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 7896071253637961613364) (lf 516139) (lf 516139)) (node (lf 53332287234073) (lf 882806693846089784) (lf 53332287234073) (lf 53332287234073)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 15637880999) (lf 7822194189957278826520) (lf 15637880999) (lf 15637880999)) (node (lf 117111478853765) (lf 8560172030501967134728) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1153055660998295662) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 98966516031540) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384938639) (lf 963869286773473332) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415749) (lf 972874286468104212) (lf 14027415749) (lf 14027415749)) (lf 202317522370664)) (node (node (lf 117110136348821) (lf 819754092724666420) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258023) (lf 7822203208151649861676) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 114362497499206) (lf 134704738771141) (lf 134704738771141)) (lf 16577847519)) (node (node (lf 972878684850651272) (lf 6346391609265000529936) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575917) (lf 963870382258569270) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 936857585956028486) (lf 761883) (lf 761883)) (lf 3408183)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 783705505234534416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 13153894427) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 7674728341350577111096) (lf 14832803997) (lf 14832803997))) (node (node (lf 84122371432581) (lf 878288798419763216) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 7822284261949826400280) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 882802293383659532) (lf 48933703852103) (lf 48933703852103)) (lf 6912794663)) (node (node (lf 44531361898505) (lf 774708756708950046) (lf 44531361898505) (lf 44531361898505)) (node (lf 3557187603) (lf 116558702313556) (lf 3557187603) (lf 3557187603)) (node (lf 1062970471896088716) (lf 7969930271034297679894) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 7852433461)) (node (node (lf 100615985504407) (lf 954870336271843392) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 7896161321232462676012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 135255500439656) (lf 122610110881991) (lf 122610110881991)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 900799095546380304) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744825) (lf 7674521149379438624776) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348688) (lf 8707800059272789360708) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 864778000343236638) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877828) (lf 1153012773601722382) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638241481)) (node (node (lf 936845489248256140) (lf 954849988058832926) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64324987297813) (lf 7822203200455068467230) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 135251071254566) (lf 5436465169) (lf 5436465169)) (lf 16577880247)) (node (node (lf 7896026205551489900678) (lf 13087014990) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 7822284274044454305838) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401685) (lf 882802295128490022) (lf 5973401685) (lf 5973401685)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 12282355879) (lf 85772108300312) (lf 12282355879) (lf 12282355879)) (node (lf 1614019) (lf 936845488643768328) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 9002983999846767853648) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 963877532842246168) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328842320922066958) (lf 819750800162471982) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311039013001) (lf 1153049057485979662) (lf 119311039013001) (lf 119311039013001)) (lf 1957999)) (node (node (lf 117108257235091) (lf 107213927071788) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 900806792127774750) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929188018558074372242) (lf 129754720993336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1693418338862694456)) (node (node (lf 101715094462613) (lf 684626314640162832) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 954862082686828596) (lf 1564861) (lf 1564861)) (node (lf 119311441764505) (lf 1062950678941237304) (lf 119311441764505) (lf 119311441764505)) (lf 3375405))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637815461) (lf 6715398552731947221016) (lf 15637815461) (lf 15637815461)) (node (lf 1630279) (lf 8560181037701221892104) (lf 1630279) (lf 1630279)) (lf 15638241477)) (node (node (lf 87420906365067) (lf 107214598799414) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 954863187030343734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624713357) (lf 11812388886) (lf 13624713357) (lf 13624713357)) (lf 202317388120144)) (node (node (lf 7822230220957885309074) (lf 98961281540148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 7084360466799689891884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 134153707094086) (lf 134704470204565) (lf 134704470204565)) (lf 140753998954686)) (node (node (lf 1302683) (lf 7084261372214724771856) (lf 1302683) (lf 1302683)) (node (lf 499757) (lf 105559559356480) (lf 499757) (lf 499757)) (node (lf 12765570287955020955674) (lf 1071965574777389126) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 8191210140077751713934) (lf 7084360451406527102992) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 14496784472) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 8707800052675719594040) (lf 6510338127) (lf 6510338127))) (node (node (lf 110511187370117) (lf 878297594512916496) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 7896107267041817853976) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 91268994875406) (lf 48933166964745) (lf 48933166964745)) (lf 15638257831)) (node (node (lf 1225023080250851340) (lf 878297595452440606) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16308936883) (lf 6715389548831227346974) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 1153052356557783062) (lf 61028197523471) (lf 61028197523471)) (lf 134706416615636)) (node (node (lf 118209782161559) (lf 105564055797824) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 7084360467899201519662) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 135255768875116) (lf 135804250415255) (lf 135804250415255)) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 963849490866487312) (lf 15369412773) (lf 15369412773)) (node (lf 141300197728433) (lf 108860778528776) (lf 141300197728433) (lf 141300197728433)) (node (lf 843843) (lf 8560262135479863541828) (lf 843843) (lf 843843))) (node (node (lf 24740152582149) (lf 107212853936152) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304812884109) (lf 963857192145567774) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311039013063) (lf 140749300678670) (lf 119311039013063) (lf 119311039013063)) (lf 16040960235)) (node (node (lf 82814444134824463330082835) (lf 89620801650718) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 7084360459103108497438) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 13288996934) (lf 6510223377) (lf 6510223377)) (lf 1112522164304265398)) (node (node (lf 31337759301653) (lf 116561319559252) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 954858784151945262) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 7674728331454972461094) (lf 5973401673) (lf 5973401673)) (lf 3490079))) (node (node (node (lf 4764917767) (lf 3457387) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 7084261376612771282968) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868501719538221060) (lf 1071953477465128968) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1597603) (lf 1153055658985029712) (lf 1597603) (lf 1597603))) (node (node (lf 10537246853) (lf 86871888125982) (lf 10537246853) (lf 10537246853)) (node (lf 131403519221931) (lf 954858788983832622) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560226109437932765320) (lf 1153056754067488782) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449731119)) (node (node (lf 86321931657349) (lf 94568939520044) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 86867861684254) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 108864805060676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 208914994790460)) (node (node (lf 119309428007063) (lf 810733704497758224) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564851) (lf 963869282746941492) (lf 1564851) (lf 1564851)) (node (lf 977398781112287384) (lf 891820490170613828) (lf 977398781112287384) (lf 977398781112287384)) (lf 3408175))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815433) (lf 7895990173451506008088) (lf 15637815433) (lf 15637815433)) (node (lf 127008023060679) (lf 8781587002582412951560) (lf 127008023060679) (lf 127008023060679)) (lf 15906676901)) (node (node (lf 96217938927759) (lf 109964250284104) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783085) (lf 105563585888320) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027366541) (lf 135249997512726) (lf 14027366541) (lf 14027366541)) (lf 16443662547)) (node (node (lf 1237015) (lf 98962489499700) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 810742497369554988) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 127557308317776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3187075)) (node (node (lf 990878240020267148) (lf 711647912404434960) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 109957605867592) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 972891880533196880) (lf 1810587) (lf 1810587)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p28914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xace33d86d505661d9c3b685690a1619ec15e872708ce15bc77082be857b1df41ff83e7057a3c023a5c4cf0d710d3e6138c1f0e96305215ec3fb069e110416042b38cf61b5415983090ef90ace33d82b31ec61db436a82bd05261b943278f6f0e4108d61108ef104691e2e43f878b109618d27b8c40b085d3dbe73f877c90e7220c3ab878d8f1a21ca7b6c3f10ebd1d76308875c9ed7113c2304f6990f220627b1c5ff0c12144215ec2b30eda19ec36a82bd1ec53d9e1108230857b19ec15e83e90e020d143904f6385820fec3be4c2180ca02aa159c76b056619ec36a82bb09f21434608860b1ec6159c38f46ff87ea1d7a1eec6990d710ace33d86d51cf61db415981f907ba17fc30386090a221df415d80e1088639fc393857b06830f040b942bf984e307c3a38c2085671db43b5867b0daa0acc15d84f90a1a0ad415f860b07d21df437f844306821c82159c76d0cf61b54159864f0e021db43be83fb1ecb1b9414983e8856719ec38f87210c2a0ffc288877d0c0a15ec1a8834708860acc1f445698cf613d4283876b0c161bfc2b4871e9ec71bfc3054f618666199c01982329ebf0a4c05a81049ebb05040ba4f5b884e086a7acc1990c56087a7abc62d084e1de2750c41f1d413d5679686349ea7185423385109ea318a439e87769e9f07c4208818304193d360f8841301ea083a7a5c40b1d393d261f886110c3a3cee31b8f2d886234fe42888531011086e0fb821a9a5f0a4c17f82f68f07183c2e18630889b163c0bec8370f7505de0bb800902f9112e22683d708951e0600187830f01122e039848a99f70bfc76e47b390ea1eca245c4590b4a1a9c2454cf5884a1dea086c05300aa015c028804f021a329467d8d3f1a5e0b841368d7319ea1aa46bc874904d2354267ac26d1ae6089c13482611aa20e2c3a48d78890b199c118410d8222014c02a8051009e11642428c0f193633d467b82e10d560434245886b0c56107c10d448582320154028804f090a35046538d3105c209b443582691afe0e2c6a987491b091216088805500a2013c79d84850d563cb41348f4b1e9209b47a68caa9e971aac1348f2d05c23d2c7a6cca90ea6328a796c4591e593cee22c8d290d563cea7a5c2e104da32aa7a4c86b0d56116408681ab09153d1e21087749e8b15cc2f042e9816a0ba40824f4386460fa27a0c6150a293cfe18d838e9e7b01240bc4f31802e06c269ac29f062134ce0a081b4890b013c2428d351a65121622c84849a6b013c7988d3508b23cfc24586a71e793cfe0278f311a6a169479ec7471a6d3cee7988f1f0916351425f85a51a861d1c6a64f398a96182a79bc4bd1e5d205642388149e6b21ec3e24f338dfa1cfa242c59d097e1212798c4c11e5f1a7478f4f2d8b3a12fc24447cb82860fa23c4c7890f9502e60fd80b89e5702dc0834f2988b2121278fc459090d3c4e22c8f1e8f271f0431b879310a91ede78987b69e4f148c792c78f0f793c8e17082889e43098435286a90ef53c7e35584869e3b089c1304f1b8e261c846ed4f19828a06ba78bc141035d3c5620182009047208c789c88b10913c460b6815b00413c3e0ab816700413c3632a87208403185c1004f0b8c2a15ea784c45909153c1e77c86369e0b0f047804f0387820fec780c30908853bde0fa8ef690d7089c35582609027152c2c047a38186204c43587a29dff185c0b185829deb07d477a4efd9116208a3d6c8610f593bee37e871e906721ec4084827911620ca3c7c78f104d1f6644087d89df33a2c42548378f1a20da77bc6191deb0ff41014ef386061112778c815108e1f2276ac3fb1da939ee30c8e7a9d2b0a443678e949ddf1c4c1fa87609ddb1afc36a4eeb86063b6a774c7eb10ea220a773c29305e53b9614986d304760b0a771c3b51a753b8633a87210c9e1ae276fc2c107d208b4189833890cf1e3c4334edd87f6110a76dc3c1088539f61de8e7c9db3037c1014ed7845208ac1f44ed585260b1a3cac7950fda0dda759c4091d653b4e2048ea29da31e3c3d2811e8f4f3aac21647919012047c3c887a69d9f0ffc14982fd046e3b3428282c29d9b08dc1ff82c0843b040c10e4147828e086a3f4c8810fd13b2e22d845d0c153b262a3858e9d8f038412082c89d8b1b3c6ab4ec387e210343678eac9d831b3c1564ebf885e3af675587629d770c6c7584eb981de3a2275bc40d1d6b1c4c759c42f1d561d82758c29307fe0fa2757c14b03a13ab61d48713085a1d7c755ce8b100521961fb86cf0de6218c43287950f16208c43f87630bd23a02754c40102c210d2753c20303fe10040bc4ea585b20f4c1bb4ea3862a0dda750c1f7032e086a74fc6750d713a761f884309d371a0423a4e998f861f3643c87cc9d2f03d436f8cac90af0fc4744410b8216003c086480b8f26202a3f2c7930fc91dfe3bf88570c811f8643487e09d2b1bcc16c88630fbb222c3ee4e9382820082748c1f704393a3e11e82889d1b1bcc3b188651d17220443f4e8983e21034218820f1d0f2004742c88b0f6d1efe42987be9d07110c1ec838e9d0317b42924e7f877639f61fc84429cf707d40718403040539e62998e778c3e18da100c1f502c6080273ac6550c9a07dc10d8199032e1cfa21ac1f5040110ce21a83c5086539ce0f88621081a083231dc0a903dd18e631d85e90c7139c61d084090865) (ReplayFast.packedGroup 6 0x15543828148831704f40df818a80bf017c2ba5027876e110a812c6350fee212a811c31b06b50a6e14d8660a0431b0c058c0b10539407e34c8fd4a03b1864790501b88420fa280cc3db04050dfe1bf81b49f8f01747e3501786a215e280ac6a31e11404e2138fed8c5a3a420aec15d029119b633684629fa7061c23e4f7586360d72790c3fd08693b9620c82169db30c740a44ed38c0a1442760c62d04313a6e2bb8e9a9d4f01a43c04a9f89d602e2445c801085d22062dd85d1153d21ee742820c88f71a2c23d48758d1a09422cccf7d0b323f62436c0c5004121a640f87d504a1218635584888f031a7424440f381e61e0242fc0551ee921760fa8ea688c3113c230485b8d1e3f4a159c6bf0565214e1138f2090a30fdc760484780c23fb2242c221090908260f88208841f07c410748458c323b62117c221045d08ce110823288bf113c22f4465889e1192421c39b1da508460f88210841b07c4106420b83e2082a12ac22304a90936111824c88fb114423e425184460942127c223049d0876211821c901b0bf477247f3901a1fca3e0c80d0f811ea640687a88ff3214c3fc482990a621423ffc85310511ed642987b48f0f1ffc3c3479d8ffe1e72001c84700051af643486bc8f4b21a43d2482190ea20823f5c8750fd520fe440883e8fef22043fb478591021e1209fc881027d1fee44587fa8fdb222c3f6484190c221b23d0c87b0f411af642f86bc907f217435e464190b619022fbc8450bed20f642085f68ff720f42fb47f9908617da3fbc83f0bed0f563fd83d48f571fe41ea47858fee0f5209fc7ab027d000e3c280028f0f1e1c00145af8cf616ba808c6550da9403e34b80610a3a11ea7f4c1f51fd13fc602d8ff09fb301847ec436388b20d8a7d6c2251f5908c633582309efb01847be4f5983ee3d627a6c6271e9933ee20b8cfa85d301b4174414983f2052214ec229053907f60fa81fc83ff07d40ff420583ea0812122c2250489122622c8488864f08ac193455788ba155a10cc1f70431087e0fb821e842f07dc10b45a58d4e16927a8c4211ea121ae03a886aa01b0f8c1f0838ea017063c01042cb81ee0082162c2c507b60b2a804c0691e11401e3518f1e9d77107475d5005865205e23eac7ff0fa9400e275851488c300c42304fb38c323eca7dec6a71f793fe6425882f910220ba2bac4511ff115ae2ba856aa003088c168825088c7113c23142538446094a7e3c2230d1a3f1a7ffc2e304c13f4e1118ff105a23f4a7fec113010509860388227071609827fdc027039602127fcc58908f93fde059860a9feb01bc78444c580e613122d2c45900e6169424447b180ba1ec27f9c6150af9121e22c8069090d178e2b785e29e0319dc2b88f008feb222c3fa83d48e9719dc3a54fdf8d3a3f7a7f8c68f0a3e11ea7f7c6550dc93fb61b38fd883c307847f5c03b0155160e20d8e7e8aff15fc2fd858288eb115c23a4fe98c2e07fa7f3c6450dc921e61ed82f08f5f21e43d74fc786ce094a044c2230111131634e8459098a3f1a40ec2cd021116662cc881c8a13142427b860a9fbf19dc7ef4fe58b3e06d27f1c6290ef10e260cf81ec870b0e141c483e890b321ec42c86409fc302bc09281089f0b088c02a80898d2a3e12043c42507d10006043800101113f7e25e86b89fbb113c01584629fab1afc3724d3383ae34ca780c4571fa9204678088109fb7088c34a837104a53f560248fd49fb3088c34b82529faf109c31687769fab133c23a4fd3903a1664128458788a21a4c2c3847c9fa3109c7e7c62d04350ae600280150d0215bc23a42b185720ac41f44fcd9066206a2ccc8470fa516562cc85950c1516be36a86550e3d16b62d686010b5d3c4e03a8f129f97175c7e4c54b0b550af6340856f05793a6e22b8e9a8f3702141cac8470f350e4e1c983df07293d861108f609f87088c7e14fc78b3a12227e2c00503613dd611182511eea02127e1c68d00ba094a241c45909051ec6111813d037e0d9c129818d0fa221843d8436380de121a1b0c36307b20d827e0c1990c5616aa7dfc1630c2e15f27dec59b09053eee26686770d713ee61f883f716ed338e2fc84210eed06de0db8ce3039635520dbc1c9039e33920d9c1b7002206ca7dbcda91a4e0cdc6754fb5881a18847aa4727828205ca391c7270c8e1c8a7d9c017019a3a9a7d8c8850fb721a43ed4faf85220b627d6c685048915ae2b5860a9f5714dc432487f90fe22043ef4e958a6e3a527d4c0af01c93e9e37e87209f4b1bf434087209f4710741c64fa1828206c2118c221005e0a9c1184f9f828205e27cec16f06bd3e6e05781089f3302bc0824e059c0638143738e00828f07dc0a3860a9f2f056c7c64f95844e098635482609a5f105c6974f9382120a5405782c89f230c241fd8f8f883611223fec3d5101a1ff23f8c8750fe13e3630b8434840707d41014f8b8a9a1c227c4c0af020d3e1e11482950041307e02b8c1e868339fc1a04f8586d2094a7c1c41708853e0616686e49eff004c3304f7d8d2e11ee228847a9ef71144030847c9ef30c6c1f44f77844e1a943304f758f9a1e5a7b9c14302e53dbe389871114493d8e04187c58f8a3c0643d87989dc315943054c1f88a211ec0418819903221e43cb4c158022005c083483185260bc23b6c55f110615a643a8830857b115c268803f08e9)) (q (ReplayFast.packedGroup 6 0x1fbe4198f350fdd118e01b867108c54636032814103aa06d28c5c33704654626035810e9de319c4778455d8ce200dc2ae4c0f8306303a778c0371de1216e030885a8abb157419b90349fdf1a5c03087cd1fdd40f601b90469ecf00dc3388f669eff00547bf4ef19ed63bc47b3479ba07a07243cd87c8a2d7146c8b5503d8ce240f23d7c9df029e270a0c6c7c30f5e06328c3c73d0b613c1e7838762a2ff01b48bf51858e7a0e5a8c1c6a505c63f528c0c6a51fa945fe0fd81f705c204128b9c1f903f645ca7fdc6a10dc915de4088ffa82f715dc0bd41518cde0cdc0a847c58f8a3d828bece991ecd45ee02080e49ec73d8c7b3517985ce042a8bbc111021545d6743842ea08b1f6c4034819893641122c4c1c50b1220628b9c6490c9600828b8c6731dd945be408845ea2db1a6c3bd4f0d9e1a1b528b5c68f183d44ee023913aa2d31e648b3c833209d4596332881b10663daa8b1c05708f905ee1ac817aa02f1afc7bb45ff83f207d42ff860702ea405c0b9516184820b028afc1cf0109457633984d50d7145668ac8230a2b712fc80351598f920e5400051578d323eea8aac6212241454e206842ea2a3015c041514f86de0b528a6c25707720a2a8a5c169077e07aa8a4c42f228f1fc440251458d82182a8a1c617016e182a8a0c1a30352008289fc5ad0b62152c2f3513d8a9617542bd513b86b2443a89cc41f0c5606ac10d51378c9e190c392513589c6137434e8f08a267107c0cb8216a26318ac0cc8218a25f18ac0cc821aa25b107c0d38216a25703bc29a820f22531edc31c51278c72047c3d4c7a910a9449606f8204a247181430185aaa243083c88fc7b70c6944162eb9104a23b150c289511b84ba0e4a88cc3050271445e2a385b90ac54456401842ca22705841b0511180de16c2887c6830489443612c8282a2170ee412e828285f318a43bb42f585f20f8417a510982c63fa2875c40121d543fe14590ff0505441e12b8392a1df1cf4877510582c615ea881c257201a0bca880c19d03d943fe33c8244a1fb10943bc50fb87de10b287cc0d903fd42ae07790aaa1ef184477750f587fa3bae20b8eea946f14cc51b50f3852203d416c50f18b4a21841c750c5a18a220a877c19f072143b62998b06a1d705840fe47e585b21f9429250cf882e433a82ac29120a91c0e3818556a1d321447d88762a1cf0fe422350e58fea1f5c15550e385b243863df87e29dd33ba419c4f8d87fa3e3286fc3d30671437612b82f2a1b70f6c1eb83d904ae0bcc3b3838ea1b30c541cf8338a1af1f7416c50d58c1e171431850d381b23bda868c14b0ac5433e1838e7ca19b0a4415650cb885a0f3419d50c981460792863c5470b6e163a862c5690ac5097e12f8fa2a04f105481350c38e2642b2860c309217f0ed422150bd846e0c741ad50bb8836110a85cc3ff2171031e06980c6a1730c6c85bc23706b5031e0638020a16b0c2c11b8282a1670c6c1af467d8cfa11d23fcc7f9110d42c612e838ca0fb184c3ab907d0ec142be06d813aa15b0c54850c3f5214142ae208862503121cc4108837721531fc43dd485990b2206a0a4c54f0291429e4058876a14b3a2c3b050a38c4e03d410850a186761fac4418760a13f0f0404881ec9e0b0fec20d8f04a13b05841af509b846e0d72841c3fb05fe420a84cc54b0b51425e0b4835ea12b221c4148630a127184c7774f259e4a1492848c5bb0c71423e3538482a11b3a2c777508b8c261c443b0508982de10d2843c41b088d42162b4855ea107105c2245081882e0bda2b3c5670c15164623c8590a0ff061c1bb47e58fca20aa83ec78d110541ee3538486a0f31c44730507781ae080a83ac25705e141ce0398f28a0e31e943de481980aa127c34b8085103211f2837c1d51f413a9e4e989c901ea2712264c4c91d4d0f7633c83dc9d2701ac749506d8d2e09427e7c4211f9d41ae0a18326a0d3416c1f4457580da15d23d5c66700521e643cb8f350f9a1214119887507e60a443d54001810a043400047ab8d1a015443a8253062a103c16c87e10f5519b603790068abb157433650678056413a82ac7f50fae0ab27f7cf8104a118fe3278fee8ab7147460f418b804e12ac2ad40f38f2e1ebc3e68799044640ec1b3813d0c7e0934079818a8d0b1a1482a47ef8ce21fba832c62b1d21418e1f490618e020c9a82fc8350b15417620a8e7ca0b71b0c14e5059805602127fec02500a23ff21a6c141069a05e282bc59d0976218282ac04b08e9414e2cb85930c1505460a88232a0a30b847f0504f8cca3daa74dc0491d35413603a8f36a0930cd4824504b80e63cba260c69d098141263378232a08f19c47b550458d1e009408c851b183d410e27486c48f5b0c6c1c841518f5a0542260c4c106c54106095810898430774610503f882a39fa81ec035066608ca81dc05d06ce094a81cc193029140de01b86710ab60ccc81ac8170f1208ca2adc55b08c521a6434847ca06719c47b38ef108c540c679a839f046540be1b282528f8f3cd411947ad8f5a1f1a816c1610802186421a502b8f8608ca802c2e71fc11fbe01b846304661564802432f8f321e5c79a87cd04663d9c128825307e60cbc148840f0f0a1fbc1bb502980aa3fea28cc77d086e1dea289c5130bfa146240ec69700c21f3440e82508aeb0bbc3528f1c859705041658fa08aab) (ReplayFast.packedGroup 6 0x2a47488f171aba34e46598d0106ce47ea90dc23f0d6e1a1a8eec4690cc61df4212848d06363d448ee867f0ce60d8466c82e705c63fb4144906f1f4547763be8da10d9e08fc8ee52199c26377436783ad14e5485623486630ede109424686830e3a19d466c82e705c60a2405492151ea217846ae8d990ea6364a4dbc76f0efa1b8437186d7241a109436a89b70e6e36bc17392159aba32cc74883a323f536be7098ddd0d9e0e8c5c34c058efa1b8437186d7241a10941f8848d1fae1ddc30085f90c06186c90a8709136e198c2348daf23f210c44008803100e3a1474587a510ce4864363867f0ce61d8c66c861305c630140548288a433145c28780bb0a56047c37986cf242f2e540778b2a9b5f0c6c6d7838e8e130c7c3845215884a3f5c37086e30dae483490a89b70cea35746cc87491b5526de36a89b6a42b1c2c1f8831f0e3636bc1c791f90862200c745875f0ec21b3c3098b989b5f0b8c6a7495f92be258c3304cd99b5e37b481e803720691ed63da8808936f0fc466c81f70c5a48543308963136e3b2c36785370c1a3a3290aced70802244266ccf7f1286198400c893f12be26cc08380ef0d9e3362908c517099614524a1c9432422189c4db52139b4236943738d98a4230fc44db8eb91285483e18e8020a41b1df48e051dd88d212348ee520b87fe3ac476b831f0cc1482603d8efea36b185423391b50af1438e7a6841321c50db6169836d0411481e38886131d161d92844c40121123ecc431520582d2476a8e5c73b2395087630c84012112211421a821d1f66480e0ac8020a40313a4275829ca3ff062410651fd8a0e2c5a14dced705360fa28fdcbeb01de2d328fcc40d08122d328fbc0431f5147d620591f49f33200c7458506822b32346a0811519413d7e7af8f991d9947d62048bb0a3e7046464651f19efe19848f7c01b021147b60578ecca3d30c7c1f451e18c8e190c39f51d9821646fe6e58cb29d33042c74c50ab87fe476274ccca11b97372c5e080ef167539a612182c49b9703b40788b5e9b6745d47a74c89852a04224cec29510c7086c748806b0211018e0318f928df3005c0da46b19e6a08ba03dd1bf0df22e3c367807b0efa2c142008bf70a6e18646c38505040501ee3be8e13062209ec134827d04e60efc1668c891b9639a46d98a9b00f621d43588e9904651be68df86f90d8e1df44ce86d107620efc5f38a9b1776103c5fb85370dbe1bcc4318e85238647845aa4c2d9ff63f5a4cecc29133e268c1cc84251d763ac45f38bf706260c7c36886d30cc21b8c87e8f570c522d548558bfc8e1b018c76046f9853e46fc4d0899d091a1df46168bbb076208dc5f38d4f1b42349c13486cd0d9208bc7788d390f8635b4125877f08ce11a437c870d0e3e36a28f1c619040614146a0500989c6402426d51bf87320fc48f186c70efa10cc4008803100e3a1474588670ec617a430983b1077e301660291b914ae2bec5898f4f0a6e46fc5604c0595562fb46028f4f0a6e2d8c8dfd1bf0de5478e3be91e323d247ae1888d4ea3d30b346a7827b04d209f41398d391b42312c6938d9910ea1b3c3668e99045d479e05a829ca3cb03bc313820ea3c70fc41cc848d053e10cc4018e8b077e08dc6a7827b04d209f48ef8d391b42312c6938d9900aa1b341178ef10dd61a343e18d6d1b0e3da426584b91b2635ec2e0847ca3c33f5c7fd8f56a3bf0a7c246908b1556119c8eecd6d1de2349a616c42505260bf461651db88ce176c2bf4c2d87fe30b48ecc2c3067f0cfc1f451d18c5a109c3bd51cf82de08128d5c6e30cc13bfe8d586c717a20fc43be91d107460eb45e58a8d1ea22f7c5788eff110a219c5ed8623239d3bfe845875f17ba1c2c2ed84671dfd472e39b8660a343185c8d051ab8efa472c8d551d7875a3572821c297208547562ed8efea3a7202c21751d197a20fc43be84331006201c74588670ec617a45ed91cf8a6e1bcc36b8f571d722d1a8e6c3810435472e73d8af0a393189410751c78806038c16351aba3562dfa8e2c0e71d21470e07681830411470617e8d4ea37f1b5c7ab51bd901610c28ddc41f07d146e62009088a36f0624312820ca36b181428751b387fe05bc8d8c0e3040946be11f828ca35b1b5c16a468788d21a1a8d5c6cf1b4146a63678e12a34f100421a518b846e0a32079c05d01e5450e0fa9142a257187c895515f80aa457a8acc02f22b13ece0038fb29d931874764510b8cde462a877c42121dd4416048910aa13b152c882509b88024272000c0250001411e1ff909aa05312d48145033805e411a440c03720650dfe0a2837e83e71734440413f83e604fa86fc2fd21bd41460369050a0db0184836506f80ca41ba83bc40320ed422630b9088a0af01cc82b4fbd88b23ef2756c3f11d5946963d386fe908b07d4422421d83ee0872430c3fd0401050e1a3814280eb01d44304fad80963eb28d1c419225d437e21286e304b63b9a154d0df0551468621a8203015e3c428cfc16d04093e8e12b8fa2a33b035c875519b81b244228ccc77d1ead465e1d68432889b11341065071841e41c40905195880208028c9c625030a0832764c5b51d9141d620e9074a323065c20f838ca31f0f8c1ec82370585141e1f8908a89eb1864101437b89ea141c305437986f60f341bc50618c4e3c9c10541438286418243ac05510e9))) (q (q (ReplayFast.packedGroup 6 0x10a411750b1834e42c2905c425241549f63598be8872306ac1c8527b83060dda93cc17f043549de76683e306b5473e30b91cea3eb10241d0842ea0df01f461c422f845e3fb63be8d4e845f0bf41174ea58c5a109c8374cbf863a05041ad422f8efa47643be85751a9e08dc693829f065232fc1cc826904fa0ec413d84331a7236648fa8c4b1002199c34680550fba1fb411787c30f9a094412984270c5a3d5c7eb821b1d221b5c394817f01ce3a9265fc77d18520ffc6ae91d7197e0c6c20f840b07d20a3c7a588010fba3d5c7f686d701ce0b6293ac3f10ec149ce39e877aa3b304448ec527187d218b490c526f82d20d82936c6e319e9482e37186e124153f9e3508fe6a4d714dc8f280ef1da149a6359875aa4cf044492b526581da0db2931c23d06b5498611e83608d53109437182f30d52474292fc4250c5a3b2c33092150dc60bea92ec537023d496e0768e88a4b3095c8c84575877e15d292bc4270c5a48ba92ac1df043515d68168574a3fb10348f24575a3fa0c6c2ba83f104ae3e8c8c8817f033e2b04206843110023a1410686251631494e1f8840d08622004924ce8523d547f60888329068e2c341f891fd15f61024218880710ce14f436786b30ded47f68fe8ad28bf717ec3028516a47305a418e924aa46708ac90751fd87fe47f40b091c4a3fb044419483470aea47f4586853d1d9e35028fec2fd0ae946c614b83e886db07c474287dd06da1fd2805c19520153e661f88f99086115d681681110aea0c4419483472361477e3678291055546c658681110a862c4c2988d408aeb15d40889233063643bc3b883ff07e210c440088031d0a3a2c8ef8161213646c491651dfa4922b8a8e2c0e303f9372e56080ed15c515d68fa85751b96044408583f10efa477c66245758c5a109c8e284270c5a04448cc85750dae47d4194834707e247f45de853d0862201c3d2886702421bd403c86ad247147f60888329068e4664213862d0aea1b5c91781f723ea0ffc3be8fd71ff61a8432286bf0d7247f47ac823700c60a22928c3ff07d20d6c1208f86a3fb47f439f523387fe0c6c919524f8c921c7a768ced10f7949365ac8b5f08f22d92925c18f0291492656091c91631491e2eb854b1f7d46c630691b0a48b17a41078ac09dff0d1c9208efea487104c1075241a05a2c12913d227160948fe0fc831d1d6148f65aa8bbb0de31bc45fb50718bb207b2378c0ed08220ffc29b86270dbe3d3483890e30f7a01e414787a50fc2219c08f82db0176091c11b82c905121b1c35686f0a42b040c90a523b8efa3f5a91cc237051148de39e8390a0fb1c442e5907ca24b05ac892523581de2fda8e4c0ed08264722919c42103ee46440cb83e91d820a540368108a3bf10c41d188011d0a477a918c10b194548be91490eaa3fb0c7c37e83e906be0a3c0b482d90fbe3a2c8fe522d8e161d82915c467227948a674880af10c5489e1ff831b216f058485b52258c5a3a8290cce91016a218a906c71f06bd47ee0ac816b004147ae8f28b12a3bf2d345f58627169a47ec10751d7875a0e8c5494f9d87c60bca6d7ce870861336e20683ad22ea464a66cc3550861250e2008f9c86ab3a1c107434787e2482477f83550efa0d1c7ab877119b610c43bc880307be0f5c7458d4f241a0c423b8c40b081a2cea1a3c77d128648641a3831119b236ba1a3c77118520ffc8f582370d420fc48fa843110063a2c18f873f23ae02a42ec83472226477c1b04347868e07ba8ebc23707e247d421888031d16475a911d1410435488635f82c2a433250c3b8877d24420c4490c888910163d2c5b986cf19b2384a90cccd91c2648643678b7308163d2c283880117323a1405485db229605fc0cb8b2b01da082266cc48d1dda198c33f846919b1488618d8c2907fe47ae1f482971ff532fe1d68a8092871df461483f11fae250c65f877707be47ac1f891f50862200c74583ff241b08dc1ad91d702c2477e0b491fca3af0fc48eb91de997f186c6e5810b1d12488466249439fae0c6c210838f0d4a250c6e5810b062232fa8ffc4eb10c541be429806d1fd9336e7ab861b1b96042c7448cdb16761b7c5af50378c863f9a2bac57510a601c410f49b7830e07424a1c3ff063610841abc3e9052e1b921aad2091dfe26dc3be83550d6e0d5c32184250eea43f431486470e7e0c6c7ab848d0d061c7434082571f460a24054906f1aba17846758d271ada40dc6c943558efa43f4314861b1eae250c2128775241a0fc424683550d3647fc8fc873f0862195437e88010daa3a146d7827704da486c17d80e7041e3574910c3a3169947fe21287750d3643f43148f57059a0c6c39b82571f460a6c17982fb1b4a34e413b827f00d61a446938c4b020e00a400b885f037606c21aac77d241a0d541abcd5d1b521d3c6cc4355a1fa18a430d8f57128610943ba83f10e160d5439d91f9086220044018e851d161d7c3678b87173647fc5954355884a1dd437e90fd0c5230a4166873f05360d9418d83e906aa0d5c6d28d5d1b32349c67586891ec2095c3e18d3907cf1f34127429b87c60f6c1f3829aa43f14dc090521d955a0624533521b87c60f6c1ae5215820200828eec21b028e06d2602ca9317de06145a649b79dfe4824212848d0efa30143b789b70cc611a490a91dd243619fc339836119b20b9c1718289012a) (ReplayFast.packedGroup 6 0x3bc66a52b18bd6163a957c6790cea0d8290fd21f14e54ab60c3818316c94aa632a864d0e7d4a762ea854b2537119c78552938cf61b52947c7570fe71fcc43b52378ece48da933c2570509498e1fb86cf10a249667d8875ea47b18a43bd42af8ebe3ec4157523785d60e3a901c54b0baa185423385789da303bc29b8ed1238547b632686d4834f069c0d08020a3c70c6c92c51c3882247928d3d23d14ad09260318111049244961888fec9e73185479c50e3884e48a2844c005021109261dd8248a0b702d482d507f8b96302274cc61908024492695c427035648da4aec73120fd21662a9860a8d9b10040b592628d930fbc21842499d3209243be447d8f761ecc0e84249a3da07d4200841b1dae092431691a91912092e8dc840103ea186481688451f66469a124c24921120a448f691b908361b3c1258b631dee184c38880bb2541092e3678291080207d4076841323c622143ed929710a109268f691b90836018c844840103ea2e6438890e3165618b4809821b238629cc2e58249063644e41f485e1016a0a746c786550c8a1c7a124cb9914e6172c388895d12c23a945c383a51aaa356469585e10b3e16742f385af0492092c2c28d5b1aa212346ab872b08fa1b343648858a387018c8f690890836438c9338b2aa1c7018c8dc8b99080207d4076902d14e6470c8718b94a387104c031828f07920fa4845831b10fa2e1c74291c2a3c707c41fb87630ebe17a4385820f0f721f643c28313253542268f6840100c60ca40888b730d9e42241888bbb1a8e0d1c94791e2a11347b40fa81110836480c59d862d24ae4222901d1ed23722f0c0318b730d9e0fdc3098763110a1f6c43e8e851dee02ec42883cf2525469e90191a6a22f1c2c0a59116a35307d430c8eca9d334a7403192a90aea04441888e991eae3f5c35091a914e60eb46ee4e9982223a62955c35b0d060d7a954c063253a04449548f571fae1a841888b8f23533f548d452a9a53a018c5c78bbb05222d5407690e317ed4a9e20f838ea54b10040b58361008607f2951d13917cd4a861fb82ad1f621d92858c41f216146ee18d91baa53f0a44871529da3da1004843529b86ba0fa4116828f05554a661fb908aa52f02ec77b5201a4020fa294ad0e3162549860b29260a52747945e0529180d606ba947c53d17794a36315821ea50f0a4457d840f0fe949de3118efd104e14942fa858ea4a33aac218439186360e4291ec3a515f547b60318ae315a647b458985370dbe2192913c6150a1d487e03e8b90a3db03c4589516d8c5606ac10f50e38dbe438a8aec31b21dd41be0bf81d09f370eb446d4f958c5a3b2a7afc69922d93d16078811e9c4f1cc4378c547089b189422642e985260bf4161425f8336097a117c419088d018e031842500c6101c11783290222106c213842117762d545f386f1073248245f883bf1536470c0c182e88de308bc031841b1776109c5aa84210de1018e031822f1cf62c12694c6290efa43f265fc0ef243d018e1dd8cfb00c532ae18d838c8d3f01f42e981d285d31eec03e85d30f66074a031c69f00c60ba411783bf15360ca4088920917e2489c140906e8e1b01943864c89843601ac748469f8776018a264cd2919420b446a4436b80ca06ba033c3e30581018e11782e907fe019c031825d08862eec088915d046e0ffc18d835b208e08bc22189a322722ff41b58a9b1e8a17046a1436b83ee0c6c7134067846e018c1ff84431776019c146869f1e3a01b4038821709922d52033c3ff08862f9c11b80631776267c4d1811100ce0dac54d8c8916aa3d7c0768183193632fc0d74c899956085c7cd8c891d9932ae7ca823707fe32fc944862b19563a427cac23707fe00ec01c9276995745047c391ec86d7018c0338f9504e221ac1ff844317ce2eec08880a917e23a945aa8f5f01da32946588cab19460dac24e8c9b03ba32a2031c3ff0886267c4d1823705060a140318be706360e3c1c6904706b61a6c65f80650dfa19d401d80210cc207ec8d8406387fe110c0318a9b074a34ea031c3ff08862eec11b82850506044404880a917e2018c8aecb551ebe13260768ca080c72eec088912f17fa13245fb87310b7e03c42988479194a35bc6bc8d7100c61a6c8ae42e985d208bc184827d244d46ce30b91b2a44f1df419481111b321acc03d8bf08aaf155c305517f8e9e1bd285cc34307d13e4e7ea8f92990f0ffc120816b06b50ba6184822f1776321c5aa922701da0ffc08890b9063645fc1f4877d05d232ca8bfd17f181542e63788bba9fff01b40388c9a990f489c11783091346321c0fb8ea521720c6c12e8e2782aa4942643d227045e0c2454d826b1d4a0c6c85c90470efa3f5c7ab8f511ffe2ff47a285c11c4e34740e18c868de31bc45f35227845e0c245dd823707fe4a1c5aa80ed247a2f9c18d838f071a489c1ad873d1f421df40358cb2a47b08bc91e5287845e0c2411b83ff250e0c6c1c6904706b646443be81ab15362ff47a285c11b254a2e2ab9144a51301940da528786121df4117899f13463f5c7ab92870d4218b411b83ff07c60a5414b921b06b61bf439f86610cea0a2401d9222a50f0c243be822f1eae3f5c3508be703ee0ffc1f4831f0e7e35748979285874a2a6a928c3ff07d249440b28f86a5070c2473f52818612160a93fc4191cfd3e560338f94845f)) (q (ReplayFast.packedGroup 6 0xfb419d52378d9e3ab28ffc68d0d221bba0ffc0df03fd0aee15d8310a3b32ea41cd8bb0a39b0fc43b14c5b98b2316c24e8c54a383209c2c651a78c0647fa8a4c7bb0fe243023c2c29107e61e128a3c7130ebd430618a839d24f51d961fa87649fcf02441444e838f721fa419d4447882a0ed42234dcb9d161d7c198c7d90f0a0cc415545758d9e0fdc74585751a9317bc3b1457585220fdc3ec87850656477a222d273075a2a3216ccd4905b10dd618a8409240e451c1ba43d5847248da174c5db0c750b662ba91c105d20b641f58b0507aa372c5608ae300c62bc42228f4a87ab0ba416c877d1fae1ca43168b0515c6102c0318af107d60f5c1ea8afb24f23a0a7b9c3a908653b7e3898da89d070e6c8a4495d8c2a145c4ae85149a930ba43be4d459a8e35243738d44982700640098104933b005c0088108888b3a2440185e921190b6616c82e90efa476216cc2e900c62bc45718b0507e2102c218880110061f743f68e8b21262c5c22282d915f511163be83d5960a018c578862d084e3d5c7eb873707aa0ee438983a9088a38aa16cc77d0c2a103c316842703ee3d5c7eb86d70e52210c0bf8ec101ce0b6414783e920b645147fd495d88ce150a222cfe70e410f5693991cd1ab90ba62ba83d5088a0fec031870115e22bec5608713062a0e7c208924907ea1f9c43e833905d21bfa380c41b05fe4ae2222c57507aa106c1fd829303ee0fa418982ff0c5a018c95d844515e2295c8d3871325863b7c58b905b101a1c040708f7309ed111617f83fb076a4b2422287671d051efe1ce837687ab106c2ba83fb00c60c248608af115c62bec38983f5081e0c541cf895d1582372c0f8899d0176304476f828f24ca0f5443e87bf18252676560926b162525762ba90c115f62574184806315e20e7c31681f700c62bc4389841b07f604444ce8edf87ea3b7c16387eb0d8e220c37f495d80c60fec18492bb14ae18b45788afb15c6106c07080cf12b913de30a860b09ee16024aec39f062a103c38992d516321704398928f12b94b564888915244526de2e089b68e031c0439050c1883615d41fd90c0a5a708ec36982c4a5a31cf47e5523781c20b02383c7070aa60c9a5f3cbe7246e2f425f3c3a9073e2f9a967c0ef17b54b36191838ea5970c5419c52c985fa095c20e8ee6a58f150c6c352c5864a0fa2961c7190c26053c85042e98d8e08b417452c1861242fe20a90bea57f053c58b4285844a089c142525387a60c4c92952bd8472038416252bb88323b6a95cc3fb217d4ade9228d4e86f31cc41bc47918f2210ca94ac48d0a8500f6142803d051549ce1d483ab153548d691a8b54a48b3d5c173901280871a0c02182448e2b10849394445882a0ed4222470f8e1e1c5432051cda39a0f0a91bc3a3179545b620f916ca3d7095c83a82f5197f0f8c91b4c13a48a3bba2bacc13252a018c5788ac10aea2bec56986cf07ea1c4c3af887d1d0a470c589457595a615d412b86cf00c62bc41fa8303076a1c4c3af887d110a3a143d287db23d60f3c155822d050601e465f8b12a52b2b4c5608ae31b960a4494a4f9d841605fc8838fa30ece3e7295acf4d17294ace20887ed1d0a0dcc1049287848e039c1785285875210ba8ebc3211f45304e60991d715a62c1436783a90e2610cc75586fea0b7153c2a683269d2b0bb482d4c139d2a304c569806315e21c4c31686cf1d42295c1d592849bb7376c1c18dd6a50b35641c18d56a4fb0bcc1ed84429d07095c18184191d0500f601e910ea4a70e3c90fc24705a9304e56991d707ee487c74a8ae315f60c54389839f0d9e1d7c43e8c13250d49367ab8fd71cea3fea90fd1d706063a5457d839f1a753a5690f83b515a62b8c57d8e95162549063fe88890ebd3a5620780f10dbe3a5290fd1d706062b4c031871324131b3c786cd471a960e0e33d8f0c85b70e0c17842d785b60f3c16b5149a292210a903c409085d46de20891b6a3c7190c3905063851e418a854c1890c4a0ddc854820ca3af018c57851ab8cea1c82878c45d08ae15e277fc11718712fb637091aa95570fbc156485b877e478a124c2f705e601b47c4407b8036003407240638492018c809807b23320b9c7f6417188e605c4785469f8c2a145c3028580868f14dc29e8bfe85bb0b9c8cc41d3a3ae4ad203dc3bb256d018e03183b100f60924031841d06360ca408881d304ae3e8c1c7873d09161df469c8d7b05ba2d541a3924c85bb30a46a782490aea10048dc83e90bc20b7c16e8d931b4a32cc95985d310b515d69298b0483a701ec1248063083a0c6c19481110aea43bc77f8b5517fa2fc429e854317ee03bc23c8ca71ade3e8c03590f080f709240318303207d018e031832902222fb41cc920700f6074c5f48b8717ce14f48fc90fb0d9e201c433927d0ded074e088920706522fb403d81d323721a7c3be85e71b261ed63da85d30b9630023dacaab0b922a8234fc3bf17d9074e5f6920724820e640318329022248240e98ac1160a104487d88050f66295c58681830d3d074e5c78a7316562e4490f83f123f2060c2e9842f0f6a074a920c5751609481e1dd8bed80c64adc9208b8717ce0fdc8fc86cf15f610c48dc8803240e2fb2920d2b724821df46ae91d7a3ae4a12920d2b70aea490295bc249084a0fe41818442a56b475c5f352b38bc22aac5568aa70b6e) (ReplayFast.packedGroup 6 0x4ba689c89e0a5cf14cc4f352e5a55a4242942c3ed2509498630e85bb0c694316849871921893ece0fa8fb2986b104461a51d78772475a925c3bf24c1055e0ab924aa21700cc88552e38052348a197c033065d0aa61f982a8859701ac1654f078c223c1a962c1f9258912262ce8488a5c30fdc3b052db8b8a2af281cc155207136c60768db0a5af10348c9526580e23e82921c0ed248512260398488a23f447c31b4cb7a4ca32da2bec6050bfa15f21aec3df07ae0d72967c16103dd4ac631c92ad9a7e10ca7c1c3f91f054a4605a83e8a39f10048e7454f8b9a4a420aec54f02b94a462e889d08adb0c7c2b651bb83ee46ea65bccb713a138be7178e3f092a393a63ace2f18da124c63a4e2f894212b471752658b9e170c4ea50398aa640e2928c5cd11fd493e0cf8caa96c32d8454b85bd17f12d862e385b51531155e2dd85c516c10c7618e831f0aad4916200923306be0d7411291faa46b05fc88c42e9877e05a417451bf844a46fa90bc6210f26082a907c0d500414836210838c82bb0c740ae5039863a40e28fcc5bb157d47ce38e835c9f1735fc6c1874f1aa515b638d8f8a8acf15b42b351dba3a2109c2d2821aa3ab029c09c51bf844e0a0a8a4c399085d44862108737259901360b2804c869317441a4511f8f6e083277fcca11dfe350288cc621223e08321aac40d06a90d262dd85c515510cfe1a4833ea0370c6c80d50e78b3e086a7e1cd4123e630e27dfc5bb0b8a2fe27d6c40103ea3e4e76b920f07d13e3e03481389dbf3aac2194a398b8a173451c4e898c421fea737c64f0c861c7a735c5d10b8a298a72fc3f124a249d227ac0d909e9397628383f10f4d38ae310840d1b9b18dc3db820e9b6b10040fa865523ce47a26d8c41322a9337e1d18b1e99bb1a443d84cd78c4210348904cd586be1bf4669d2ab241933264148638996f171c51c458b8c3a162a65ac3f716d51be600786f89917196c328873e859f104c0f882ce986b18940c482108e4b196c3248724980b028c88c4775a5623bba300c29105a90b3e74287ed0fea08241678372888b1c8c90e8e1486fb0fa41be82f082bf057c6a743478642301219bc3fd1f1d0c8e208914882bf018c0af42d98836439a0afc3471f260b34212877505c60b9c0af827304fa09ec16c8d391896349c6cc8113022e1acc6e6887485b3334c66f8cb7196a335c61a848d0e82199c43a874719ba1f3c66a8723106615bc2ac8fdd1991057e1a38f93084a1dd4171815f05fa0c0c1668323246a485c6da83a905b24b346d842d9888a0cdc16c4323884a1dd437182e705c60c0c6628cdf17ce1d241c78cd7064618021a3c06319160d1c7c94dcd8f9e32546c3883309fe40f46b6434786060b640888dcd078638ac6d4921d02c6476c1a34e438dc61cfa715d1bf2489373613d827d04e609a41b283811a0234e46258d271b323f0c01486670f9e20cc79a82331dbe1c8c7d2855908ca35b2645cf9306060b64222902d02be3e4c18182fd1cbe48d490b8db5191636c68fc92369917057c72f8303246a36d41d4844505fa0b3416c873704ae0cde6458277235638ac6d8921d066e058c6784db5a59e2d1a645c44503760b646da80a905123eb43418e5d1b9a322c7358e430d1a493a72fc30305fa057c0888e5f17ce33148bc8d2921fa478430d8fa71c561c4c5e88b471f723a2272fc15f05fa0c0c22282d902221cec39b82570c0236d405482891f5a1a0c9328e6f1cbb475490e4db582220d1e2a183471b0d18060af8303088a0b64088827704fe46ac3008e6f243a058c8ed8cd30a860d1c8bc8e5c8c03111416682d90dae43f430085f91b6a48740b18fbf0e9616026dac445037604446e68c8b1b6a1a44014885f091a14f42a18e5e9cdf33748bc8e6ea4cb11140dd82cd05b21b5c87e86010bf2499490e81630b0149966e68c8b1cd6390c348924f80561acc42f46838d061c82222c0630889491637e87210c863cca90ec71324c946fe3918fa5213b185c84e479b80561e6a8bbc61704053e4e7c9815f237d3dfe1da83bb064d304e6098f7f0cc141a603581b099a704442a18cd29f27057c8bb4cd3868e334a1c3c10525210c86956921c8563005c190906882bf057c6a7422f8c2e15ea0afc22f1eae109c3168fd705b207d408882b1248a404c10d840325c23b5c8d48e7525b6037606e815f03f90ac61178fd71eae1a84213862d05b2044496b840305fa404c64482b103a63e4c1e18d5c856318b4213821b202607d42018ed71fae1cdc1c0838707d20ac405a82030c2e11146439047249e069a222c4451ab94b8620181f5028a050415881fc8b3312342cc52d7845e04449225273870e4b5a222d273088a2f42117c2d907fa08bc1dd8fd707fa08bc213862d04360e048098f5703ea4b5c1f483091d293e4e11b8f92a5bf323461c811319414226003908883b7076c10d4105802e00440824f7f9efe006c08252dd89c2150a96dd2151ff549169228310a5b318a487e52d7828a1c1296ac3bf047a027414147058e0a0c9a854c41121514ae60f88ac083ff18640af81fea3af06448eb50e78776439a959c713251f3bdc05d9262a44718ac91151c58806471293dc1832565467e30b840301ba467a93cc62b1f9149963888bdca4830fcc150833506564902170d19105c244ca8a3c6cf228d11162148444a493)))) (q (q (q (ReplayFast.packedGroup 6 0x1b549778307219e112c39081e30b014bbe22d845700f6145a8c5c6570c5217e419b89ab057e19242f286d5001a116c22b801b0a1e145c2a080e4a0f30c3c7c0c3c1069d0cde8d486570ca21b94181876b066d26ae73d89aa9eff1df46c34d7f9efe0fa24d8c309231526ae48286570ca21b9445d8425057e16cc36b86110c3e18c4425884f10aa3a2c433880b1dde23c44d588fd05fe39fa4d5c61124ea45fc21949a7a5de18e248ac5c50c7121a622c845710d120c617f883091af195c324845700f61b5428948b78c3224523a3c61721e111862e29078869f0ff422142bf895e0afc1a791a911fd0d3e45d84af0c521dac4d585bb1b250afe3a385410cae194437288d705ce404c45d82bf08c218a43b58d93196616ec45b89b101de24f215fc2bf18521d9c13e834e91af1d1c46b8c1108c1235e3b58d4e88c315048d484611d950afe6148767057d1d1e46b86570ca23e043a348d79176116422b852b11ae22ec25789a69a6314ac45d845908ae235e26e80a7267d21a605484dc8e8f19443248d7d10d21ae46bf8d870e8e1d9c6c248699afa11646b788bb095e115c26e84db0152235c13885851a621a5c0308868937f03fc80949a9a5ae3a1c8a9497592ea424c4d4495ba666116422b8d611ade124c6bf48c792a6231c48d895b0c2226fa99fc5330a7e22ba99ec61107e24c4a378c92d1336265c20881890de138c622b8e311ad94cee4828f4d11d54ce630789089e9310247a44ccb81de332a4dfc5bd137e4b5a99bc3a90e261ca497b53319a7e10ba8c3c62908b211740cf9186a23f3a8488f4f9583ee3e52469c5d10b8a234a97ac6d70a4942863188f9ba11a212a4dfc7b70c65268e30a858093171edc97d496388360fa246bc5d10b76235a4afc3a90e260fc477790a111120f348e9491581b2144245dc91512be0fc41fa89a321a622ea4afc91512c6434c4af49818cae192422d84570c32036428b90770da9257e4d18963122a196c4af8981080226fc444880b1d6210cc4c583991f360c6c0b0919519a526fe84589bf1b3b03648e7495f9346258c48a86570ca2192432d83a90866200c7458d9d12be035c22d84570e263bbc3af860d0d8e145a6cec9a3075210cc4018e8b228d258e45d92f512c60ca432b86490cb61c8436a86cf0e26367297ace7b12294a56214877c8b070c3c2c1527f861e49fa8f8c61901b20812117c45708ba08ba8f5c6170b01393e1fc8e4ea25f1b948e84fe5803e00541c08fe4a23f194432d873f21f3109c89750a98c3243e2832c315073e1cc48544f1d8296407276ac42710c51e9e1fa87a72125394e05281ee92f71c444bd4e4f86360ebc1af4e3f86360ebc20a838c9c6311646bd933109263662717c0e70415378e45f890d030a23824bdc71312f536b629f863698eb3a2c8494c69820e34ba46dc2ff1da912be63a84af0b9a174c46d44af98d2028c2574d8b8c5216a26c4c41920c912be94a84ae991f37d46d682a7193120c620b883098ef4bd478e4c7588ae323c63b933118e9358e2fc843498ef31dc9988d8898ef323c634848d08ae1ab463b854299531a4481d4c8f88b21acc9988e4e990b10848f54c7798ea04c470684931bc531d663a8e350926394a63ac499091e38fa637cde3092a37c2634c45708b231a49988e2f093e12d42558e3098db18a43054235806e08d2634c45708b21234328864918d231d435c8c8498d31924328848d08b231a42488c7698d31924328848d08ae31b422c8c69093a1ae46374c7789521ae463b47a38c42104488f465fa642239a230c915266a183432f86570ca2192432d890508c247c430a861f1cf22424988884b11ce3a2c8498ecf11e1118648a9335091a115c48285030c2a140430f8909262217146b18d8b191e32a401880ad0f46118299ac533120912be22c9331095d4cce22c84572666357c24c8d64a667123c2528d72a6631234997c6510c921ae2927c3b3249d4c562099314a65b0c2c11b82c488930fe422448bb9176018c4c049bb8b7626ea4d3c533134d4cae30f89a6a65318149135327822601fa992c051022e12cc041532380a64c8a7e9c7cd1ed23f4c1294f6380ae00a47b153238052070c042532187ee1b3c30887628cd30ff48d044618cd21182257c4af1b1235f424c8d70895f12bc6bf849d1add12be25784971ae504de06d81368a3b0b3443a405b80b6147423d518d86ca16148c6531f80ae009c0e480848447088c37d83710c821f5412a531d80a6070c82c434d808e0d327eec665095a3f720bdd2291f85012e025817aa637009408c8082a0b312b482c53198b3a41ca98bc3fd03f90d0e1a1906a9da71854769858085b70f8c16d53158a7e03b49035313881a188479d529f81ea4a7a988c3f70d9e3c1a903c6210c223732847c0ef0a6a38aa758c3a3240d08d6338823486af0ffc75883568b47168c847530f81b2144a986c02901053dee34b8f7aa6171a3c3bf5309866a38ea983c6150a2d4c16629849118a94c0e1fe91768af318142fe8578a60318542bc4235846a119297fc13108954bf606d830d05894bee2e88638a447106491151a587da1b3c8d252f98306104488c509786360ecc84b52f790e649d297ac30907f6409a979c4230c5a404c10d818f24294bc61f886cf1d7a1b22977c6f310ce213a976c42f1a7e18e2975c69d0905) (ReplayFast.packedGroup 6 0xe8c958401f8c520e148c381071176143400a845908ba12bc2d385a90e5205fc00f81b9025e24bc493886908120e8c2958639109221543f6880b06ee0f1c217412f820e22ec0978014837322ec8d49338803f117422c86290b5205fc08388bb070a143400a8457213a007c2bd860d11c204be2069118803f117422c86290b52041c1c2850d002a05a40eb801f1aaa0ea4491410791760e142868457020e16ec2e2893d1272427447041078b6622ec1c2810711fe04bc0b1822e825f22ec2dd890c820f22ec31085b3070a005422c845d0c5216a40bf8e731d0a2124083812f10d214ac3088636825f494445d41078c5246a200fc8bb002a117422c86290b5205fc7398e8510921eec3f887b91d16169c3948385230e18842578457003e427430889751a6218da00fc01511e2210c47b401b9176260499c4015870a003400f8015020e22ec22d865b0c5218b44cd892d0b76006c4c18c8b0372062468d85db0de1006e006807b00361df47a3401b801a196c31481071176006c3b4899b0b7617e44c9853300f61d1c83b8d87025e364c26a92128cb7003432d450f8efa1de222dc00d1326041c00d8385014a116422b845b0d5a197a22dc00d0e52143c22d899a8cbf150426f450f820e0e1422c845d0c5217642d3445b801a041c45d83850a6601ec39491d1125a188422d84570e62260c210877b0bf2197c2ed899721aa213c43386f70d8e143c08385410035197e083801b070a029422c84570a821372083c00d020e18a432dd1a911f9041e006898d095e1774324874680371d1c00688ab070a005400d8649132e235c49691a90bf23aa44c9810712e61c940778717195d19268dc83850c92196c390865e870b0e1445d4747801a23f21c2c3850e8e174445f4747870a16cc461874711a5230e1c285b31186234c0b7822e9187192432d8720870b00344618385115614fc31c88fd10963a2c9908e7b12a524161d688eb8a7e4ac2461c3850a1a4cfc31c88551016465c99e88c2916f1ca476448af875a4ab497d489f8a7e18e244bc29306020bda328c3ed074e10ba28fc3f11f690e1645d8385001a1df47184385870a4cac006898d0ca2192435c807b0efa36946cc83f10dd21b9c7834385814e0e12286c07b0a190e161c2851e8d1f1de43b984211915147e246811100f6116422b8da51ada35ec625868f005645ac60f8d870a3e32cc0958d4e8ed718a484c46578c52169a286cf57070b1df4006c385001a14321c2c6111175003620d800d070a0c341fd8eda8a1b22ec32b876b0c421434470476b8cae1434470876b117618dc4248e850836195c03d88bf0ba24be444f80e7112e18a43bd873d11ed227e006807b1a5e4cea44bcde3242d1dae1c288bb21a64cd232bc419001a0e1418683fb088622ec03d89bf23a218b446b821b1fca143403d890511d622fc36f85d11b190e1632b8385001a22ec03d80150036225c99f88af020e34bc44f88b70826481a32bc00d07f6005400d901302121dac67d4385870a143673d800c870b195c809807b0cae106c0fb91d11f2a0e1400a91ee870b00341fd807b003e196c17f829312ae0fa41c283271d9a14348c74657801a01ec00a801b18d2195c45d88eb117e238448285d1082644aa44dc415113524d61d78f3e8caf195c00683fb1dd60034328801518ed195e46b807b001a255c475807b001a255c32b86510c92196c609893500f625646564935916e03b449a49598dbe24124abc41705fe3b9a48dcd371b460b44658491587f63baa473d3210c37221c41492fa801b186c473800d0a5622ec482861f2621226e1d787ac8c37434c30d86191f29186e30d88bb0c22003429589151092212c7428e8b1376226c48d895921160f148f28956937722ec006852b0c3618444ad89158c6e2454310893892b7212c4a5ce8b2641186e32491b90c2e00340fa8ecb0c3614ac45d865b0e4243c42d9863910963a2c30893111dde252a47fc5c51375235e03d91d10c5a447a463ceef0b76425215fc611048b4254990400d9176003412282bf267d091645d9335001b09148d4800d11ad091632b864908b6115c2fc895a801b35fc47f848d00f6192422c8015001a115c00d8d611ade36046208d23048a0c3c05383bb1cfe3e0c46381389883044481e8037101e205c7b4879d1fe2329c0919151188123fe32b864908b6115c47f895b8daa143a47fc95b0c3223fa4add32f12b535fe22b812f0a2526ae1fe9026923f105c7794909861e04ea463c419021d22de45b889f01de247a45bc0f501e2225a3b7c6130a8e053c862476b883207dc00f865b052635fa32fc45708ba058c8f5407b917601ec99f88bb00f614ac99a82bf88b6115c45b407b93560afc2d988bb00f6197a19bc40d1d3901ee45d82bf0b6601ec31c884b1d1624243b583371356192422d865b08ae186428b850f2352036430d86290ede150c26a88c70bb61c7c6d58d990e8236a2463c8bb2642231a484c9ab057e16cc31688bb2352197e31c884b1d16197a3b5c07b0ef90cde4d5812f8cae192436a407b80f60cdc4d582bf0b6622ec99c89090c72212c745871125c2239a03dc3371356195c324845b08ae1dac36a807b0c2a3b2c2878517025e304203dc9ab0cae192436a807b08b6115c983476b866e26ac15f86570ca2192432d845708ba17e43b586e52316)) (q (ReplayFast.packedGroup 6 0xdd61cd8374863b0f9418e4e2987e6451a4dbc3a5136d389e1fb91de9bc718b48ed4d8d882243026b7c62913261dda4d9c40d0d9125ce3be8f50905748a488447e5881617a42f685250fca20ac1e491bc92d34cc431a496592e621224b1cc11122308a411589629217036c1624907884a10844b3896507e23ac4404882912da184473c896891f3089c47c49018cb2194c75e48f385fa0b023c9c621035e14fc3c948ed927e3d344d948dd8a6a3d12462c3ef24b50d560768354917b101c76b471fa3a20b9c7604397876235ba113c71f117a0eb44888611044e242c9569260844f1c7c48888bd075a0fc4113822b118a23cc76a84210e7a23741cb840d02fe3ada462c71f117a24442e886111ce2202441486350c3e240238fc90711e610241d188c50e3e43e446e8d8d11da36944884d8d9c4e241c479822502d20d84385891107e2378c779471f920e23cc1d18e270ca6197439f890b0e6238a4112822b0e3e05a46c6835a9c53192c32e872111da1c4c7144e27920e23cc1f886530c961974713890b0e7e1cc475888011d0a46dc46e84591b1a1c8447687131b4d36361ff8d8d11c6367a79ec6130e2216dc97b4eb78c4232b2713c911077e23b46d290f911b9378e444880b1d61241e1dc89071c4e242a6d2c61107e20ea475b4907844e08ac48388dd2322065c20f83b312220e5c47686110b764cda483c3b9120d36063088ef319233be493049078c4a0fc46c0817f081a36bc106471f91e6242c48386530c96197438f873f07461cc43888e28991b378c6488da519193a8e75183cd25853c4618a92c29e1f18847a74ef38c2249d276dc5c10e621d5a22cc1f708b1346e0c48d1a9dab107c113822b03564612765c61f0c6938c62e2892c9a8f3a2c87b4d0b8c421744607c6110c6925363988d0a918b3974483465f8b8e24b226cc757214e10ca269c6111cbd11662138ed685430a843fa43418b3e1792142c42f214e1d620d7c6212485007620d801c81cb0eec221401d86821b3c0728229002600741158285077a40fc1fc88c5129a0fa40fb8917035e303a142c0e5045208ac22c843d0c96197439089471c29039632f83410d8e194c325800b0032110c1fe82850d72029c26984d901ca144a32fcd4f045208ac22c843d237d0d066088ed707fa0fe4325800b003a197432f843d06821c84718465f8cb20a1432f8d469c6308947184d9b8e2622824a7c6590c96253c36a86cf1b3506c61138013003a08ac0d892a703690f3e44288890fb6202c55583cf0859238e36788e29d7b26fc3728f569d5703bc92e4ea3a1263aac3284e93900221ee2f4887a931b26342194e878c2249824a3c713128d39de20a834e9c633edc476435586aa10ca713c22b21dd378e6a38da5854e34826c6c6590c961b526c0c227045648323dfc3150f7d35fe34e8ff4946f14e451b4d6f84ae3cfa436c53f0a66274a17bc2f710da0bc26b0c5331e0d34d60318a3a9a6306241cf873108223a8a68dc5b71c4d32b68ba820c994f184c3fb4c8b8a7618e263bc1850b7a4462634c42301fe085a620c62d1da930867438f4c983f3be486a4c018cea3bea5f6c417060639fa3d4c7a902412d862de863493773a4464488aa93531874496499b8aa6068c2d54997802e004447f49938e721cd4330498d9a7e18d24c1d289001230824c0c3f11d7a10c24bdc5b50a8e18cc7fc85628ee718a43b9447d88fa08324bac3ad07e226a24b9ce851e99256638983a925ed027e014805522fa094a049c09f01260082006c0af008200324abce9112a70f5c10146f1837a1bc249ec051004a4c9a49ccd851962045c624492fa40e0f14783492d8c1e18d20cdc3f121163aac73841918322066c1bb4927a0361cfa006c00d1d2519a6006866892470034979490d801a488a47fc00d248923f6006923291ef00347c948f1801a3eb2470c00d23f5069e00681a691af003480548d3801a2fb2125c00d04950876006821c9187003490a48bf801a482a14dc00d053522ee00691ca915700348d0486d801a405a434c00d2281210e0068f0e9023003478840c7801a031a165c00d05951fc60068f868ef300347bb4661801a1982010c00d00411da602981c300fd1d1e228930a8bc71a3402a80290bc6094c3a383a501091d1e33390310f31178e02a866700521f3c3e98f35072a08cc1d580848aef01543d586488ab7045c2ad418b8aee062a0efc1df0996178c27d84ef0b291c962b88f3c8dff151c37bc61321891bc60148053010907560a081d500761fba347c87d0dfd197e33986d48cb740cc408931a8c930154986450d80aa00a443a930d090a0b340888d3489131aac24444af8a6a39da22ec3a71351116e29f8f3a88b330441f44457883648f21c2c3e307b60d6a1bbc00d0192483a0dcc00d01a221b200acb61002904be015916f0105041e0048fc480f7300c2db8c00803f1bf4966401b801a44845f6401597f62ff42dc8a9a801b143400a800d11c1005645d8107002a4cfc1bb8638802b006c00a400d870a192400f85f91d521c94006877d12f636a200fc01f001a01ec3be868e803722ec3108107070a202441486390c6a006c8cd9334803f041c45d8629070a007c2eb81b9025e188431a837790aa202c00ac337002908be20683f1085d04be1c2801f0bb2461c08388bb0a1a005449789270a72) (ReplayFast.packedGroup 6 0x123498d915f1b0a132c6c840759a9a00b403a8da304d2356c3a98d910996361437591831b3d01d603a8d910ea63f9203ac1df005b009c74d8da70e9e009c74d8da7005a3494342857100e900b66ad802d1a6e09a46a6402d9ab6009c74d8da700ea353413d8c4900aa1a3403f80270092309c0f185710cfa367c08b802d09fe13bc27d814119263ddc67f823122b235e47e987c280ff009c6138d4d04f6312425a84a1096636446bc8d8503c615c427784fb1eed01d63a68d90805b01242b8872502ea0d2c27f84fb0405009e03f8d5b005a365c7fc818d00ea35e403f8d5b004e00b46cb8ce9057a15bc624868509424c7c3e28d24831b01d46bc807f1ab6009c0168d9719d2123426884cb1892361402b931f0f2e3da423d874f0a36369c6d58da3056615da03ac07f1ab6009c0168d97097601d469286850ade3fe209ed31919fd01d6013807f1ab600b46cb80752016312203ac07500fe356c0168d97027a34dc33385e2827b009c25d8f1280eb01fc6ad80271a9a00b46cb8ce90d161a343448d791a6e368c25d826320ae01d413582e31a4a33fc2c28c4910d63d8402981bd027a0d940c6407f9a9a00b46cb8f371a9a01fc31e41df89963eb203fcce9065e3494351891b1892015403f8007000a011464981df1b4e442c3e187c90f9a0e5412886491ffa0b3408881091961077e03f804519260cbc69286a31236312402a802719d2309c15d931b0de236140ef8cfe8577009c2b7802d1b2e33a401987991e6a1214118829f0b5e367a03fc32f1a4a00b46cb86a31236312402a8ce90066009c612807f19260aec6d386810ade11d425d84cb1af2361440c855b0f564c6a15dc05519d2009c88587c9072a192498d81111b0a132c2a1407f865e34940168d970d46246c62480551a9a33a44e88da722161f0c3e487cd072a094432482cd022236ac22082bb1b3e1bac03f49d1805a365c6748033004e1a042b7847509fe12ec6c28d790232156c658491b84f63532351c32f1a4a3534333827b1891199e246802d1b2e091c0138d4d00aa12842598d791b0a199c0038005008a456c6498f7d0f861f3412882cd2082246a333c4fd1b3e199c15384ff1925199e27e8d9f005a365c6748033004e309c24287c30f9a094416686670dce368a333c6a30dca120c32285971dc10cbe1398d4c822f1bac6c240279a9a27446ad8781005a365c6a689d11ab63cdc6c88117189233a40138c250cce3fc469b805520520cbc3cc879702fe3cd43e681e70466094c1948365078611046d54ff19a9a27447f2c2691ab53eb63748d849e6f1a3431e49d1805a3eb46cb478184e6349231ec2691a6d0cce0938d8500b632c208bc1171b21084e7898d36822f35340168f951b2d03ce084821325210206177918080ff13fc6c2402d9a9a27446748781010200b46c28cb1022e009c028827d04ee09b46ad8d251a6e40cc199807f0f3203cc79a8cff0466131431e8d790ab7126c2ad402d89fe09f46498d5b005a09fc624903304ee3edc69240818102274613f8c48810336443c08cb119d201e40288027039609f413b8d5b03de34941998fb71b0a24e425880811e6e1e646bc8f35097a08cc4e8866b1fea04d27dbccb100a213fc64993270f323cd47bec2311fe13cde02880810f2e3da4807826d1a6d1e063c0806d1a6e054466e47818f023376692881d84ee35323c0cce90f0234dc3d8c26d1a991e066a6827f189220746bc84bd0f0219b426085851b463614348827d1ab63cdc3d884b11f6e33fa40ecd4d00660ae46c2812b099a150a267c27d1ab50ae66a6827f1892207424d8111024a19248b58c930f32368c79a82e7203e08c46cf41519a9a09fc62480290cee0014035806f19fe35e42c48d91099e3c0415c847519d2369c2ac81bd027a054240ecd4d0232365c13f8c4904fa356c40e848d093612c46bc8d910f0219b4780859d0b0a368c6748cdd19fd207608c8d971a9a09fc624827d1ab640cc0148055010a1e643cb8f350f9a3da48248da71fca33a474d84bd1af220748368f7d015e40c27f2c1191b2e353413e8d5b04fe31240148055206602143cb8f690f323cd419982330c7a19ac42f8d9f059a3f7c6bc8f7d0a363f9279bcd4d04fe31240148055206602143cb8f690b0a3dec79b8d78a067073c0e48d911e0233a2818c2cd0a36324c6d19159203e367a08cc1191926142c2bbc6eb1b3d04660738c25202e312425981190dd215da813cf951b21405e6a6827b1ab61d4c6c8900b857a3fe63a78da69feb142c6cf4ff189fa367a7f2d01f1b45075634b806103aa1f3c40d8253231a3dea7e2c83320793ede2ce8d909f5b1d4c6c84f9584f63e4e3a98d5a8cb7196c3cd8c931f0f0034674450983ea18a42a58509213921ce308871310e63bba4a9c219042e17e44a94ee188ea13ec2778ee09eef414c2ef4009801200140da4edf89aa1792749c3f71dbe1d8a6d7c40d1d3a3a4c97849978c52265a68dc3f11b5d0dd61f68374997f108465f499b8822346a22ec3ed08b90b6e1ef82da932f067c96849358c56266a24cc009132d0d3620a893483af075c1a6405b8932016a7a2c6751f4d0a6e1f0829a9daf1b448214ed583ee497a198c3f306613af6153924086db103c1b64eb7991247723d5c0550f550df620e837c87cb0f34929421da05a0872158c1f90561))) (q (q (ReplayFast.packedGroup 6 0x184c45891b900b500ae02888a700ae01fc041802b0d9e226473d888e8107103422c889280ff08ac112835b111e07d40b788b1117a3e6202dc8a1246e39ec44c4057845200641eb80130016014402b805b11e2228444c86cf0622192c32c86d5114e08ac6ab802b07360e9c20688a5111a0b84449405b844e229a02bc051114e100c113405180a210fc029c6590c960c2436a88990d9e308c488405180a20fe484340518cb2192c18486d511321b3c325865d0e42366c736402d87fa07d4488402b9d5a2282014c6111301009e12088fc800300a46cb80271ad600042568c4901e600ac6ad8001091a009c6b580291b2e12946c284931af2044c2568c4900d212a46c88d4d1e2604c469b81e119d23d843e187cd207604f2015c0291b2e009c6b58001095a246c6244001804e35ac0148d9700b6312401591690052009c02d802d0002138c26f8d851ad631240158d97264a32c4037805100aa34dc355805280a300a4016802700b6000426f84e3189201446ad8d6b1b2e4c7467f859d005636149928cb1010a4c6c0dd81c9192606c47c3405180b6312401480011a9a04646c28d970dd2368c028879900fe1e02028c029005a009c02d800109be36146a68d6b189200ac041931b1272324c03790048003353402d8c490052365c0938051101e205c3e687891b56000408b8d5a8003016c62480011af2015c0138d6b0056049c04281bb0052365c3458051101e3da48b18585005a13842f0931f0e9e33a42b98da680a300a46cb805b1892009c8338d6a8003353401680291b2e12fc6c880011e6e3e4a000c02d097e36446a680271ad6016c624802b0052365c00087cf0fa620cc1ca8fdd0ea6172c6ad81190109000601684bf1b2200a46cb805b18921d346d38d4d00a232c4095806f024e054464980010376073c0e281cb1ab633fc674811906a209a40a08d3710ea094c16683650212042c6998007042a16840bc91430e4d05466a6805b189200a46cb90511fc2147469b4127804e35ac02d8c49005600a48b48d9680a300b425f8d910052365c0138d6b00b63124015904f00b631240148d97004e35ac0288d4d102e1e743c49059039e356c6d5811784e609a42208d250a1a34da03acd630435014e0298f090b3a33fa02dcd4d0052365c02d8d9f022e00b401481511b2d016e01680291b2e062c13a8d25031a368c1358d3700ea00a46cb80271ad600b40de8da70e9a15746c88ce9098e35e402d81d51962049c7e89178837b009c6b5867b1dda0a7c778418d8052365c01686e9031736140a8c4d7204d044e0148d970d1a084a016c0291b2e009c6b5802d189200ac8b38d4d0f9e1e640168c49004e35ac0148d970cca044c6c8874d0ea6369c6ad8dab1e6e110408c9059031606ec674835104d20f0c8178d368233015431e41138f32009c6b5802d189200ac08981bb010a015402980571a6e33fc2448d7882271e640138d6b005a312401580291b2e1abc0898d790232368c3748d850bca167467f80530096020a08cc0271ad600b4624802b0052365c3368cb100a24c94041804b1b09044e40d802d1892458c2c285e4805b3534016826b1a6d00b601680f39a4a09d46a6402d8052365c6a6802d1af201fc3e7827b1f2a356c6c88fc7027901fe0138d6b006e00a48b38d9680eb009c6b58037005245946cb402d9a9a009c6b580370052365c332827b1ab600b440d881f1e6a1f54119839f1fb100b66a680291b2e00b40988332805b3dec2c280291b2e35340138d6b1f2a364413d8d5b006e00b48b387ce805b00a46cb8fd91f8e0d9467f81dd130500a601680291ab609f46a640298052337202fc06b01e60e1a014c0271ad6017c01487b11a6e01540138d6b00be1e6c6748399005601e48af9323010a020c6c88cff037605042628d7900ea361449c865b001606c43f7858510363dea03ac0271ad619c426a8075046641241948da71d3e15cc89b40758f92205481e405f804e35ac015848d092a12ac2538d791b22361434e84c519fe3a7c6d390490f920e543b4804b8222150a014cfc50f31009e0148d97004e00b6624827f1a9900a601390171891009e0138d25005a20746cb4027804e00b46cb8f011b22012c6bc84bd209a34dc8258cff038a00a40a88f2e805300a402f8fb71b09017e013802d1b2e012c6bc904d1a6e353402a84bd1d36369c0148f011b2212c404287991e6a4124267404b809634dc01687b11b2d012e013802d1b2e3c046c8849f005219dc0248c270b121a5c67f804b1b0a13fc26684fd09de324c23a8d9f0ad619ac11882a722b21f0c04f8f6303761f341b28111022641b465882cd042a0e1a025c029004e00b46cb8f011b22162434b8cff0ab632c403582b8805b00b403a8d36805b00b424680270d1a012c03f87990f2e3cd47b484670232132c25c84ff09fa36446bc8c931b3e017c1188cff03ae349208cc04b02320cbc69241199b0a01fc3cb87cd10ea0b343cc8f35009601e401484850232353414f86eb1b56367c220850b026a0c4203fc055005a123403c802700fe34940148649010a06ec0c684cb1b22071467f81410092119c27f84fb10ba3d720c6cd85023224e203fc32f009700b424680271ab6178c6a68d25009601fc64982b722763fe2025c0270f2e1f347e3874f19fe369c0a0913b1cf6012a03fc02500aa) (ReplayFast.packedGroup 6 0x17dc4de8377205a25fa2fbc8611e2a26844b0840d0d92200474291e51369161e2bb902d03fe161c4bf45e38846070410b45df8c26133a2c3c45508a218b42138fd103c605fc914858d221220d463a89bc8aef188c4da4377889e115422986130e320dda2aec0cd083f075c7e8406d80da2364308841e8a530ea4475441f91b2114422a841f0e52162c41b884d0c3a18c429988ce883f16142ae88cb0a5205fc0d98427083d14a646c861d08aa11442bb858d031214a22aec8d90c3a108420f855d097623022bbc45508a620d43fb81f10a533f44460441f91b2187422a845108a61634244883903e21e3c460862d23a23a4436b80e70a52233a134c4cd083e185c10b8e910342180c0dc82690b8d133607d912c8977115422981f1204901b6266818500da157446f44638c22082e1f880f280db13340c2820b0c3a118c2c2806d0aee113c22a84530c220fc481280f30976305c60e81bf0ae230322bbc17f1fa224aa286c61119223bba079c45508a625a41e8902480db0ff40c2817f00da10d430b8587126d01b60bf818501e6434c03640f387fa05b4020893704061064079406d82fe06141fe8429030e18740368ee5126e249430b8f971dea033401085770a1a18e22bbc45508a22124413858b0e520ed488d406d88a2114c073806d042622cc4d785350aee18e2036c17f002201bc03685df02f238fc4c345df889e11446af85711ae1143649590d30a7e2252266c20b08a2115430e858d106e2134607434b8a1a404a105c463122626f42ef8941099a18940c2834b134220ec3e090d31172082c07789b48bbf18b4213821d080625848dc897f0b4226841d38fd102fe115422886cf08663a4c40085e92381171e09e8fe88b5f180c134450d81f614322d0c3fd083208722c4c063117112ee2278451183a306425d8c168b0f10640798f208adf052c854455f839a25fa231c46308aa11442b789130abe237a25dc4bb0bbd15de41185228adf184c2ac858508aa114c26785e10ade307430e90248adf25fc200806309ea22e22b5c3951341157e30e892d1092209c2c6855d82fe3f4215cc45508a20ae21c0c44f08aa0e0227dc4e9025512de359844f08a212dc27d853d1159122622a84510911156e7af86b88a5b404c3368de28a3b40b48dc88d08a371424884450d81ee04f485444fb889e1144359852f096d13be0a8802108e615ea0bec189236e05f42c644e189ea133c200897c89a316a43538362899f113c22a90930e321db2242c0ef09090ae615c905e899b18941a5817d25ad12f60068434897311bc89e44b383561cf493c44a9839a25e2252c31b076643ba244c2b9106a1632242c45108a6189c793820e88f7202c19b44638c4a07c422a84530b72329c231447583e2115422985f70f820832231c835069511661d68e5c88771c4472f43c9814a079a1cac44f08aa1c44309876d0a0d0e0638886130abd0dde842883c8697115422881850b190cce3159098865f0fe47bc42e186e2027a165c0f1081614d430f87e51e7612bc1e490d710910af60e0821e85770ea475142b988a611543fb42b7883a440a153c5c721261bdc44385f11052197a13dc3a3074a0e7c542426b87e23aca134c1b9203202e2125c0610922161c7e6846284570bf483a4127806e049a114c3290e261c8c6ac42279a6a2f52065c02102e605e406591768017002c6b7400d80160032049c00b012506460058190844b002c4c9421d801626ea0dcc00b0371085600583768037002c00d4213801619a20f1c00b12450786005890c83bf002c47041a78016069a0ebc00b11ad075600588d2839b002c12541cb801608720e0c00b118506f600588ba8363002c76a418d801622aa0c5c00b10d105460058842827b002c40840c78016031a098c00b059504ae00586608043002c010412788c619c481a410f80ba3f6a079c5f9043500b60e081cd1a05007630885cd0c3e14b4850400b801600b400e40858efa384a009c5410275002e005801311f100760058fec802700741fd89628017002c187801280ff30847a5401380fe263c00586590ca6004c49489bf0dca259c36f830b129d004e042801280331b3c0794013840e01fc4c786590ca6004c00c86e512ce043c74b41198a663cea08bc5330dbe03d43f28e2a810b0c14005407f810a002c03f893f081a0fc421888011d0a23b4182896c80ff01fc47c8e7b07e210c44018e8b022e4cf4990853312a9045e990891680ff002c206807f12620c0430f85332622245a089c8291cf103ce29986111d190216005877d1201020e20084f480ff102c206891c80b7184425740538a7e4c42028c611212a424a015c3ff2035002e00582fd00a6089c028802b0032259c4cf9315188224a2029ce7b00170144188805300b60b3400582290026006403f86cf0106241c47840838c96197439089471b5101fe32586590daa368202dc0510ef9015e44188890fd6202c865405391f2014602883fb07fa10fc32586590daa238c6d0405192221964325805118460c2436a405183ee01443678309122d0146181802b00a219743258659040e194c60980ed18162442028c96d0a7e18849888309128900ae0158051114e10ec029405180560e64028840908161034452889d1126404c7e8862d05ce0e0467a405187e210b44018e8b044e39ec44c86cf239a)) (q (ReplayFast.packedGroup 6 0x3c09e84811aa1003e314800f09da3c5c7e48d0f08da08920b6c06d009223642e989ad0c52244c0fa86170a96182c15c816d000e02dc10542b98c523d6a10fc06d122601242d981e70b1103ce20c862b01e636220bec62b0316087a036c61100da240c299861f00da0ae473c86d70dbe212442588e91dfa3a2c212817d01ce0f2a1e8c3ed1d610f2e036845508a64c843fd88e507a20f2c44b8d2f1122116c47d42b98a660ae206fc0cd01be008210ec4670a8215e4288416d8c2e06a40c5813d097101b6024821d00da185c2e8816d0b9a16ec466922b11a905b603691b90c2216cc22a8453119217342dd8eef119a235443e816d118207c4744406d8ba201b21cac6cf1d250ae673c8823091108760248395057243e410e86210b8a24da10ed0f90376184422a84530b8a14744bc8937043a3bba15cc5bb05710e5678a886122120e544a885092336266445484078c3a014a1cac20107d6058c30885b308aa114c1ca81f10c42103423a87fb02fe20048a481e8872b146c10083d7221207fc06685bb127618b40eb821a82af080488483d907ae03440628156870342a406c861903fe054c2d742b98b8a26e2114c39b04d508760f887f883cf058481c90eb0372067404581e682db18ac2a5815b02da082c8a1818b00421204199420b8c56152c30b81f50432255c7fb818a80db17144684049841601b4024421787320e8c1d483ad131225fc8ae88d8839b18a42a584270316474410f92790b62175433640f3801a086a024c04913821844079899908360ae449d862d0b4232244dc84cf039a25f2079c9c10c220ae425d89c1072a26e429491b912f9012610b82b9042e08740798fd12026012405780df031501261c0804904523fa445943818c52109c64490131fa2012400682291166152c8a1813c845301241ca8ef71151012687c8fd1035606a40d19013037203dc2fb85c70c22012498b81fd08020f0c1c088d112f20eac1144381872a133c4b84049889e11440a5804902d61c8c1c087111c821674719438191a2261c4bc83ab218503ce3088895070224ac1f88395126e466c49988c10c3e0eb40794381a1a6225210ec217080e087429f84a9124246e449b83810ad2220c9908e7b123112a63088eef090b3324443421d8c220874777888708c720a444f421d884e18a4231848507fa087464484a8890b184431481f508aa114c4b889950a9605bc8e789910c3e12bc812884b07963a2c91684f688c70e04417884b113d0e46213873d0721101e3148217072a14a4203839907460eb4231873d084212143d689211d422322242c1ab033e2302231c96f2372261a203c39508c6187c203880310123a2c4148ef30c721c2c29d89af24062692203c3f1085218a4758842f080e121439e8984890b1df43bb4217890a26842b589bd042e25041a588b900c625fc38983a9086620143c685230ead085e242855f136a17a44d083f1081a158445c821711b20eb4656818312e626222b0c40d01de018c107897f1d0a0ea4445455f890a15ac4de89a107e2157c4a0840d0ac222e4031897f07523ad22b0c4851342103430b91b920ee25fc91b89608abf12142b589bd0a9618a42af88b91fa206a40d190130372450c2e3455f9342018c4bf89590a471ca491d44b7a4523bda242c41b0c521144229855f128215842f48613137a434c45c89b50a6e03bc24290610a4610440bf88251312208439e84b71f9217544d645618c52106c2af894103e211542298561137a46e44bf85779dde138643e84e10ff515861c087110ad2220c9708e7b12c1157e1fe821d191226f430984cf0abd138631389b4842f466c8168216897724ec45a834b09c226e2244c45108a6187c29043778aa6068c0ac8ed8841715dc489820b11be188425d42b98c421582105c903041614cc489420b922618e44248efd2026039c481817d88a2114c30f852280db1154228806d06ee244c30e858702fa23ec15c88df08323f440bf858d041620d41e58e8b12261d8438988ef1cfa0c2499088e485730ddc0be88fb083607c42c389130c3a01b422a8453041605fc0c488f5076e0ae43fd872910fa1eb477788ee84170ddc2c389130c3a12220bec37712261874301817d11ea161c210840d08aa114488c8635041605fc4248399104e162c39485de8c070ddc46f83771226187422a845108a63f44809890302fe039c2c688390f1e14cc29145df8f5a0ea4477458786ee15de3088912842f15dc4de415782ae17dc0eb82168aef177c4bf455d8bee254a1bbc06d0c3215748cd80d91d5242a40ff81530b5e161c4a08577137a25fc0f883768b0f052c30185868b5f080c1eb85f7042e255c0ca85af03ad17de07d80f70041161e22a89370dee24822aec06d0b0e18742ae856183e217da2aec56110c2161c30e855d12560fc4325455d83fe157488445618ac222cc81685df114515862c3861d0c7a18642b08937205a07fc4bc83f50c9626542ae8ef48c97184422a8453204a0f447aa45618b0e18f4308861d0c32113c22a845108a639ec81681ff0c96177c4b889211e423bd40a580cd0ac225da325c61108aa114c60784cf204a21544a483d10c93202c36445618ac2075c29a882d1dca3bf407385228c7b180c2c3417d88aa11440be460383e218742fbc45308aa18448124587917215dc2c3894103e2) (ReplayFast.packedGroup 6 0x2e34029861f17e9072e0e58223091215e40318bc517be1c4c2bb8291251e2c622bcc4890c8215e4344c58d0a4519062448e7b0c81088e20c80070c5a48a477b822307f64aec20c862d24523bdc184822389122c441118ae0839712245dc8b031cf6072a342c3f709711a0620d867d86123e0233dc7050ccb193c32a912e8cbb05840f4464195c24c5455f4223804a2b42007c00f0445180e007870e8b5f003c3c34527801e1902273c00f0efd000e007800288df11bc2bf437d881a102c59c43438d661d62198c6c725790c7626d86a72011072e5c68bf5004b1b7c0788faa800f0094003816d0911032e74591cd01963db20d8c3f1081610ac40192f10d9e0a448d280cb8bde0cc2012c0070912072c0128a9907e214fc0658a7f154a187c23a8f0714e21b1c14981b0804b122429f88af0396001c012837c8187103c3df402589122fd430f8535004a16bc5c6829301862f3c1fa8f070d8e06c617e91c68187108c91f8293080607dc8f4802b07d218b407191c50c3246cc74c8343063a070416484eb09d23b0436988f700e206c2012c48917ea14d430f8bb901e2016c424884f1dfa1e942d788dd0242009403e86df0cba14942938f7b09ce206c3d080c28b5f187c02942cb8dbe0b2a0e5c1cb14a9032e30883f10a7e032c25441cb800e12241be81f7039618445818b1107e2187c02d805308b62154568840910162be42198ebb074e2bba0e5c0070396122225ec1bd23a1072e3088b0315c20fc429f84a90033187c588400786fa001c05a8b18800f0df40fb8489000e18b400c853f14aa16845528aa90692187c02881cb1515032e30f8aa48033006405ac3fd20263f4477b861909790066244801905fe14742d7401989122c4430f8602802f0fdc00c400786fa1224332853f14aa404c073862d083232247e883fd14fe07dc552886324521b7c4328007002e02d437c931714e2406c06546658c5a106433285a11f66218a332c665091216be30885af0a7e186a332c665091119a623385e50af91996570853f25f6212c4278e8b0f4a219c9908ad10cca2c42333c7550dce1d72332c6df01e21bd409086ad00f20eec4d846618ba20eac439465fa3d2249a32ec05b01e221243ee82d68cb73bbc5ec465185fe14761dd8f8286fb12241be851d155a2ff45b2806317be1034328863d90023a148f28c068a3b0df424486110c7a188428e840d0cb30fc422d4653874236ca28ec48906fa18f428e8b8d0c9739ec581451d87ee2c0c28e86210c22212c74584b91dde2fe48dc8bce8c7b2d4c2af8a648b1b187c5ae455f8a7e22ba28ec05b17e90df6244837d155a018c5ef83f50abe105c1d587130b160fec1498b1903ea14741f4888306261fac961833b1812052c7c6458b80c62f7c3898b9b0d9e0c0c786455f8abe15de5cd8e7b1631157e5e2848900c62f7c14892b316310df6244858b0b1a18f473d86210912157c24483030c2218f40fa8621082e0d3c2bb805306fa2e1231ec6210c7a0bfc308853f0c6e212c7458eef15de295481f857715f118f6310860380a62b422efc3490bc2350a2d7ceef15dd1636244858b14ca184429f92fb17da212c8468b448b1712242c5858d1cf615e22c6d31515c1162e532853f157e162c1848a650c22174497d8d431096178474591b91dde2d122c5c53f11ce2ca228ec71307ea38a43af8b9b0d8e038c46d437d8c4214fc02983fd075e1474149837d01ce24bc2c4c6c7238d161e12b8c8501ce3e722bcc621262a014c5b84577830614fc3d1456b835e14fc4c545618ba24be22afc05314e1148e0298b288a3b2df428dc6111f36342a288c89b24ca0d32276c415076a0d3a191c3231e9d13862f08d9289131224522861f147d12ee1fd901b075e06f4121921a891312ec5224395875a0e520a2c1450911133e1d68968897728fc4f584751cf6283225cd08b1df238c2254c40b1e75122603881b488eb14cc988442f9d0a10ba236c4130a6603d4903442f9002212443e842f181e1d4477944638e163fca22ac17f1135114e8848c0888a311ac89a421f8d4e087a227c46310110f2e11281cc85731cf444d421f9e12122c0378ec0842f0a640d3420b88421cdc3bd406d8aa21c22024c6df082643ca007c06d04162684036800f137a01242e489ad0b96236448985b3042e25fc0b083bd0c75085e036800f137a184c02485b71382172c46c90f9128207c422a84530aed082e036800f137a184c02485b71382172c46c90f9128207c422a845309c2141a007c06d1226012400789c10b822364430919b117205b63be815e801f01b4489861703ea01242d9854b0c52182c0079247213a1a0410f87211f4e193c89185a7033a3c7c0368913001e058c30b922a801f01b4314891303ea185c2a5860b009216cc0b68941001e1cf489189b502fe189c10589a1081a085c1f88cac841701b402485b30a96003c39e8629122607d430b860b224606b410584eb0279003e036816d128207c402488d90ba626b4314891303ea185c2a5860b0b6626242088183074a003c1fe841b0416052c0b7897f062a1c4c1fa833b0fce1fb43fa87bf051e1ca41f491230b4e120478c420b80da3e34489400f80da236402485d3135a244c30b922b00da23640b6894113120e940c180490ba626b4314891303ea185c2a5860b0b66113c228816f0786))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f2a31dc0ed01e229820dfccef1baa06fc6834551858e19fc16043599e861b42172c70707d10b762a88707236204aa164cee90ec9090e0d183268127024c73d89e306b2024c73d89e310ea024c73d89e30efa024c73d8243059220646c942c98b8a2c02121c10b048632ca15ec62b03320af2161c9651cf1090e121883d169d090e07780f11661024e3be863b25b20b7431d877d012630a441a88bf05260ffc14f866304861b4c16187f90592033c693848d18520ca42c282e505c623dc69c84811af63dec358881a8ff30ffc76347798ef2403231dc63b05ba18443be88350baa16cc7a887f9103320647eb4835946e4b1a416c169253918ee41a82dd012643e43be8d930c7605a494e8a37105918ee0858093106a40e416e8a39077e18ec054816503da06743ce483585ba024c14f877d1b26153c3d885c5091a119c11b8d6d1102349a114c76704511e8638e87a085bb0b741acc54b0ab2024c194829f0efa20d490184671ada08d42ea929b06b2349a448d14b015241ea43ac0930a7e1df47678d8690b3141c5ad471f8da239a216ec0931cf61c7c16e853510b22af42e288eb115e0e8c52384a515690b76049887508460a4c0fb83ff2026021c91f81030202070401380e105ba0b0243ac71f0c3e024c73d88911c6221544058875086522461658ade90eb0e641d1839105962b5a38fce7b0e3e212c7458507161d21ae2e28abd035e2b7a38fc53f1cf6196e31c84b38b8a2c3a1e8c5cd0b8a2c22114ced70449024e73d822913c6024c435871f045239ec4ec840d250a2024414865a812721ac38f8875012617541148e7b0cb6215440583d10966278238fce7b0452279a049c22910ea39ec4f3861f012621aa32dc6111cf1024e1f6861113d2209444883a91c6225a4425884d079a1034204840b0fd21e3432d89d913c2277419c875b138618b480987150e7a06ac38f810105de08b435685d9126a024c14348918b8a27a2447d09311173be473c486b9cf6277c114ce7b045221aa42ece7b15cd08a629f8e7b0452222c44783a90866200474291fd10b9223e6d28aba91172bac55988598c22423a114c22910b2222a446c73d0725222e73d88750452187c1f8805b09722154576880b0a9617544458eb11f821cf457242299cf62bac3088eef0e26221c114882915ea18e42d985c509662c3a445ca4d227239c457248759cf621d44f18875146e39ec43a861111161884206863710aa202c94289de911739ec43a861113be27644f289e707da0ea42e6861f12d2102497448759cf620b429a853b160d21ae573885915fd21a62e68b5690bb2acc55d8859a1ee3be402d485187da3ae2421c60f160120f60768bb48b4f16ac2d3819d200d20ee80984d1833218ac2688fc0907319e435c48358a7e20b62a18f7e9033167c7e843c38bce206213dd139078609ec6ae48258e2e277a410c1f910b120660bb8cb70f5e33923cec79d019e00823d7c7af13d11fe640e87f90c6a212442588551d0a3a2c40587bf10320e8c117481d8c42187c4fd4819942a3d345184815852e0b1a043c293010d204620692848ff70e8c13547418e8235623fcca2b1452284c4fa80f519ad1f9632186470c8a0c9c7b247c58c423732170c6950ce20b8213dc7e504f61f123fbc5c5176d1f9613d87e48fdf06b40d280208fcb0eb41d48a828f93187c25c47c5951e0eac5e347c18d8a04aa3dfc9fd0a0e27da3d8c5c50ba22752153c9d314460a9c51e46d18da61b44095479d8f3a00823d5c29311e5158e3d4863889b71c442b1447f88fe1ad426d42bd88460af2153c14f054d1e8e8a28ed68f4311c4980479d8fe22a7a2fec5fd017119b6789866d1dcd1e6e1df82fd046e0244886478790aa202c942475d833a1d723c0c5d10b8a2a8a3bfc3e119121fc23b6c62b08463a4410d81a303811da636b872908ad1d760c980208ea317643a847538fe20fa23a8c021012644023a7c73d22351c962f886f68e1f0e747884709880642da378c1d504911ba61a4907f15591a2e313868a8dcf1724355c7170eb505160a282f08d4f000c3e944e186921382351c5350c711a362e28b9686ab0eb41aa468b87de3ae2344c6df1f5d199642a880b1ee505660fb83b1046e0c6c80d83852162321c14a81590041196e38b814f249101d60c7815300e918f6323901088a70fec18492ba885711cc2bf411f885610a408f442b8912047c229842b16ca10341f8863d0861114e229842b023e122430883f10a7e4c4c55f44538856047c2448e7b08a510ae215877d256d114e229840d0d11114e30884530c8314fc99e4453a5e22ca2215c11f0c822f142158b6500fe301a215c641023e001c244806317be2f1420583f1084e18b47508b1917de0e6c21588031d1648a484984528c9711ac2894641a24a047c2448e7b0c81037620180dc8c832b841658b108bc707fc0f1458d9f6221422c5c0df1ded088e332832683970c241a7411f8396088c0038489023e162c0318bdf0e260bfc58c88610a471c8c6a5411f8c96047c3208b10823f122429f864b0bc6001c2448ef7205a02ec08f86210b19047e30885230c6e212c4278e8b0f4a196c077811e8bc7178c003464b87f63bac00346418c3e11d456845e38c323bdc0ff8f21019a054c0eb85e28af33e6c257422397fa122432582228aef12bc3db91c28447) (ReplayFast.packedGroup 6 0xa7241cc18d0bd64be20dcc73110e502567e884cd202606840dc80950bed20d630891cc8b8f1844418444d876a161a134c5d1075a26320c6c4110e6211320a4c187030a2d22068c4cd04d203dc0c685c7027a0f6406881b9034e0522418c61d16c120861d88caa90331874352c40b08fd0d367fd86e50d4a0d3240ac62d084e4862406c02b10c5030e0c380c280570a5401586f88ff30fec11b83af20451f961fd8237075e3dd23b2ce950ec9161e20d83030b0e247a3e5c77d1ccd1ebe184903e8edf3ccc8e84765a55247423a9d1990efa30b225dc42107fe0c6c0fa83e9052a46c41d78c87097623fc44d80711e7d19b614c866c8e2b16f44b4438586360ec411b835b222e411a046c0d706160ec411b8ecd070a0a540ef808d04ba42d2384c3e307b60d7a10bc21723751c1e0c387310b1d1c1618784ec8e03104c63b46f18a7218e2364c61125e11ad62a58c6c8d63188423f42798a6609e2343c95b1a151a0e6a3884a8cff10241d091d2871f095c883838f02fe38bc16d466d883a3de232ec0f901fa008200bc6df002d11f60c183a508f918ce30f86328bff14fc47344858a7e121499045fd8c3e1a122dcc5d10b8a29ba2d8d1b914f916ae1878e7e8b2b17442e685c51539133e8738d9282b30ffc0ac421d8c2a0872261c53f099d017630e84c2801f0174007457b8a7e28da1a9c353217115761de865c8a9f0ffc85e451d877e1c22282c5b5135111d630f8474865f105419745038b721dba278c065023d08ae149822a872f10741cb44df87761c8a1e7c3ef079d133e310892e8987183c4bd400f8d2a003a25fc3a51db511fe1f8861107a90f86308861f07e20f562e884ce878714cc57f43778c3e2cd21a8c80b04750b1630f8621169d0a9e1f884a884f317441d692ec8477102c364422987de3ac20c5c18b043508661f78f7082d7031c76640938c560ddc04980d1018a17dc0c58218812718ac1bb80950aba062c2fb8092812b10040b581fc81273a441f085fd12ad0196049809500ca420a0fcc6290e2a1cf426140658126025448a806501261c0404a41cd8baa3f22032c1cd03f2024c04a841705fe0a4c03283fb0c5233ec73d826507aa30542788351146e150c3368c1b227e11fc04341cd83f2024c04a861503ee152c17f829307f631b427584f107aa07320fcc093012a0bfc28e80650f620a9c30f85331cf614120f0c621097102863828752812b024c7c880950126078418483fb01410786049809503c210dc085809307760f0473d862b0436068c844823a83c30254049830907f6028404a8e7b012601941e083bb0a9e0f0c30a9089146e042c2a181e11af90286221841902150256049830907f642fc2818229014202543ce81f90152024c18483fb0c52106c2218e7f04f2137c39185d51e720b146a18d410ba221b2114c503045239ec049830907f618a420d885308863c0c73f8011000a08ee26f83510e4508a6049830907f6106c2218093061230441dd83c10a0618a426f87230a9618543d18229050e1ad47a286e508ad08a61dd823b0d0608a425f44df9cf6019490187af02ee137a282c9df00a227a2281c0930612019451b85431a81137e7b78ce6897f18fc22b426587f60bfc14983d5101a105c69788310a0a1a9413292c5097e04aa1a8d203253a0d440b944c788d6137a032c09300ca3e4225fc29724410be67fd82f885cb0a4c1ea8293101a09640ea92c50f3901960498065122a0b92192c6290ece16c2172c09300ca1c04049806505fe30441fd82ff082e33ec281829305ca42ac19f91e90da61bc416042e587f6021c17f84170a0618a414982e5101a0f54114845703aa0c94282847f0b6216ac336806f097e131c7c48fc28a0b20c412c879c8a070a4c1ea876c89e3203411444c385de0e4a23fc06b1e310b1627884f305890f767ea83dc815718a438a40778bf64c02032c09307f60c2403b90ba807f152c01f8065015500fe01f803b0af50f7640a86e480cb0194034909885bb0a2c7af817a856b3bbc56a417b851620e4141411585160f741414077822a01dc2ea870680ef045435880930782179c26b8437061205ec08592df0a0a18a418483c10bce135c96f84f301c2140c26a843707760ed41fd88210f3a01dc3918519045208ec3434077904212fc26b8c110b2a182c3f280770d4a0b720bdc3fb0c563624644821b034648a484487f103c2140416341159cf6024c21b83bb07821d942a581150a864a6c0bd810b211218ac393821a82f7024c18483c10eca04542a1854b25360ed46c4817b012a130c78b8d8a82f7152c94d861508ce4b7c27980e10bfe31b208ac7650a96024c21b83b507820c241fd87cb02f6042c08a8eff012a0284140920308ce4a6c3ce814308fe17fc8d886e50cfe0ad429f8e048f97024c21b83c106121f2c844810b0c56322491480ab1f851f2e3b2854b01260f0418481151dfe0384055806500d2362a3b2c76502161d943588093086e0eec1da830907f607dc315886324520a5405b82e5058e140430547658d6214ac73d809307820c246c486111a8639ac310863710923a1443547078a861ac20bdc30907f618ac0bd46b181260c24358417b9b12086c0d1817b014209e43bf818b015e0b020bdc30902f51ac629f8d4083c3106431581f70436078405b85948c0f181c172467f83f2)) (q (ReplayFast.packedGroup 6 0x3c84079820282b32b5473d8726805310a444c862d0052056421481f706720e84854834b0c323f443be81a102823d5c7eb86a10c7e4a2c37243a19176293219cc15900520684214877d1eae2bac73d834b16f2144c5eb87230bc21b3c23041a188521df40d0429d87460f8213dc47308e20f2a0d0c42904f500a60ac8029053a020c52585d1085218441f8833915c2187493083a10972212c56b8adf1d16068430a883515ba1b1c26685150a821df456d85e51e5211e4728433987e2184419c8ad708120f5430f8adc86af17442dd8a7e85f311d4534402982b200a414ec42911310a162998b0e8053020c213842903ee1df47ab8fd70d420a74014863f07221cfc18d83568053020c1d682f908521df47eb872908160fc445780290dd60a1217cc5d10b76295214ec4290efa3f5c3948f57010618b4213840b03ee077c17c83f10c220e441d6907d13021b3c56741df81b63f5c7ab86a10e6a1b449964009812a077c316842719123f4400488fd202610048dc8db5053a334a325c5bb0b8a2c522a7d1330766065c266854e8bef170c37842f99e7213a417c43919492005c529435b8a8203ec2fb82150c9506860d0815c86730ec41c84295852a2a7a134c71f0255056619c8159142218b41348a7521f23a841ad426982b20ce430882690c3e2e8a0acc33902b22244032811f0c3a0fc425c8a1923722772448c159067216c65008475142d056619c85b109e218742dd84270c5a224491783f1181e21544058eb1120a0562448c5b109e216ec30e83ff00ca0fc425c8c0f10962154745880b1de63ac4385889115be425c56b45b1884e18b4460922f07e2230c29a861f115e12e42d848c394f60eb421988031d16141c8dc8bbe91832b0c23a8adc82b3056453b482b89e2280a1f0c7311e790ce61f0833907e2184420584270c5a288c30f83d50972272c512882b13bd0ce619c843b90aa202c7a5433987c2102c308833924c243e408f43398c22498408f84af150e134c21d83390e162f5c9018bd2917f498408f48bd8c3e14cc25448bb8a6622ba45cc6111eaa0fbc4ed48b18b76047a448c1f711610b2e44885c511720b2c56648b9889e08ea448c2cb161d116601c8fa887c3116444892570816184421d91b9147a0f844ea489188b20fc4308840b08622024414843b24c2047c448833313d122463089261023e18ac0fb84272026218c05b8f390f6228f430f8c0e88b3116492b845908160fc421888091052184402d843b161e102c1f88431101220a43089261023e0cce0cc862b0bae3f2c448833288b322e422c48ad8c3a18441f888ac917346e445acfb31881116620583f1086220244148459000e18744598535212122ce23f8a5288b307dc31584272026218c05b8f390c2212bc5298459161d07ce0f985e51b2522c6213862d101b20347e848ad8b763d52393cb6708ea2e8a38ac61125e22de21adc11f17462e7429a8f4880bb08dc1ff835b208e052c385805c8c67052c8e245cf8a6a18ca1d0c61d08120fc430883a10e290ce62e78c8a80771c9c020803b02650a760fb837f053a0fa2146c339067608b40a5828d03de1ab42d9875a8eeb1c4c3ab886f10e2209c7458774914f104c851487f85360bca277c61509dd0cb6187832c8a273f543218eec865b144c1968bd1160a0e041a58a9b17f6140c38792a317f9144e1858305065a2d545dd8413171e2f440f886cf0522144c2bac3f51b95144e3ef851317ed0876233821d1ea50cb61858575137e0cb45bf857507e22ea42058af117b61b3c1a5901317ba039c309868910fe1d8a2bac305065a229a289c0f50d110876274851325260872196c30b065a22b418283a711620e04540857514e522c656983a7116215d62058f4b0aea200a458d1d9244a2a02456c32d137e10cc4018e8b212622b445881b106962e62458c34b178522b656981b115c50cb6185830511590cae14886cf065a0cac75e9054915b0fb43b8843110023a144568b73256a2caa456c771246d22ae30c9076865b439419688a9a4b20aaa27dc5131e8211c427d409b80d63cc48c4408f8136023c01048a797b62ea45e8807f168d04960929012914b002439346e983761ba20b9c00502e507a60f481e5014a17723b7c6e50edd145610a85148f2b15048ea46ab8b961aaa2c8c5bf0b211d2e18790be878f0f1c3ca46e98b821ba2329c4090ca507360e68f12809b3a3c11e8f5f0e9601321a1c5bf0685082e31f820a8a2b144c28a847309d6008210cc3ef0431228e882829502c9225e052907085ef0f8c18f82f68a9f03dc051816503c90e6e063889881970fc41cd80cb222905ae1d9889682ab0efc0aa40d78806037406b81fd112a054c32e415582d605542a748a1851e487c80640c798d203fc0c78195018e225224cc0a30616126244cc77d1131126686f83b904ae4534964817b0d6e006a062d0eb09324b3c95280c5113b022c01048998c5a109c9264897a32a0c6c754816108023354671416b86020a4c0b5489581460c140994893875243ea440c3a91ee105960aa8165004105ae3cd816a90eb075487e406d844a01b231dc63b14f603bc52d487387ea293226dc54709b521ae12080208433086486648538e22151c8684219a08a08620c5c62b03151486182907488ef11dc290483d9e3e0d8c7c7476583ea100c043429d8eca) (ReplayFast.packedGroup 6 0x4a040cd862103be0c9a15ac2b500ca13c48d991c506ae1874308814b0c6a21244258e85105e3a2c1a691b706ee0df426d8a7c86fb184463b83c50ec21c2c25d437789b62eba1a6c4db166d0ad60cd8621056a0c9e4e4805314d10ad60cd85d1064e05bc1a6800706de0ad4727870b0c22188431a8c7710960f14852436f830a174441c434d864e05bc2e8819b05ae4a7415a857b22523c3a193c5d10336188430892f90c6a0ad44248e8505ae001c8c983c50c421a1c25c8b6e85af07d419780ab20423bda15ac68716d1066e52d89f10bfe2c6a050c00901421df415a82d7033646cc52582bf075a35741bb847f08120ec4597419b8336296c53e8621061b0fc425c419b857e2cdc1f883ad033612e472e8b2f1ea218741be42d794f22cc42e8861125f22eac15a808d15b10ad61868d9d064e0ad420682d70d0e2b0a193cb3114f21a1c5b5430d85120ad420682bf05af1b2453442bf881a1ac215aca5b163618441ca428996621884092427787de183c7da42358a662b72111c6110a3d04965db8cb5097102868928065046e1df40f984e11a4e12342ac812708ce35b203acd6d046a08dc69340299cd61ec407787808013028403a8fd1202603dc0eb8029001201345cf91a3174e48945ce873102fe039c2dd8ba30c3e14cc30886311092212c426882724ee3a2c3c690c70b22199c5d28ba10e16059c2ed846e81270f544434075801200a40508125173e114c01480090142049456a8029001202840928b9f07fa106403a8b6723462e9c0fb92251fa2024c5ce83e90e6249cc19386cf0c7a367a092c1252346047c229902d0c3a277415f8ac2824b40b456c40a1801200a40508125173e06d68698ad4824b49fc0418ad8814300240508a110c2214fc53a85d125f612144258b671d1639ec15a40a18142002409281b5149504961fc8223000e18742de81b5024a1844418884910962134413882f0f661e3431683f9083207dc16b8adf04ee0a2456b42d78a8e136c383814b0ff22b5a144c31b0fca46c438e834d097909de30a8707136e12fc2a2814b0e160dbc3054125800e0494500861112b64982092c0070b7a0492111c06501e6077e2e885b1024b121456140a1801200a45cf8ad9024a047c30e8a79142a14fc97d884b105e0282092ca79142a1744032848516d5037625c8ade8143174430891b9176e12e426d86331969002606e80a1001200a41c08ae708a60e040ef40dd81ba028411183fb0e96002406e80a121a6088c1868239024a177a11cc0db061a404c07b862d084e44e40c58ea5257a026411c86d302760a1c2a0855a8447037405090d304ed07f69908ef91061049630a8fd10c5a109c4528eb7024a13a43b7864f23c5049631684270c2a0dbc75b40dd801200a442e828881430b5c09280090052037457383fb244a3f440c784270c5a322480981f7102a42241f480a104450376316842703ee037420180751d423224871877f014207f41f491d10c7e41aa16bc00905ae077a15fc5bb0a7e0afa16bc62d084e0494004802903ee3a847e8818f05120ff404983e90cf60c9a144cb77002e2f32092c009024a39ec4ef8125001239ec5268125001239ec1f084f10b8e213c43387a51092209c3ee84f10c2214fc2de861d15d603c436f82890bea048416b86f506121c1c03c82470d5a0a2c1da8ae487c30494004802910b90a5e3ea8526824b049413bc00903bd087e30e802a83bf2b1400b8aea824b18b40048029024a287c2d088b4824b00a4004862d024a2a1453583fd01e6168408f8a890c3a4c8429f8c1e824b18b421384b7001200a42ff8b768057014c56240098012013401540b7843e40548e8404d877e153c21390131d4a3f4407b81d70c5a32240b2809703de4b54092804c8127404c316842723ce3a5473a91d08057109c01592830056002487c81de8057002487c802b023e109c73e8fd102fe404c0739225077a18b40fb922f10c602dc04985bb05d2150c2bd8d7d0ace49bc13b8f8a812716ec308861d068a14fc1f086311092209c39890c7099a1b7c587402b801200a43168427245e1492004c427005200ac2d580090126077e1ff877d052d024e21385ab03bd002621385ab0126149480980f7084e18b46448008812749fc04985248b732bfc5648af30dbe14cc30f840f0d120f543f1447188e216020efc77d03bd0dbe302836e8ac72bfc56485fd1601149657f8017159114562a3870682eb08fc8f9402b805618b421381f702ea0194406436f8c2a19a42c04289836e208c2e741b78a6a03c42924175836a0fe4316842703ee404c7e8881510c62674844832f07d202dc75286f91e7205d40db82890a290d164ed801713cd0a260fb8815065e0dbc4ed41b78722404c0738fd10a7e17fc2dc85630c7201e44278867077606dc2cf91d100021b5c37a86ad05121d241a287408a2b271c00b89d286df0a444f4836f13c106d61fc862d084e07dc80980f31fa2322440a899d065e06d2266c82724ee3b24587402b8c5a109c0fb8fd110c600ac8924297884e07dc7ab8fd71ff61a8414b865e80570194015436f87ee103c1d284b920fa422c2f9872910fa22243fe91d10fba0dbc8d644619462014c5c443e195ea005c56343d590521ffc7408630879714d407887a90b9d0e8699089c6867314d4078912683434c844ed40f38c32))) (q (q (ReplayFast.packedGroup 6 0x149c2048a90800318ac10d84cf1b2600042ce8d7b0d2606d20d7c329002a047c3be81ae82e3152c0b841b58a861354265848d09ae36646b68c4b209e3f348b141af8c56108c7eb85d1099d02c631d8ea6802b077c30880150f6e498200ac15903be005405881af001206d40fe82411e9a294a0fec705036b09a44248e85036a291c8e489c2836b09a41d783f903fa05bc8118237036a21244258e851d1647241d041fd875e0c6c1fc861d0b0a0d240fe884910963a1441781b508264724106861113aa05fc26d889b029633520d7c1af016200540ef800921a60904527818da36e06247428849212249842f5862f031909068698a46835f02c40ef8159001209040d78e85109209a643690908483291c0da81af1d0a21248dc81fd8c3a16141a48c0e835f46dc0d789cc836b18744e2853f0b761844029863914b2212c8d991c5105e214c53140b183be00540ac80090a3e02c42de841b0c2220c40da884b075e3a2c9408241063618448e78d9d128602ec38592e113de0ce459241b58b0a06cc94181b5163e061c1d280e2836b18440fe40e39a0233e42208cf6816316f41fc86111062212c4178e8b264206d41d780b101c60e1455e40e38636106c1fc858503ea471407184bb2362144473786fd061209a2058c31b164e2abc26d81f50c32052c058901a836b18444188849104e16142f085bd036606d425e8b4b030e33f225ec5bd0c3a151c3838ab4836b18742de861110622124413884b1d164c8473d8b270a2a2c7a058c20519a61954058401583be05640048015036a149425e454f8b76088a292c40b115912f652f846d152906d640c8e7b0c221c0455b401583be05640048015036a2944205861125e229220dac6110e0212f200ac525036a104c30e8585002a153c8dc85268a9f16d411145278d9229ba00aca6d262214fc3089321139e221c6ce8829002a18d2292c1b50a3f184438041b58a3e297c0da8a588a3f184425ec83110962154745880b1e964c8459042c395a2005c58841df82b200240ef81b7097a18441618b1121a6047a25ec11f21a62afa237c51f13d106de0ef8583036e11bc81684bd02b1147e34289da897b01943088793068911be0db81df0b0611ba0cdc621033511be0ac80650c221e4c23689d30d0e28220dbc1df02b2002423781b6896f025c44e446f8b0611ba092c5d9024a15040528013027207b600681ec88df40b425e846f00ca12dc434446fa05a12f4032882d08de100a28ec48513b1142e42584cd9d16090225ed02d00ca12dc4fd8485164912de00b8aae836f077c0ac80090b0606da23fc47514c106de03281b7155e11be00b8aba85af0a442c69320836f186403282d708de29644f78b1f0a7e17441d283bb1aa627bc29f8639109e1e944248efd02162c942a1861f0dbe237407881b7134e02ec66184e50d8e4842237d1b91cd6005c24289fa88c7281c3428a3288ab1714505444f97e61a145c444038b8a2c9a1f0c80310123a2c41487bf0d4621621cac3f7058a12e21b7c60f157909069908aae83bf05640ef808304820dbc581811716210dbe0ac824103be020c1a68223022e104c2d98621116612cc3088e5f0a9605a4231434d82b20c9e2368afe857f0b0c57f42a795fe0a267a6853322510906004815903be020c55b8abb0c3e14cc30882a6836b08ec0aec94b1005056602e81588027029400940dd8b86022a050c0a32169022e30893210a72425202ec05d0b060024050805d0116057406e886107f213c4308926110923a148db884b1d1616ec4ee8ad7212e1c2c3b083c522562b7206ec4f100ca0ef4816861124c2212c41785bb0c420fe456f80dd064e136c1e2831b0296446466a845482bb0024050805d011618840ae8861158611d40298a168337256c31a415d82ba40b4561415d87ee12e40298a18824b1764729408ba05a2ac202ec0090142066c02e83950c42184414485b30b7617342e2812507fe2b642068d1b041a083c0bf80e7036a05a40ae82bf0766408c0f5824101161e7215fcae10a9605a44168ff3175a1c2c3fd41258c421844092840d25e22dc45b6882d16dd0496092834d105a2eca144c6110a3e2b620cdc05d072a18843089195233a0a2420683f109724bc45b7405d872a066c02e85bb03bf13c4892405d8c42184431a88491d0a077c1ff84f100ba0afc84b870b1b022b6215fc4f1236e2b5a02ec1df09e201941b7831b076601720efc621057e077a0cdc395033616ec2e2811f09e20c443be83e10fee190450c43e1a39e491c84e870b0a16384c3678b6b081a134a0cdc6210c2218d44258e8b02c210040cd83b321661c2c7798e7b03bd066e31086110c6a212c74593211cf618840ef819b14010e561ca8ab107ab10040b091f0872b2cc44f88ab1072a16ec2e685c516722ccc4168b36872b23ac24283a316362cbc1bec31b0a390dde0b281ee864f0c9c570436f864e047a1abc60f15bd0d362dd8bb8833723ac44f83a310aa202c0cd405d93ba2b7c29f805c864f2b7c4cd8ad6857f103431088b9089e0cda0dac5c515bd02860508a7500122cb40da8ba70d0e2d9c0508a75057e0fec0048b2d06de4b045ce41b5814229d415f8009165a16143438b67036a13c215fc0a114ea002459682bf173d0ad673c8b3483bf18443c5932116d5066e19b8baa814300240508583056a) (ReplayFast.packedGroup 6 0xefc051808f0192024420683f103b6303c2d981eb02fe10bc73940c9860a0efc18d825723ae097c96a802101f20a6429040918c221884048895b0c6a16cc0f5817f264221f4742820d082249845f24091970206345c6408f8002002c86780350efa152c2eb81691fe61c7438d862910e9002e01a800b0122023c07e40b9940e18446d64091909202447428001006a002c0b58861011e047c8db80b8811f023c00040919d0a000401a800b02d61884048840d011e047c8db8a050c221962047c3bf0bae023a048c001006a002c0b58861140e18440b2400b8122000401a807501921df400580fd9d0e047a064c03501920002048c001006a0244214877d01930ba40d4409192b621247428001077e18840488ac907f2161a048c611006a01d4000809110923a14005811f236e2b1a005c30302d2175c2a5862900163c2c608837a8017175c1df816907f2002c06480fd24de0d7c2be823f063e07543e040fd8606109438e871b03aa04ac17990810d8a096479540c983e61c6c38440358002061c1ea8001030e058420083bf027201d401a86110336155c08f861d0c6a212c74580c9264203f20cdc0c9006a01d4000819b044a03f40f3848513e9089600083bf030e16cc04741e780ea00d4064842901fa0f84114416b877e100418d91d7013a097c366802081fb27bc66f88ea819300d403a8bed01f903160f781e50b6648d2048c165140d023e81c816108023a6430c8205019a037c3ae8090806b00040c38425011e16cc01a84290efa032475481e702d617e43bb91e11df60efc06240c9830e023c01a84290efa22c400083bf084a058420090390c524b643bb86e11d3218641128205047e4abc06680df05d63f9a01ac08f0b6618840c38001006a032486781e71f7d03265f68274806b2fb401a408f844600040c3816121520324000818702c2100404783bf02730c6c66a8396819309ec000818702c242a431086110c6a212c7458849104e3a14000811f02720efc5f680c9171509ee13d84290c5200042128621030e18443be863525b21ddc42586e11d16089493a870b077e08fc889408f8c422fb4231844f22561044047427b80021294310818702c2184431a884910963a1474590a9027318845f68138812302440f5427580a6118a0e0c5bb0d19066e20e81c0830f066c0c38075155d061e310819b030e00044ed8acf219e0c34564419b80ea066c55e83f70f922aea134c475169d09562a0845083b711ec42a419b83b618440cd41fd88ea28c20eec475089d061e0c381b503b711d42594187890a061a0e0c257249d061e30881870c4218d44258e8b159e422c1e2912b1599032618d839701923e8a0dac5c5159d06be23a8a3c830f01d42428aae82cb2e042bb8b888273113c231912b23860f148458be2824f0c6c12f8165013b07ec3364075a026000409c8075013a049a03ac1390e1a0004080816517da48ec0a4862d0846076c42d809d23c2075c0e080750aaa3bec39f83610e1209d4354414983ba3f4209cc001077e000409c90130202040c1bb4139800248945f6923b0c5a108c0009255202604e40f1924b0dfa1cfc7af81b482730ccc093823d24963bec6008f23235d049e81c82bc80eb48e40eb80210122452a01ac5c5171500a6212923f07fe0c040148c11010d0006194801503fa1df40008425247e0ffc14f8c29010e00a403281a909c2119c2ac807480530ffc149830101b600d40d782c70aa200a401040fd96420e545a840c982fe22da05cd32108ea222423d8be0811f014c1c2400180020ca400a8305074100d614c80f909d6032405c40318a82023c09c813b01fa0852014c0fd05ed006e23a8aba80171b8c39c845680030ca400a8029084a09ec00085b30b76047c7f1854b0dc21e84005400184f600a419480150352119c6b6848d185210948dc855900020b346c98035030e0b640a48257072e20841d88d3922421cec24581271af6349c34b823f00360a6c01882fa830f0ca400a81a9091a10948dc8559000209540938d27047e052412b83970762448400d873b10fd052608f81b304d234040a48187030a0eb447589f485c7478436a426984d221247428a47236e293a16fcc1520d1095620b8448806b17540d4402980020ca400a82cd084a09ec1d084e103523f8c314848d22f20b7c17186e10eee32cc69c800b00b2198c2348d6d006a00a46c940358b0a30a42cd859f1af634047bd86971036207c41987d5207a3dac12a8d27006a0d9c19f835319e10e8613d8d4e870b11d4515433988fe2962175c2eb04b223c2176d3290b0106a62a1857b1b0d008e07f8423251a06a40d1817d042a008a139c2f505e21a6414d41c999d6072462541f387c605d414d40318652049c69391f704ea09cc1a98c951896357467580310392217a05bc56d02550006194801504f6404c08180ff000216147ab80b705da1b8437182ef08020ffc0f984e11af634e424684670ab23fbc6b6880f024e117c693803123ee3252176c42303ee3d5c7eb82ed0dc6197a13dc1fd0ef9096e1428638828b0f8c0a242418a9607dc30a8c6d09d209ea000c00103fb0ca45f68014836b096c74741af86020a4c1ff916082e301cc05b402385322a7a000c001065226fc00a4001835e0ca400a811f0eda008c211913900ca21b43be8d87000216cc2e28171152e)) (q (ReplayFast.packedGroup 6 0x6d40b88157012e040c0d081e3066e200c4008e851ce605fc40388670fd21f6477e840d0c4207c458782851cf2045c2f683570c9618a40fe8af701561cf436b84770b5907f61d483ed062a1fd414781fd0dae1bcc37a82a505461d3415441fd884a33d417d8729048e0dd20f1c5c5012d0686206864910a9040e0058aed158a183c1f793130a662baa04bc0350206025a0b8c1710341076620582b482e300d40b8800b0b8a2d0a0d0c035012e00d40b8c36f02cf00d40d08aba82af16cc0ab8843006a2adc310863510923a140b38ad91e9a2bfa0b3c1570b66210c0058035156e188431a817115ce2c0438b884d0f1a16cc0b38afc82e3150460241678bba1acc3ad875507320e7c3948af3033e441a0abc5b302ae059c081c40d0206183c74e88091052096a0b3c157006a2af433285050bee2afc2ec8ab882af16cc01a8096822b00d40058ab282070fb47da409780162bb45628277156500d60818fd1031e18b42138c89202648948d18035012e075c0fb800b02e204540cc860502ae078c7d4895d0a26474473a82e282af1534302816708e615fc8d583830bf6087c91341159fa200d430a84270c5a025c0fb85db03b204548d392290c16159c2b285431da504560818fd103b218b42139255006a176c0a491a3012e404c91286150016078c2a18473022a39d48f08fa70daa0bb208ad1d105de0b9c08a4103806a025c316842703ae002c08181572025075e88485e32451040e04b80350016040c91d852b0af6119c2ed831d23323d148b891b4832b07f45034103820648ec0058405012e3f4421381f724e649c2081d23b0016101401a842702063f440fb8197032a49cc8f083e91f4e0a640a8842b03ad040e0058097023e48ec308861d006a16cc80986310202040c4248151104e3f44394861502fe065c0eb858f23c211cc2a28fa70b01087e01c92dc8333185430584eb09dd055e0ab85d70a9618ac0cc85a909a201bc084920309d602bc1c1895c82af175c2a5862b033216a42118f5909a201bc0808156842b05a457a41f98c22187446389de83e714fc0e04143a0b6050c78541e7873e1cc41a1415782a24a6a04bc035012e079c0ab82c3006a025c0f389bf02ae2b820f5c61d118d025e30e8fd1202603dc0eb8097084e18b464489bf0012063c10a861111320c3c09d852b118d079e89880fb01ee05440cc85d70792152c41d4035806a037e7e8818f084e18b464490f903ee0e0430c85e3234e037c3058ef50e0648ea0c3c14b0ded00d60c380350016079c0f98b8b03d62dea0f9c035030e079c0f9811f23462c020f9c00b006a061c0f38407144a28cc0f5d1a303d3143408f41e7830e002c57681d5875210cc6a38802837310245e44187830e468c2b181b9001200d480980e703aa183c33284af05962b720eac0090016276c4ee840b047620043ee8faf0dae474441287290752171426c41b9806a183c0c39013033207540dc853f075210cc4048829095e196a0dcc00b158a2bac0dc83ef0c3e12bc79d88550812202c5728433073207e20eac00b13be279c0d0c6651cf1061e30780350c96068408f4035806a26fc00490f90a1a2c5208cc8010fba1a2201ac1190c1e404c07b8fd103ae025c0c784270c5a32244df800921f2085401a4119a1f2006430789bf001248940c38ad115f22c4458183f3081204620c3c60f202603dc7e881d7012e43e40b880e7244a26fc2da818682d316ec0b441c18a66288a0d4c53f048906860d4861d001618c44258e8b0342014410f41b993be14d457541a98a7e4b9a0b4c39f037100d600c9093110e20a401a863102d216cc12a419b8b6a1bfa0c3c1870b722b620c3c0190c9600241f6818708160ea40cd842d1a7e18c200cc61d0031066e1f6840b075210b4402878d0a560a1438b875b0d5a131c047418795862b7456b82350c3e10243188d3f112505a631887830b6a2c2a0b2c9bf001103162998aba80eb14fc2998a08806b14ac484400b806a0314194800b03be002403a86110a16498203ac3290016077c2dd8074818b465400040758c2200d400091950652002c0ef861d0c6a2154405805d0826455407a8075159a08ec15340758652002c0ef85bb0c220ca400083bd006a002c02e841302d244640bf90c90652002c0ef861d0c6a212c745805d1b6200041fc803510c2059484b870b25c2276a01ac3290016002400081df0c3a00d48168abd0d0a2aba01ac3290016077c30885bb006a01d4194800b00ba077c30e80010c6a212c42a8e8b10160f54062823b0ac503165678507159100d6194800b03be161430888b106520004005805d03be01d401a83b3063618746d8846f08c6426c3858d8080eb0ca400581df0b76031419480010c22002c02e841303be18742c286352232212c0bf882f1d1601d40a581612642136c56740c58652184400581df018a161445840c5865200041de800b00ba104c0ef861d0b0a36c488c846f02fe05842ae80c50152177201ac61d006a183c0c3818d145a23145f14187831a2e0a01ac4130c3a446431a8db1006a062442a83511451059620991191b6206244f041398c12480203ac3bd03d100d62098585038236c488c81891409002e0058001006a01d48ca801b155d03f61348b2081f3014c4ec4091955e2184590408f8a7243b2005c001006a002c867862102d2) (ReplayFast.packedGroup 6 0xefc050406d8c8e01b2079c3ed1101033e2ca87b4818b16140db40b987fa03ca048c1591751023e0dd8000802b0ca400a408b8652077a02ec0cf0529015e194805c806b0bbc172401d87da015a00dc0c70011005e00d8017003a218421480350016024456286210c2243dc44388290c6a1734565808b13b6016c5664051814a176c23380c509ba35fc271401b80a2023c00d8053002e0074430800b13be02a41e087132642220c3c687eb07ee279c1a2853313ba07e4181811f02c6265c4f0408f802e0074028808b8bb6150410e830f078204943ca4075873e0c5474191c280a3005c00d8621003a218404793108037005c00e8861006a006a00ec01d001601445bd86111dde221c4148e79172501462e280b90116188400e811500ea014208ac01d0116188405c800b140605c425c884910960f147428e8b23ca066205cc157003a02e40458621003a06d408a80508173002c562408b806a00740058b1d002e02e41fe813b13de14fc201808a8277005c86980b9806a2abc00ec00b003a02e401a801702760ff40298b430c220fcc29f86cf1d1a057436f8b5a827700d400e8abd00a602e605c81af003b061c00e409787fa18640ff8ef7086a03340a980210eba427a00ec035002e02e409d800b0e22183c990801d110e20a40ca819b0e4614fc36781a10bb2171404b8e571cc2052c2808f208343047c2ab861d0351066e1fe8ef71dd602ec16b89f0832b183c2e2819a832307fc77b80cd0ea104ee09d81878c421a1209dc0b9006a4b6c28e401d803a171424240978e4a0142045c0510c3217c40c38434803b02e401a800b003a27e404b8a20803b002c05c85c5002e007401a813b0c42022a09dc9f3011617c4015cf1d0ded00762e28035003a0fdc0f08ab8803b007429d80b9006a002c28e862100a200aa00ec0b913ca002c4ef801d13cd049605281ed1ca502e600b813b002e02e40928191032a0fcc1e890f70e26029444187eb0f1a0c3c1e08163112e067c57b41958b8a02e20c8c64b017104d655f85b51579049605c800b0b8a11d45eb40b9802e106c83c8611002e04d401a830f078202e487b88871052064487b888510ce220c3c687130d9e06540928ab8817304d400b83c1061e002c0d08621024a02e20d0c611006a002c99088871052066e7658b40832b1acc29c87550ed21bb20c8c6210c69058e1cf8315051905767758b36826b005c09d813482af005c09dc41b20f104d601a8017001604d40ae86210c2204ec58a8285118d04ee01a8017001604d40ae8621027601442998b10827700d400b800b026a05740b183b7061e028c3108611118e066c295814b02ae04ea0b1c61103d614cc10a415d957e2af430e819b02d2022c0a58ab515720edc18780a30026055e0c881e4826b184457683f72116221c4148ecb15d503762998b4081732bb406e8ae880a7188402940978c420fcc25c4017802e04d404b8035164218840058b770d0602e209ac035002e025c0ca895b0c2212bc1628460812f0574320815d012e055c0b18135002e00d40058b1d0752068429f889f25ca173408f929d1645068600586651639057609a8017006a002c4f78da51405055e09a803502ae05740d081d482bb002c42488551d0a202c0ea840d23fa05720eac00b163a100c29441a18c4206844008e8523fa38c45c941a18c4220440b8c00b02e106665bc9093172505769428b7882af04d400b803513de282c310840d02ae1154496415780161e1c5014135802e025c09a840d1366202441481570c22134c385815c82af04d40ab89b310023a148fe88091052002c3108da51c622f5a0abc0970c32002c0cc816302ae18a42849247253a175c2a5909d040a3e941eb85a70ef5055e09a8621002e047c0ed8156833304d431080170016076c6d28e311449057692388be82af16ec6074135806a002c0ea80f881b320749884017812e002c8cd80170c2203645bb8b89111e2e2a06cc0972336005c01a82c503b9005e04b84f507b60fac854815303fe036400b8621081a184409a80e719b104d609a852b1e75005e04b90a9029600d40058611002e257c58e4017806a025c8cd86112152054c0ff80d902ba002c9908157002e221c38c882903b2397a0aec65d1129005e5a0801702b1055e5ad8017166d04d654f889d0269025e04b8ac9006a055c55b403181460c141dc91d704ae00c40bd86e302b905c67188b7a82cf14cc5bc415d8e760ada07cc4751681025e07c8621012e039c42b40f9806a002c559861102cd025e04b8ac908ea2bfa04bc097001603e4310815d13b62b144288acc82bb057432089e682bb0fbc20686210a66184479d40f9806a2aec557861f01f103f63418636812f025c56480fd02af18841e1931082a334c43f981e681fb025c01a80fc820707ec0cc4097812e002c0a88611158a040c73c8acc82a3057419b40c5814a119c2a0929d09ba12040a84097812e031401a815708122ad44cb91f882af00d40058ab307da10c42668802818b088c06241158a662b32081c3ed081a3cb2062c035018a18e442a880b08660ea408a40978206025c01a8843156e0afc56c4103812e2c042e2809702ae00d455b8b010c4224b4426878d10923a140058ae7084a0f0c0818afd0a820c146ff41038e2e1acc373875507320e7c3948af3060a0e3a04bc171012e)))) (q (q (q (ReplayFast.packedGroup 6 0x14cc01183311e0d022e02d800900a6005c00a808b1565016e00b801500b60054029861109e218740f9863710963a2c779809310aa202c42788670866014c0f98019011d024e0298017156613c430e8053002e184400a840d07e2116c4ef408fa3321b5c8bf40178012014c00b88ab011e26fc06c408f80a6006400b801b11563ee407c8015081a09e438a40179cf6005c029801501f207cc457405b802e014c02d853f115e293202dc01700a6272c0e088ae802b014c00c8ae700a600645e684751cf62dda004c05300b6023c00d80150012024c06280dd115d024e029815900b6023c00d80150126188435240938036045c543408f80b6014c0048093011e02c42af89f281631884049805b00a605641aa809300b6014c0478159022e288a049c05302b2016c04980c5002e1494278409380a6016c0ac809309e23a1c21d815881271884005801714d623144e5405b80a60564004801900b6006c00a8b3f150a17441448bcc80b7014c0ac80090032016c0478b3f0ad6287a02dc05302b2002400c805b064e2ada02dc053001239ec089405380a6006433087292476184402985d121ee221c41486350c3e0eac444880b0a3600642198b4e80a7016c73d80530036066c02dc05b0c22024c058856f12bd02c600b801914da11d454a405ba1ee22244058f7321ee221c41480170032273c02d8a948127005c029c0190c222944286805314aa1c4c1d4923b0e7a09ac5274053826a294200cc01900a6006c18389bf21a6024c1fd80db052600a416386c7016203f4308811515661584572411594ba2a1c31088731ac103f607e80930032014c18380db05260fec16386c721a626fc30883f50ec6222c0c340fd8032014c04980db01620c1c60883fb08360a4c1f48313058208b416386c721a6006c3088a4f073e0fd438982c88163106c05840c780162df423a8bd88127002c0298093003226fc00d80f9018e03743438166818f014c00d809301f2002c86992fb0173212c74593211589024e029801921a626fc00d8093017214cc0c340b98a66294a049c0c700a600644df80fc80a7014c032801901260fec0fb80870c5a106c7e88c89017233ea049c0530032194404981f300a6019408f81150b7a18e44248e850c3a006473d8168822b024c0f9805300320a4c17f811502e2063452e8a8701de1624261418d8d02014a0b8c0190126014c0f98065023e1874308863710923a140b4c3fb156646dc2268ae4822b019408f82ff13e6272c0c68a1d135607e2029c0530016024c05a8ac508ea2baa07cc00b14d611d454340d981f22c72029c11507fa024c08980d90c22002c00c8053163a188468585d110924be4742844d16e90456049800b01b22b14029c05301f1036600581f301b2280a089c017001629ac4e5805314b902e6229837e8127024c0b481128127066c04980170a1a047c05c81708227024c089850d023e02e497380c68227066c08a40b1a1be02c2049c1130125056e18183b521b642fa049c0931cf6045429f80fd81fa18840ca40fd8c2203f208ac017138e11d44e94093812605c2058c29305fe0fec46d8c1106b1024e0cd8016803302c40dd8015022a434c00c800902b22acc2368aea8033184428680b1022a434c0ad8fd12026039c00c8239034617441d5866121ee1c4c3948883110e47443c688290a261d6c765835b0d662c1a00ccae1162200642e890f70a661b7c049415b81620454869815b030f146c55d415b8a66031a08ac0b1022a00240b4811500121434278811f01720d144ee41158332056405881bb002a18440c381a10ba214fc2428639163a212c42684f1105e1ecc55991c5029604544db8b43167a467c0ad8309076a01940ac801502162d043ce80f10796097465e8cbb00f23b7c14541a18ba236c20c3c9f3030e1a1c415419b80ca07a20ccc0b10227044c0b4c53f018d044e30885d121ee221c4148d0b1d9627ea063c61b21ed02c605880c70332044c73d816304722952089c0b100ca031c089853f0c22047c30e88c70011044e0cc80c7001202c4032811f07f605a496089cc818f02c40cc811321a601940cd80c702b1066e058811321a6019408f861d03320054308819b262a14fc4638a5c8337434c4e2846d13a5044e0cc86110336056487b8887022629ea0cdc199002a18440cd8a5d08da2a1a0cdd0f7110e20a473c8a5283333c14058416582960452058c0b1001218b400b800b02ca02e42d085e10e460d243898d8e82cb005c0b240b1802e06540cc84130c220594869886d01621f120ccc01705f229ea0cac0170671061e28f89f282e318444e1857914a505961c88a4a82c714340b241359b4a291a063c50d14fd031600a800914b9015e385926e8037006c78280168037005c73d801b018a184402b8afe818b006c0628ab715ce005c014834c818b0e6c00b401b80363694308801b07da031444c8ab1117a2aea062c611002e031c55d80579f3639e200dc01b002e015c0458159022e2baa045c621081a184468d820f01ce0c041498aeb1cf22154405822f20ea0e8c57240578036058c2a7808a8037005c00d8ab302c6022c02b80c50c3a102c30883f11cbe12a47aa870b0a7204d49028ab882c7055400b4103820613ba0aec38103ad049e1d9812682af1704383413b87561aaa092c40b05a9045630984da8143) (ReplayFast.packedGroup 6 0x1c4c89c80d121a61774391807b0f95025604a819884c71c4430992f6847f41f41e3886e83cb0fdc3b181d38c2606320cfc30306120c3c0b3929704aa0584124825900c6024471488850f4a3aac0af4161816a059a098c64323d904be4108263204503e607c816907fa39ec0e081df07ea096c18a80b503d210440f88e2910fa3bac3fa829104b103e612d81df073a02d40f4818307ea0c54208871301f2052c19d90ad10f61f9a07cc1df0e1e3e3410f40d384561c3c04840a790fa1f744504067848a03d4134402b8036019c0f383a903ba020c03381d48037019c00d80d303cd006e00d80f90056005c053402b894a018c08f802b030d03e613580f900c608ba07cc26b0746018c12d40d382d20ea403181dc814f0ea4062408d863600640b084012372047c8118cd5033e0e4c13381e480cf06ec0e983ad0756076c18d83990842018c033877d1ea207f42e080d303d606140468f470e6e1cec00a8131071a04bc08380a70bca03e2098c2570716057436f8d1e825f0e6485a81af025e4a7c0ae412f860a4374141823f053503e618d8e651a3a1b7c1c5815d060a0bd486e813107b64aac14d408d8efa3d440fe85c1037603e42f08215185e1c44733819b011a10040d7901b0d9e1b0c9498e6281f33d440fe81eb030a018c2ac81bb1a02364c2f2848d014e03e462585711f4235b4027812e81a706ec0e983ad0756076c0318067012a066a033c3ad045d009e1ff83e911ee009c06983d900cd0a2e1f88ebe85131c4c0ee400180024afa142c0010659089e000822680f7000403d427b80020c8213cc001068d09de000921c84eb000495c426b80022f9a0e9c00103a509a60008a6684bf0004539425b800228ba12cc001143509560008b728493000459d424580022a0211ac00112d508be0008a34845700045d8422980022bea112c0011795088e0008be8843f0004521421d80022d8a10ac00117f5083e0008bc2840b0004601420180022c620fec00117f907ee0008b5883f3000456041f380022d320f6c001168d07ae0008b5483d300044ff41e780022a6a0f1c00117e107860008b7e83bf000451341dd80022a320edc00117a107660008aac83af000454941d58002295a0e4c001154107060008a0e837300045c341b780022caa0dac001172906be0008b8e835300045cc41a180022b4a0cdc001160906660008b0c832b0004487418d80022c5a0c3c00113d905c60008b1282db00045f5416b800229020b4c00113ad059e0008ae282c700045e2415f80022f020aec001177505660008aa682a300045af413580022f6a093c00117fd045e0008a3a822b00045ea411380022ef2080c001172103f608081a681f307246ae40f39c8a41cc68b40df8e7249b2052c23707fe3b344519022813b062474287ed013900c601880dd018a00d60008ec3158100c60008b19018a0374000832d15a62b0401880010e2600d42a08b0c806b00041d48151006a2bec43b880b01e612645714031800200c458680a5215d00c6000871307520fb40a8803515f621c443b8e8b10163bbc3af80f30c1a1b1c57180db200600c206ec9bf113103160008af0802f39ec00c811f0efa43e4000815f018a005a06cc19f1119031e0008b7f0f4e2e6200bc001002e057c5138a0f13fe103438991a4818b000451383a9146902e60008a270dee290a02dc00100b6289a058c0010889024e000815e8033024c015801908023baa015c093003205ac200820100a600aa049c01921ea0004049816d144d024e00c90f50125027661a928706e5024e00d801900021df40af85e313fe103491b8e7b141d006e3be80168033000400d80190122018c50d402b800228d40498a428033006405a902d00020064213862d003648945e58be717a21cc479e815d17b90066000801b00560064430902d17b90066000801880c7000403140198032018c047c0012372290a00cc00117a200041f88a2700322d1a015c02b0ab2006c045808f205a00045bf921d05224a3a047c001205a2f42015c01b011e00aa049c001053a28ba047c00108420df4045867d17a1022e2058f98805700ac000806313fe266c517402b80022f2c4cd8b4680370004015801b0c5a109c045815d1785022e2ac80de80b7424c521402b80b6102c015405b8036016c032c0b500a5016e00080b51469014e000816c806b16fc934401b8002006c3b8802b800210a43be815f075248dc3d38a0f1e2a290a011c00101de03b45e0401b8002008c5dd886100362f0a011c0010046057c3be88610056006c5b1402b80020ca40af877d10c21c8c38980ed021632ba011c001146a2184521801b8a8e16dc01540198c4a496a00bc00102be28d200ac00117ed002e75791c480130ed49334001801200540058425247e000400b80190036019414983ff006a07dc8f48022806b0054000801b0012002c14983ff084a1e6c17e8ecd04923e2401a82f080471df491d8e431ead005e1ff83b3013a049c18d902304be21aa00ac01500a60064308805b0036008c7dc80f9002e022c73c847510aa19fc5ba408b83721c5200bc009002a014c00b861100b6008c00d80f9011603fc8b680c7017220c2045c61101b210349788ac48047016c0048053002e184400a808b01fe0fc40118aeb1cf2215440591f504562b92011c3010036058c5438a8b0c3e)) (q (ReplayFast.packedGroup 6 0xae465f86d7035a069412c80170d9a1fc4209821f0382029c94c40178012002c0c381f50802406c14783af0636473c0b789430176408c3858237045a005c0e083f7055d002e0048187011e002c117825b0812006c72e400b80120eec0c380090016023a00bc009030e1b3c8d981c08017061c05a81e904b600740b481830822005c3948731023e115c36b81f1001600cc0e083f725320a4443e87f50fba453a019c41b0396061a00ec187205a002200bc5cb0065002e0a88009801239ec0c340098382077c38986cf001208bc0ef8187002e05a41d391a51eda0f3400e83cf2586052c05d8fe9043d00260c3800b0172047c10f80b503d203e40ef80ab0e7a016c36b887d11061f743f5878d001205a473d89ab076e03640e0819f048e104c300400987ea1c5c20a83ab029e04ec961833d045a0ed41f280088173077c10f81870032151c2db8169029e02e2005c16b03be061c4308169075602d40f480f9020212240c285c100160ed420a834f030d002e0b48187016a07a40cf841301ea1b7c45387bd0f761f843d98faf00160702080c16b03be061c4308169075603e405a81e907fa044c0cf82cd01ea042c0808441088d04061fe8cc52606211408a8100822703e41da8112822b03343f74113830e39dc07c41018e7a02ac314854b064a073444640eb81d62fb412440eb836e0a448dc821d252e0fdc367861321d1034e2e9804c80f745ec27b404d833201ec05a90d303f6045c113806301a6088c02683f5024e01d48e1814b0f7247147458e290201034e089807b21a602d411380eb03920eac08b80d303f5044e1da807a81d701ec8698619003207fc1028ef51e4203340a980210eba03ac11183b70e9d03ae03d86191dea02ec86980b5022e07ec768812680f701ec0f140d78816046411d407b885203ac093807b03f6103408a807f0226066406b81011d3a4bc436788030c1a3a2c754804d1ed904560e483f100f607ec08a813f252a3d4209fc1c904460fc403d81fb0ca6189c093411599b60812075c053022d00060ea8001018903a6361877880670e94388823f0ead009e0c08317029a152409f4007800e091478282550652009c08a819f0e260f040e34007800e434c0b34007804e08ac20d8167016a092483281630c52001a013c167076a106c0cf834e800f096403180910e260fd40b381f5037608d411580270822060c8328617000e152c30584e500663bbc2f4820d0646057c01187bd0e5214dc3c792f50ef500ce0c1831508220eac43e88831d0a1fb43f582091b1a0dcc965833b01d603a439782510066053435341c7853e1b3c6ed41bf812606ae0ad816681f303e40c341a7818a08a483281f88317106c13541619cba087a004c19f04b21ab4004415184b2067c7c141499e9a05c20a3c62702e103c6011824901e2054208ac22b073e024207fc1b7016a068207dc1ed016a031207bc41103e21fd4147927a81a7434c05a841b069e067c16680ed2461034607f80d102b6024c0c340d180a603fc0c340c78766023204cc6cf03c102561da8307217e436c225408582ee1c8c0008ce680bb1a44800402d837e00b467081c719d901460d58242809b1c4c08a4027848a034c1074005800a020401380830335001604280050102009c026840b00ba1b3c1f8901302e2039c07b86df0d1221943ef87e10a5614bc745880700f607947b8805100550216041802680bb020c0d0404d804e26fc0418166804f01343678081137e00148cc8513004d013604089bf000a09540d781e1081606841c0834b04be0e9c0634027850a0212002c08123320c2c06d862d084e001404089bf202603ec07b804d03ce1d4c18581f70d821b0c35f8027257a076c010818b028e07f430a8148800b39ec00280c507fe26fc18580db010246640b083dc800b020431684270a1e39ec18580db009a075415d818d137e02040b089bf0c7e109c316861501b60c2c0fb8fd50dca026427d86c10f4601ec002852b00ba145c2b280d1012905863268752809b004c026409981b6150427d4081816a106431689bf1fa2404c04c8ea50716082c3a583b50ef616ac18783fb206e020439081a10d9e367c6eb87451c21026618784190b56058480980f71fa202d406283f50e2607bc0d082670d9e0a4445481a7076a08b404c828283df02d420c85ab018a05c47e8817f137e0fec781826b04721d2c0ea8399040208a431185c103dd09ce3898e1084d70c2c76e4161937e0582133c9bf016a059c80980e7016a49fc0b880b504ce103c11442678d9e0fdc1488689018a1f7c7458d490ae9085636392fc83df1cc43ba41cf839e33f20c7c0f51e4a229a0bec54b0aa605e2068c17d084e18b47af8fbb01a105f62608ec10b4a01cc80391d0812b025402e8def1bfe127470041498a06085202ec129202500161b18f1f09060174002817c81bb09c4139404d81ba18b421389bf244a3a940a49255009a0a1416e404d937e013206ec62d084e404c7e88c8901ee063c25b80dd03de0ef41bb41ef9fa2063c80980f7096e107c4df92251d4a0a1413381ef008e0a0a133c3c101b90346068930518b1034663784ab093e377a04acc5b012a37c425a8df2812b127c2508e0c80f701ec4df811280f701ec111840f033202d40f1809502020a4436780cb0106045204ace7b033101ee04a8199022a) (ReplayFast.packedGroup 6 0x489400481d5007e00f41d5903f018900fe0cf8309004a068201ec03d0c5a0ed40fb803f01a2321201fc17102ce082c36f8dd90ece40dc074832f1e36031201ec081011d00e60db86cf0072067c0fc81b7052203ac0f683f3055a1f6c44280eb03da38a40db401f836e007c01e8039a52e07e200fc1b70d9e09cc0db86cf07e61c2c3af88850fb600e405d90cd003d00f6194803d0e16024c21e83b5086e137c0fc92631f2e07d4831403d8d9e09ca00fc249033e0ca401e8dd7073e07cc00f8272807b1b3c0db401f8086105c12b801f007a0a0c33a80dd069e017201ccef703f1006e114818303f100063168427000248a40b48bed040e05a400490f9013603ec000862d084e3224809810900720384022922901be3f4400680af00ca07dc00d854b00f64a742968e9f01710006004805321f200240328fd10c5a109c644809303ee002c02880010c2a3ce427591a70482011c88e85431f863fac01f881306820acc8e840519fa2068c89c90f92026002404981f7033e10fc166805f0cf60142023d0f900120194316842703ee0b340b4819f008e3ce473f8000808f13a416690f90012109c0cf8e7f059a067c3b6846b2272019410381f70002480c94e85d50286011c0469293191a03fa000c723000205dc13b8ce6818f37b46fe811718c9026e00280090136014a019c005001100760ac806704be03cc0458067003a3f4413c825f0d9e075c0ec80330c7a04c439f894c8117019c09b808b048a0564063825e826f025400480f982b6024a079c015033e031e01280088117434c0ea40679cf6075200ec1d902b2019c045801d013702d40ea401d801214dc0bf8269003a091445386df01f21ee42f68e8b1dde002c0ee401d80120b7c0d982cd033e031c00e8765037d0076166819f001209a407781b304be3eac36b801c811705fc002830f0a8206cc134809501360914045813704bd019e09d802d02fe019c2f2800502a603ca033c02d20e606cc09f80950136019c2f28ccc827f00b4839815305be09a42a18ccb001103ce2a180f2825f0f5c43c411984ee148a00ec3b504ae0072078c009021603c464d40198032047a067ce3d1c9a045c64140b98172033a08acc790202320203fc27700fd033e61e8c43022a30fa048cd691aee04546ca4007800e024205cc0b91aca045c6b940b9825e05846af409f813e04fc05c8c52813f315c0268de0810b34841108085050209bc067811902a2049c0268dfb1b72377c34a84ff22ae32646fb84fd1bea323c33582310d76027c3e1872b09cd05460678151189a3154631824b18a613fc8ab8c3118be05ac27e8c5c82d71a5c03082210cd608c435d87c30f9a1d1c39582528233033c34d811918aa044c7dd8c5282331a6c093804d1f76377a067c0cf18ae049c6f740cf823204fc62a40858d3a3484140826f010a31347ef8c53017200dc3388c57098230cc35c86730cea3174630874318c63194067876718bd033e110869100b21aec3e787d50c061f1a042c26f009a02147ef8db6810b05bc026813f0d3a034c69082211fbe37842608cb90d723a7c3398de90e8637ac0428c970ece05aa042c69d1d3e37a43a18deb0d7219cc6f284c1185609bc0a88085019e32e41df87671bce0bd4348805905a21aec3ea8603174902162d1808525d505be0268fdf1bd905ae49e87990f2e3cd43e6823100b2383a084c0af1f121db4084416980a600220aec42900a5029e357872d0eb1022e0538048810730ec6aa81c519f101fe3918c46802b0c2c04580150d9e01fa00ac08b0616005403fc30f035d00560ae807f0c260c2c04181650ec621f43ee808b061e001400a81ea81170574045807e82bb00140ae830504910576185808300fe184c0ae840d25e206820aec19f060a0572041c083050901fe142807f0106063203fc30f050a46e403f819a802b012400a407f800a0c1414291b900fd05961fb81a0816f06f405b4163891a117a026c4ab00990586256804c82bf14c402641538a5e01320a8c5c90099053629e804c828b129c026413f8962013209dc5bf009904be250804c824f127c02641238936013208cc4970099045e24a804c822b124c026411389220132080c48f009903ae05a80ea81f3189c0c740a5877e0292063c3df018d00c6214803080bb048c22c405980b2017207ac30b121501b632a806c81bf18a406f40d987ee0caa065c4090195031e16d8144802300440b940b989460132053d0e1114d01fe0b381f900fe05c2047c093001101ae0359110811b0a4c1fd841707d101f603e804c810b13cc79c405b8d660132019c1b304f23422016c4790099007620e927c803709dc0424017819e179c391817704ee0004679400b80c600260058009003a002400b83b10015005e00b801b045e00240c3802d03d210348dc8160805b061c004840100160c6c0199023084205a48dc8d2b046e1784374808d00b604bc016408d847a002202dc0090016061c20080170036085c1888dd4806705a40c3800902de087c2e5814b0016108400b801b045e141c13188830e521ecc83787ac803b031c0c34017801600241d78187080246e410f81f520360a3c04686130e2205a400b85cb091200740e092e10d9e4a8444180bb0ad2059498b401d80161ebc0044017830e02d40f4800900160ebc18d840103ea406c7a8873d0156))) (q (q (ReplayFast.packedGroup 6 0x350a008c6770cea1adc321803525d63c7c7de8597002240dc28c86b70cea19dc01a86431e3e004481b8fbd0ee64baa008d2eb0b2e164c7de8543084a1ddc3be83c10776434c2f38011134500d633c827d1a4209bc14086770ce619d435b86470cc6150c06380f50efa0f041dd83b5086e10f486985e50bce18a42a58559134641ac008803509e604e41668d3d006e3484232880f102e1f343c48f67191e045c8368c4c806b185433b86731e72145c06a91728067315c08b8dee8063391c08b8c7c805b19e401686430d6e19cc33b80f50a564c3c00a852b03421b3c6f28101107a37d2017c35d0b5500b635b814d0011004e0098e4b1902045c71d4029988a359c08b8d74804f045c6bd40259a464b8c01b8c6a8027004c719812318e1004e0a28114800b0c6c0ba80b68007006c0cd8003034200941f88171000a07e4016802902ce004c7a68e85100200ac8a94013802600b401280030342005401380a4805b006c0128013000a07e406289730065004e00d877d0026006c0cd802507e208a40b8800503f2189c32981d50746005400181a11a1a37740c483bf0402031405886290e263f2c70a80db25a63e9a009c027004a006c0cd83f1045205c400281f90c4e05fc32981d5081a00540518013026606740c980e704221ee43148e8b211606342a585d70205004e009801b033600941f8822902e200140fc86270ca607541d180030342080401890730e6200b40aa80a1077e098470d40138036066c1f8822902e200140fc86270ca6075401280150026009e012800301b60682002c005004b006c0b440038006031401282290036066c005802702ce25cc4df820103f200bc4ba81d4805f000c06280250452002c01380c902cd009e00180c5004a08a41d8800503f2005400d877d1bba00ac01387dd0085009e00180c50d9e006c0cd83ef0fae21f4713908b0ebe08b402b818c8007000c00d819b000a00d2001c01b033600bc80980e70006059c06b817080070094114802f2272002400d819b07520094114802f2026039c0b885370f2202f405f8433100e1e94090810d059a20143c687b3100606541008fcf02fe065c07e81d50b82009c03e80a703a216bc001846b029e095c40b87d302c6093c696402f805e0022019c3290036066c100803108ba0752017c01b033607e43458170804b006c0cd83a30d9e006c0cd840907de065487d828b1002200c2f781d30fba1f64745875f004a00cc0b382190522389c169802f0fea049433780ad06321b6c36e84e70f3e014c06040338e16006c0cd840921f6201c43388010fda00f436b86ef00a6002402d9203006500f600d819b081243ec40087ed1a5205a4019c00503f208040c48378804b006c0cd86cf08123ab400d819b07de1b3c20490fb10063a2c3af870b100e219c14581d3018a009436b86f302e214dc0a98009240a480c00281f904f636ba012c03307a60a3c0ca801b033600940b3840921f6200400d819b0812014c3be80091eae4b64212801503f202741004033832a006c0cd86cf081243ec403886723fe0fbc4018e8b0ebe1f64400828b0bde17b455580cb0fea0aac01783190cde00cc337819504661f0c27386d902e100ce8ff883f09ce40aa012c6cf081243ec403886723fe0fbc4018e8b0ebe1f6414585ef0bda200410c81b10522389c01787f50cde0c6411987c309ce1b6c35e401b807a08a40128009002a006c0d081650066059c4df81f9008a031486781d50306012443e86cf1822011a024c4111d0a051c106404788224a643af8763031a1c2c30685e90bd63d3c3dd883702ae080406f86290a9601b49018f3901a613a423e812b029611c2022c03d04520c5401280090066059c4df81f9082e006c0b281a1002a0e7c02281d501ee21f47144045807a08a40128009002a0e7c0284033807a08a402280c5062a006c0d0840f006609d40fc87850f720522019c0250065011620d83f9004a002400a80e4803700940048005007a08a478281d5074a0fec0128009002a07e420d801b02ce0a4c01480c5062a1c4c022927b0d1d006e01e8f0503aa006c0fc8229074a00940048047018a0c541fa8713059e1f9c43e92cb0ebe08b410a4047877600940c58008804b018c0628111004a011c0248f0507ea0b340cf803d04520c540ea839d052607e420b927b10fa1f9c1fd8443034e3bbc38982010bd24b2c314860706460994116872900d63e243d54047804a0b340cf8063018a1c4c023404983ee0094166819f082e018c06281110e26011c1fd8f05010e18b4221821b191200041bf4047a4120682012c047061200940b3404782ce044402381f900c6031401e82290e260e7c02881d50092000408f4051878234ea024c73101861fcc25f404782ce03b41038063018a044401e822901260e7c01f81a11e0a075400d80e3070e32842208ca2807f0fd4714829106da21f201ec03d026e059a01ec03f007a0444049800b018a0eac38980470882356418481a107063b12023c03d022200fc00580c507563b8a01ec009082a0ed401e826b0341011600a86c701b60b1a01ec03d082a01142d580c4808b0a4436781f9082609d42ba87df008701240b8403f807a07e413a81d51e0a0edc0d0803f002a025482e8167018a104c06c8d3a807f002404981ab00123c14012c1a1004a05c201ec1710102) (ReplayFast.packedGroup 6 0x140008066800b000c029800508363e02003c06302ba076c00081dd0036218400281188003014c0018001037602d4002801104f206cc67b40018222002c003800100a6005c00981f2802f0004003805303f207d407d870f043a185c35a93031cf613e400f401383f2004600284ec80030444000400780a6001c0318207022202ac0088005033e00b48bc80c501da0eac6514011840e0444008810b00463282008c0f9000f000c30c81bb00c6081c029841b000a0d3c00683fd03ea04440478629040610d4020817d0c1602cc27c811918723e5c09e828106d601a41928d44800b0c240088063022221840cf8007082602d4013808f08720b340168013041205fc002401390c200343de87a502420534054807e802302d41848027001a00443de87a5252e046a008c007033e104c05a8309004e0444047820902fe005a006c1110026006400e811f016a39ec010800d0386061403183b5007206dc07d8713038d003601280b50026044400c8011020e00841b28e7b003a01f40cf8007004e104c0318029017649ac80e8fa1001a3ffc0398c9f0b323292014d31726063e7a008c0b5002200962768021816a0444009801900c606cc13c801d01c60eac1d28224802704440058013004a044405a802110c2175403e82690a8600a418480328053175403e815902be03bc65d402184ee1c8c6a5872304ee004c0cf800701da32ba009c0e702220ff4031801310c23bac1e08119011e10e4010800480270ff44228063203a044405a8013182a05e2009d01d004a01e408885d5042615cc2b8806f005e150c0094025804a01e408883fd00523bdc42280cd0fde13b400b808e804b01e408883fd016a39ec80e8845012e00ac78b807100e6018c0be8025005a00c488782871e8a195a012c3fd005639ec04b901d016a018c78b80711dee02ec422807921fe067c013803908260092019c15901e6097a015c0971cf600ac1dd8032805700ac0ac825f01e6106c1a74033812e407477b8111016a00b40a580cd00621c2c391813d0066120403e81dd04d2075c0ac83f500e900ce3b587228063352c017c277240601f4144402d8882023a015c0790106070c0e7402980320edc1c4401f81f600e400f4027833e03b401c40219dee407442280cd02823e7c010819d0031001600c86291fa20024031872304ee32bc0828ef70322162c0a6800500de360c27f8090802f0c240038017002a0024031819f01da104c77b80bb004b49ac0da816d007e04d200bc015033e001c1848fd108820b3421f8439011600440c2811f111a02ac12e82b10b15004600a819f059a03c2002c0050ab5003e0328002800f02d41848038800b00b400286770d6e001c789827104da00ba003c0330cf200b40028d23002219dc33986750d6e190c0038e1f1c6e39646e2803720921f0c3e6800f090e0d8c63e8ccf1f0a00ec3b38d9e801f004401680050ce6001c70f86751cb219e469186771c6e00dc82487c30f9a1adc018827f0091001e0198005002200b433c86770cea1adc00790370ece0b3400b8007004a00aa003cdd31c2e386413f8006804b0094014827f004e033c3e183690d2a0f9a014c7451c110096703827f0025005e0079037059a00cc3b38679005a001469180110cee19d435b86430cc6121c9758f1f209600942c2804f008a005c3e787d11e6a210411980291c46344471286950df60dc43994017849a094434a8e2506ce3462007c679005a001469180110cee19d435b86430cc6005c2438363209600940078035007a00ec6608cd11952327201ecdbd1b8e313c0268dc31f7a010a01dc05918fe38847c2804d1cb63ef472a40359b7e38e402c8cc6801f1f3c79a823300761f3c79a82330052388c6de8c671c423304688804d0d760b440078e1d1f7a3892014c3351b05005e33c802d1a46004433b86750d6e005c3e78f35004e09fc0148de0802f004401686770d6e012413f8035007a005a01ac035189d00f601e804b18e6392402a8f850d22094c067903b06ca011c68a404b807a01844238fd901120d9406791e10b3e30dc08b8d128093374c6f08dbb1bde044c03088471fb237fc0448d0506ca3824023c59f23c101166de8dc700871d146e4403ba612385a019c02d000a023c00a8e0a805f00cc6f0402b9b7600d413f8c4e805300dc6e990491c0d009e69180250026412400bce171c32001e08b8c66800b010c00486430d6e0014243827104fe004433c86770ce619d4094812d0146005c3be90d30bf6001a00bc005014609fc00892ff00563772003c02f002e01dc34f841b0bca00ec2218325025e132400340058cee19cc35b80451e2600a402180090ce619e407a804504da004433b8675004e373c6f480110cf219d432286430d9e1c4c38881a903c249bc12f802b074a0fe400281b8804f1adc33a8679002201147898043001219cc07a826d004e1df401780991a42011c19a8c51022e3742023cdf9022e3182013cf13004e312a022c0110d6e190c0bd80150a85010e35b804a807b00f471a8c6b024e38b201ec03d009a045c722403d98e6044c63d4031806238da01acdbf022e3702008c26f04fa0a0401686790cee19cc33a86b70cc634840088de11c0e027c6ff8dbb18ae00cc2628d051c0637841108fbd1c121bec34a82e1021e1b2c14b4011802219e435b827d010a)) (q (ReplayFast.packedGroup 1 0xfd4000800502b2003c13480ef03e214dc029801d0e26002c12f81d51f5638a400686d710fa220c44280ab0fd61e940eb90d9023a0c5420882a08017) (ReplayFast.packedGroup 0 0x20024002877d21a6000a002c001001200546a74001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28914 : (runProg 6 (evenMask 217) (s28914,get4 s28914 0) p28914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h62 h64 h80 h84 h102 h103 h112 h120 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4799,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5769 u112 112),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),(R Z7661 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z163,Z3875,Z163,Z163⟩,⟨(R u84 Z1035 84),(R Z4974 u112 112),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1800,Z6860,Z1800,Z1800⟩,(R u113 Z2556 113)⟩,⟨⟨Z340,(R (R Z4158 u14 14) u103 103),Z340,Z340⟩,⟨Z1230,(R Z5141 u14 14),Z1230,Z1230⟩,⟨(R u102 Z1964 102),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u113 Z2928 113)⟩,⟨⟨Z516,(R Z4452 u112 112),Z516,Z516⟩,⟨Z1396,Z5443,Z1396,Z1396⟩,⟨Z2187,(R (R Z7464 u16 16) u80 80),Z2187,Z2187⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4828,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6326 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2386 45),Z7708,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3998,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1101,(R Z5016 u112 112),Z1101,Z1101⟩,⟨Z1828,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1828,Z1828⟩,(R u113 Z2612 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4203,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z5211,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1998,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1998,Z1998⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z550,(R Z4535 u112 112),Z550,Z550⟩,⟨Z1419,Z5511,Z1419,Z1419⟩,⟨Z2230,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2230,Z2230⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R (R Z4878 u103 103) u112 112),Z926,Z926⟩,⟨Z1650,(R (R Z6785 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u49 Z2505 49),Z7751,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4055,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1142,(R (R Z5068 u14 14) u112 112),Z1142,Z1142⟩,⟨Z1850,Z7120,Z1850,Z1850⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z434 65),(R Z4235 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R Z5239 u103 103),Z1337,Z1337⟩,⟨(R u102 Z2069 102),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u60 Z3054 60)⟩,⟨⟨Z569,(R Z4675 u112 112),Z569,Z569⟩,⟨(R u84 Z1456 84),(R (R Z5561 u103 103) u112 112),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u60 Z2252 60),Z7597,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R Z4929 u103 103),Z988,Z988⟩,⟨(R Z1735 u38 38),(R Z6826 u24 24),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2521 113),Z7824,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4124 u14 14),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1180,(R Z5109 u14 14),Z1180,Z1180⟩,⟨Z1868,(R Z7176 u24 24),Z1868,Z1868⟩,(R u127 Z2828 127)⟩,⟨⟨Z497,(R Z4351 u112 112),Z497,Z497⟩,⟨Z1357,Z5292,Z1357,Z1357⟩,⟨Z2158,(R (R Z7445 u16 16) u80 80),Z2158,Z2158⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z606,(R Z4756 u14 14),Z606,Z606⟩,⟨(R u93 Z1490 93),(R Z5655 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7644 u24 24),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),(R Z4805 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5838 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),(R Z7665 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3879,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1039 84),Z4984,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1815,(R Z6877 u64 64),Z1815,Z1815⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z349 u103 103),(R Z4164 u14 14),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1238 84),(R Z5150 u14 14),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u102 Z1968 102),(R Z7338 u24 24),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2942 u125 125)⟩,⟨⟨Z531,(R Z4495 u112 112),Z531,Z531⟩,⟨Z1404,(R Z5456 u103 103),Z1404,Z1404⟩,⟨Z2198,(R (R Z7468 u16 16) u80 80),Z2198,Z2198⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4838,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1606,Z1606⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7730,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u84 Z187 84),Z4007,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1116 u24 24),Z5036,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1832,(R (R Z7075 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2616 113)⟩,⟨⟨Z386,Z4210,Z386,Z386⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨Z2003,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2003,Z2003⟩,Z2999⟩,⟨⟨Z556,Z4564,Z556,Z556⟩,⟨(R u60 Z1426 60),(R Z5516 u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2237,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2237,Z2237⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z953,(R Z4906 u14 14),Z953,Z953⟩,⟨(R Z1656 u80 80),(R (R Z6791 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2509 113),Z7772,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4071,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1146,(R Z5091 u14 14),Z1146,Z1146⟩,⟨Z1854,(R Z7136 u64 64),Z1854,Z1854⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z455,Z4319,Z455,Z455⟩,⟨Z1344,Z5247,Z1344,Z1344⟩,⟨(R u45 Z2096 45),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u60 Z3061 60)⟩,⟨⟨Z579,Z4737,Z579,Z579⟩,⟨(R u29 Z1470 29),(R Z5590 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2256 60),Z7610,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1020 84),Z4952,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1750 102),Z6839,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2528 49),(R Z7836 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z302,(R Z4135 u14 14),Z302,Z302⟩,⟨Z1186,(R Z5117 u14 14),Z1186,Z1186⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u56 Z2846 56)⟩,⟨⟨Z501,(R Z4390 u103 103),Z501,Z501⟩,⟨Z1369,Z5419,Z1369,Z1369⟩,⟨Z2170,(R (R Z7450 u16 16) u80 80),Z2170,Z2170⟩,(R u127 Z3243 127)⟩,⟨⟨(R Z614 u80 80),(R Z4761 u14 14),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5667 u112 112),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2297 45),(R Z7649 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z750,Z4813,Z750,Z750⟩,⟨(R u29 Z1565 29),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7679 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u84 Z175 84),(R Z3979 u14 14),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1044 29),Z4995,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R (R Z6941 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2588 49)⟩,⟨⟨Z353,(R (R Z4170 u14 14) u112 112),Z353,Z353⟩,⟨(R Z1251 u120 120),(R (R Z5166 u14 14) u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u102 Z1972 102),Z7345,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z541,(R Z4523 u103 103),Z541,Z541⟩,⟨Z1409,(R Z5468 u112 112),Z1409,Z1409⟩,⟨Z2214,(R (R Z7472 u16 16) u80 80),Z2214,Z2214⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z906 u20 20),(R Z4851 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6719 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z7735,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4022,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,(R Z5059 u14 14),Z1124,Z1124⟩,⟨Z1836,(R (R Z7080 u16 16) u80 80),Z1836,Z1836⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z398,(R Z4222 u103 103),Z398,Z398⟩,⟨Z1316,Z5224,Z1316,Z1316⟩,⟨Z2037,(R (R Z7415 u16 16) u80 80),Z2037,Z2037⟩,(R u60 Z3009 60)⟩,⟨⟨Z560,(R Z4628 u103 103),Z560,Z560⟩,⟨(R u84 Z1441 84),(R Z5527 u112 112),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2241,(R Z7521 u64 64),Z2241,Z2241⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z959 u20 20),(R Z4910 u14 14),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6818 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7781 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z284,Z4095,Z284,Z284⟩,⟨Z1167,(R Z5096 u14 14),Z1167,Z1167⟩,⟨Z1859,Z7148,Z1859,Z1859⟩,(R u102 Z2770 102)⟩,⟨⟨Z483,Z4327,Z483,Z483⟩,⟨Z1349,Z5261,Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z588 u16 16),Z4741,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5603 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2261 60),(R Z7634 u24 24),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1025 84),Z4960,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u102 Z1755 102),Z6845,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u49 Z2532 49)⟩,⟨⟨Z310,(R Z4140 u14 14),Z310,Z310⟩,⟨Z1195,(R (R Z5122 u14 14) u112 112),Z1195,Z1195⟩,⟨(R u102 Z1953 102),(R Z7247 u64 64),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u56 (R Z2863 u24 24) 56)⟩,⟨⟨Z505,Z4427,Z505,Z505⟩,⟨Z1380,Z5425,Z1380,Z1380⟩,⟨Z2177,(R (R Z7454 u16 16) u80 80),Z2177,Z2177⟩,(R u127 Z3255 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4770,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5712 u112 112),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2302 45),(R Z7653 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z772 u80 80),Z4819,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7697,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3990,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1082 93),Z5006,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R Z6973 u24 24),Z1824,Z1824⟩,(R u113 Z2602 113)⟩,⟨⟨Z366,Z4195,Z366,Z366⟩,⟨(R u29 Z1267 29),(R (R Z5178 u14 14) u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 Z1976 102),Z7375,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u62 Z2965 62)⟩,⟨⟨Z545,Z4531,Z545,Z545⟩,⟨Z1413,(R Z5489 u112 112),Z1413,Z1413⟩,⟨Z2222,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2222,Z2222⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z921 84),Z4861,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1641,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1641,Z1641⟩,⟨(R (R Z2460 u16 16) u64 64),Z7744,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z244,(R Z4031 u112 112),Z244,Z244⟩,⟨Z1135,(R Z5063 u14 14),Z1135,Z1135⟩,⟨Z1845,(R Z7108 u24 24),Z1845,Z1845⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z404 u80 80),Z4228,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1329,Z5229,Z1329,Z1329⟩,⟨(R u56 Z2047 56),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u127 Z3042 127)⟩,⟨⟨Z564,Z4651,Z564,Z564⟩,⟨(R u84 Z1447 84),Z5536,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2246,(R Z7569 u24 24),Z2246,Z2246⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z968 84),Z4922,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6822 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z7809,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4103 u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1172 u24 24),(R Z5104 u14 14),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1863,(R Z7166 u64 64),Z1863,Z1863⟩,(R u56 Z2790 56)⟩,⟨⟨Z491,Z4344,Z491,Z491⟩,⟨Z1353,(R Z5272 u112 112),Z1353,Z1353⟩,⟨Z2136,(R (R Z7441 u16 16) u80 80),Z2136,Z2136⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z595,(R Z4751 u14 14),Z595,Z595⟩,⟨(R u93 Z1485 93),(R Z5626 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2277,(R Z7639 u24 24),Z2277,Z2277⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u84 Z1029 84),Z4968,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1770,Z6853,Z1770,Z1770⟩,(R u113 Z2552 113)⟩,⟨⟨Z329,(R Z4146 u14 14),Z329,Z329⟩,⟨Z1199,(R Z5132 u14 14),Z1199,Z1199⟩,⟨(R u102 Z1960 102),(R (R Z7296 u16 16) u80 80),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2893⟩,⟨⟨Z509,Z4443,Z509,Z509⟩,⟨Z1384,(R Z5435 u103 103),Z1384,Z1384⟩,⟨Z2183,(R (R Z7459 u16 16) u80 80),Z2183,Z2183⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4774,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5732,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),(R Z7657 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z721 u80 80),Z4800,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5774 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2319 109),(R Z7662 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3876,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1036 84),Z4979,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1812 u103 103),Z6861,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2557 113)⟩,⟨⟨Z343,(R (R Z4159 u14 14) u103 103),Z343,Z343⟩,⟨(R u84 Z1232 84),(R Z5142 u14 14),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u102 Z1965 102),(R Z7332 u24 24),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u113 Z2933 113)⟩,⟨⟨Z518,Z4472,Z518,Z518⟩,⟨Z1400,Z5447,Z1400,Z1400⟩,⟨Z2188,(R (R Z7465 u16 16) u80 80),Z2188,Z2188⟩,Z3320⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4830 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z7709,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3999,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1102,(R Z5029 u103 103),Z1102,Z1102⟩,⟨Z1829,(R (R Z7071 u16 16) u80 80),Z1829,Z1829⟩,(R u113 Z2613 113)⟩,⟨⟨Z380,Z4204,Z380,Z380⟩,⟨(R u93 Z1293 93),Z5212,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1999,(R (R Z7403 u16 16) u80 80),Z1999,Z1999⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z551,(R Z4536 u112 112),Z551,Z551⟩,⟨(R u60 Z1420 60),(R Z5513 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2232,(R (R Z7484 u16 16) u80 80),Z2232,Z2232⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R Z4884 u112 112),Z927,Z927⟩,⟨(R Z1653 u80 80),(R (R Z6787 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2506 113),(R Z7767 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4056,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1143,(R Z5088 u14 14),Z1143,Z1143⟩,⟨Z1851,Z7121,Z1851,Z1851⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z440 65),(R Z4236 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,(R u60 Z3055 60)⟩,⟨⟨Z573,(R Z4733 u14 14),Z573,Z573⟩,⟨(R Z1462 u124 124),(R Z5567 u112 112),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2253,Z7605,Z2253,Z2253⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1016 84),Z4930,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1736,(R Z6827 u24 24),Z1736,Z1736⟩,⟨Z2522,(R Z7826 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u102 Z293 102),(R Z4130 u14 14),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1181,(R (R Z5110 u14 14) u112 112),Z1181,Z1181⟩,⟨Z1870,(R (R Z7191 u16 16) u80 80),Z1870,Z1870⟩,(R u127 Z2831 127)⟩,⟨⟨Z498,(R Z4352 u112 112),Z498,Z498⟩,⟨Z1359,(R Z5293 u112 112),Z1359,Z1359⟩,⟨Z2159,(R (R Z7446 u16 16) u80 80),Z2159,Z2159⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z607,(R Z4757 u14 14),Z607,Z607⟩,⟨(R u93 Z1493 93),Z5656,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2292 u124 124),(R Z7645 u24 24),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z4806,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7666 u24 24) u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R u84 Z1040 84),Z4985,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1817 u103 103),(R Z6882 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z350 u103 103),(R Z4166 u14 14),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u84 Z1239 84),(R Z5151 u14 14),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u102 Z1969 102),(R Z7341 u24 24),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2946⟩,⟨⟨Z533,(R Z4496 u112 112),Z533,Z533⟩,⟨Z1406,Z5457,Z1406,Z1406⟩,⟨Z2210,(R (R Z7469 u16 16) u80 80),Z2210,Z2210⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4841 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6454 u24 24),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),(R Z7731 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z189,Z4008,Z189,Z189⟩,⟨(R Z1117 u24 24),(R Z5037 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1833,(R (R Z7076 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2617 113)⟩,⟨⟨Z389,Z4211,Z389,Z389⟩,⟨Z1309,(R Z5217 u112 112),Z1309,Z1309⟩,⟨Z2030,(R (R Z7412 u16 16) u80 80),Z2030,Z2030⟩,(R u60 Z3003 60)⟩,⟨⟨Z557,Z4568,Z557,Z557⟩,⟨(R u60 Z1429 60),Z5521,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2238,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2238,Z2238⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R Z4907 u14 14),Z954,Z954⟩,⟨(R Z1657 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2510 113),Z7773,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z4075,Z281,Z281⟩,⟨Z1147,(R Z5092 u14 14),Z1147,Z1147⟩,⟨Z1855,Z7137,Z1855,Z1855⟩,(R u56 Z2738 56)⟩,⟨⟨Z459,Z4320,Z459,Z459⟩,⟨Z1345,Z5251,Z1345,Z1345⟩,⟨(R u109 Z2110 109),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3062 60)⟩,⟨⟨Z580,Z4738,Z580,Z580⟩,⟨(R u29 Z1471 29),(R Z5593 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2258 60),(R Z7626 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1021 84),Z4953,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1751 102),Z6840,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2529 49),(R Z7841 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z305,(R Z4136 u14 14),Z305,Z305⟩,⟨Z1187,(R (R Z5119 u14 14) u103 103),Z1187,Z1187⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u56 Z2852 56)⟩,⟨⟨Z502,(R Z4401 u112 112),Z502,Z502⟩,⟨Z1370,Z5420,Z1370,Z1370⟩,⟨Z2171,(R (R Z7451 u16 16) u80 80),Z2171,Z2171⟩,(R u127 Z3245 127)⟩,⟨⟨Z615,(R Z4762 u14 14),Z615,Z615⟩,⟨Z1500,(R (R Z5682 u103 103) u112 112),Z1500,Z1500⟩,⟨(R u45 Z2298 45),(R Z7650 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z767,Z4814,Z767,Z767⟩,⟨(R u29 Z1567 29),(R (R Z6305 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7681 u24 24) u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z176,Z3982,Z176,Z176⟩,⟨(R u93 Z1070 93),(R Z4997 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R (R Z6944 u16 16) u80 80),Z1821,Z1821⟩,(R u49 Z2589 49)⟩,⟨⟨Z354,(R (R Z4171 u14 14) u112 112),Z354,Z354⟩,⟨Z1254,(R (R (R Z5167 u14 14) u103 103) u112 112),Z1254,Z1254⟩,⟨(R u102 Z1973 102),Z7354,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z542,(R Z4524 u103 103),Z542,Z542⟩,⟨Z1410,(R Z5481 u103 103),Z1410,Z1410⟩,⟨Z2217,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2217,Z2217⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z907 u20 20),Z4852,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6736 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z7738,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),Z4023,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1125,(R Z5060 u14 14),Z1125,Z1125⟩,⟨Z1837,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1837,Z1837⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R Z400 u80 80),(R Z4223 u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1321,Z5225,Z1321,Z1321⟩,⟨(R u56 Z2038 56),(R (R Z7416 u16 16) u80 80),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3025 u63 63)⟩,⟨⟨Z561,(R (R Z4630 u103 103) u112 112),Z561,Z561⟩,⟨Z1442,Z5532,Z1442,Z1442⟩,⟨Z2242,(R Z7560 u64 64),Z2242,Z2242⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),(R (R Z4913 u14 14) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6819 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z7797,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z4096,Z285,Z285⟩,⟨(R Z1169 u24 24),(R (R Z5097 u14 14) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,(R Z7151 u64 64),Z1860,Z1860⟩,(R u102 Z2779 102)⟩,⟨⟨Z486,Z4328,Z486,Z486⟩,⟨Z1350,Z5262,Z1350,Z1350⟩,⟨(R u109 Z2122 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z590 u16 16),(R Z4743 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5609 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2262 60),(R Z7635 u24 24),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1026 84),(R Z4961 u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u102 Z1756 102),Z6848,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2549 113)⟩,⟨⟨Z314,(R Z4142 u14 14),Z314,Z314⟩,⟨Z1196,(R Z5127 u14 14),Z1196,Z1196⟩,⟨(R u102 Z1954 102),Z7275,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z506,Z4428,Z506,Z506⟩,⟨Z1381,(R Z5426 u112 112),Z1381,Z1381⟩,⟨Z2178,(R (R Z7455 u16 16) u80 80),Z2178,Z2178⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4771,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5725 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2305 45),(R Z7654 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z773 u80 80),(R Z4821 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6318 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2382,Z7703,Z2382,Z2382⟩⟩,⟨⟨Z180,Z3992,Z180,Z180⟩,⟨(R u93 Z1083 93),(R Z5007 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R (R Z7053 u16 16) u80 80),Z1825,Z1825⟩,(R u113 Z2603 113)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4196,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1983,Z7381,Z1983,Z1983⟩,Z2982⟩,⟨⟨Z546,Z4532,Z546,Z546⟩,⟨Z1414,(R Z5494 u112 112),Z1414,Z1414⟩,⟨Z2223,(R (R Z7479 u16 16) u80 80),Z2223,Z2223⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z922 84),(R Z4863 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1643,(R (R Z6782 u16 16) u80 80),Z1643,Z1643⟩,⟨(R (R Z2461 u16 16) u64 64),Z7745,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z247,(R Z4032 u112 112),Z247,Z247⟩,⟨Z1137,(R (R Z5065 u14 14) u103 103),Z1137,Z1137⟩,⟨Z1846,(R Z7110 u24 24),Z1846,Z1846⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z405 u80 80),Z4231,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1330,(R Z5230 u112 112),Z1330,Z1330⟩,⟨Z2048,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2048,Z2048⟩,(R u127 Z3043 127)⟩,⟨⟨Z565,Z4652,Z565,Z565⟩,⟨(R u84 Z1450 84),(R Z5537 u112 112),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 Z2248 60),(R Z7570 u24 24),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z969 84),Z4923,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6823 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z7813,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4104 u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1173 u24 24),(R Z5105 u14 14),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1865,(R Z7169 u64 64),Z1865,Z1865⟩,(R u56 Z2791 56)⟩,⟨⟨Z492,Z4348,Z492,Z492⟩,⟨Z1354,(R Z5285 u103 103),Z1354,Z1354⟩,⟨Z2151,(R (R Z7442 u16 16) u80 80),Z2151,Z2151⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z599,(R Z4753 u14 14),Z599,Z599⟩,⟨(R u93 Z1486 93),(R (R Z5627 u103 103) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2283,(R Z7640 u24 24),Z2283,Z2283⟩,Z3531⟩⟩,⟨⟨⟨Z152,Z3868,Z152,Z152⟩,⟨(R u84 Z1032 84),(R Z4971 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1788,Z6856,Z1788,Z1788⟩,(R u113 Z2553 113)⟩,⟨⟨Z331,(R Z4147 u14 14),Z331,Z331⟩,⟨Z1200,(R (R Z5133 u14 14) u112 112),Z1200,Z1200⟩,⟨(R u102 Z1961 102),(R (R Z7298 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u49 Z2895 49)⟩,⟨⟨Z510,Z4444,Z510,Z510⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨Z2184,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2184,Z2184⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4776 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5733 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),(R Z7658 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z722,Z4801,Z722,Z722⟩,⟨(R Z1552 u126 126),(R (R Z5818 u103 103) u112 112),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2322 109),(R Z7663 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3877,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1037 84),Z4980,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1813 u103 103),Z6863,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2558 113)⟩,⟨⟨Z347,(R (R Z4160 u14 14) u103 103),Z347,Z347⟩,⟨(R u84 Z1233 84),(R (R Z5143 u14 14) u112 112),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u102 Z1966 102),(R Z7335 u24 24),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u113 Z2934 113)⟩,⟨⟨Z519,(R Z4483 u103 103),Z519,Z519⟩,⟨Z1401,Z5448,Z1401,Z1401⟩,⟨Z2189,(R (R Z7466 u16 16) u80 80),Z2189,Z2189⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4831,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6341 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2395 45),Z7710,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z185,Z4002,Z185,Z185⟩,⟨Z1105,(R Z5030 u103 103),Z1105,Z1105⟩,⟨Z1830,(R (R Z7073 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2614 113)⟩,⟨⟨Z382,Z4207,Z382,Z382⟩,⟨(R u93 Z1299 93),(R Z5214 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2001,(R (R Z7409 u16 16) u80 80),Z2001,Z2001⟩,(R Z2996 u124 124)⟩,⟨⟨Z554,(R Z4559 u103 103),Z554,Z554⟩,⟨(R u60 Z1423 60),Z5514,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2235,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2235,Z2235⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R Z4889 u112 112),Z934,Z934⟩,⟨Z1654,(R (R Z6788 u16 16) u80 80),Z1654,Z1654⟩,⟨(R u113 Z2507 113),Z7769,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z275,Z4062,Z275,Z275⟩,⟨Z1144,(R Z5089 u14 14),Z1144,Z1144⟩,⟨Z1852,(R Z7127 u64 64),Z1852,Z1852⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4314,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z5241,Z1342,Z1342⟩,⟨Z2083,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2083,Z2083⟩,(R u60 Z3056 60)⟩,⟨⟨Z574,Z4734,Z574,Z574⟩,⟨(R u29 Z1468 29),(R Z5572 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2254 60),Z7607,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1017 84),Z4931,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1737 u38 38),(R (R Z6828 u24 24) u64 64),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2525 49),(R Z7829 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,(R Z4131 u14 14),Z294,Z294⟩,⟨Z1183,(R Z5115 u14 14),Z1183,Z1183⟩,⟨Z1871,(R (R Z7195 u16 16) u80 80),Z1871,Z1871⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z499,Z4374,Z499,Z499⟩,⟨Z1360,(R Z5298 u112 112),Z1360,Z1360⟩,⟨Z2164,(R (R Z7447 u16 16) u80 80),Z2164,Z2164⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R Z612 u80 80),(R Z4758 u14 14),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),Z5657,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7647 u24 24),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4807,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z6173 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R Z7667 u24 24),Z2329,Z2329⟩⟩,⟨⟨(R u84 Z173 84),Z3974,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1041 84),(R Z4986 u112 112),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1818,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1818,Z1818⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z351 u103 103),(R Z4168 u14 14),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1241,(R (R Z5152 u14 14) u112 112),Z1241,Z1241⟩,⟨(R u102 Z1970 102),(R (R Z7342 u24 24) u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z536,Z4516,Z536,Z536⟩,⟨Z1407,Z5458,Z1407,Z1407⟩,⟨Z2211,(R (R Z7470 u16 16) u80 80),Z2211,Z2211⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,Z4842,Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6490 u24 24) u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7733,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4019 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),(R Z5042 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,(R (R Z7078 u16 16) u80 80),Z1834,Z1834⟩,Z2628⟩,⟨⟨Z392,Z4212,Z392,Z392⟩,⟨Z1311,Z5222,Z1311,Z1311⟩,⟨Z2035,(R (R Z7413 u16 16) u80 80),Z2035,Z2035⟩,(R u60 Z3007 60)⟩,⟨⟨Z558,(R Z4571 u112 112),Z558,Z558⟩,⟨(R u60 Z1432 60),Z5522,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2239,(R Z7503 u24 24),Z2239,Z2239⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,⟨(R Z957 u20 20),(R Z4908 u14 14),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1658 u80 80),(R Z6806 u24 24),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2511 113),Z7774,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4083,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1148,(R (R Z5094 u14 14) u103 103),Z1148,Z1148⟩,⟨Z1856,Z7138,Z1856,Z1856⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z462,Z4322,Z462,Z462⟩,⟨Z1347,(R Z5253 u112 112),Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3066 60)⟩,⟨⟨Z581,Z4739,Z581,Z581⟩,⟨(R u29 Z1473 29),(R Z5600 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2259 60),(R Z7631 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1022 84),Z4955,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1752,Z6841,Z1752,Z1752⟩,⟨(R u49 Z2530 49),(R Z7847 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z308,(R Z4138 u14 14),Z308,Z308⟩,⟨Z1190,(R Z5120 u14 14),Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R Z7227 u24 24),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z503,(R Z4402 u112 112),Z503,Z503⟩,⟨Z1374,Z5421,Z1374,Z1374⟩,⟨Z2174,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2174,Z2174⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z616 u80 80),(R (R Z4763 u14 14) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5688 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),(R (R Z7651 u24 24) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z768,Z4815,Z768,Z768⟩,⟨(R u93 Z1580 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7686 u24 24) u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3983,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1076 93),(R Z5004 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1822,Z1822⟩,(R u49 Z2590 49)⟩,⟨⟨Z357,(R (R Z4172 u14 14) u112 112),Z357,Z357⟩,⟨(R u29 Z1255 29),(R Z5172 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z1974 102),Z7362,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u60 Z2961 60)⟩,⟨⟨Z543,Z4527,Z543,Z543⟩,⟨Z1411,(R (R Z5483 u103 103) u112 112),Z1411,Z1411⟩,⟨Z2219,(R (R Z7476 u16 16) u80 80),Z2219,Z2219⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R Z4854 u112 112),Z908,Z908⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6747 u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7741,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4027,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z5061 u14 14),Z1131,Z1131⟩,⟨Z1838,(R Z7094 u64 64),Z1838,Z1838⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z401 u80 80),(R Z4224 u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,(R Z5227 u103 103),Z1322,Z1322⟩,⟨Z2039,(R (R Z7417 u16 16) u80 80),Z2039,Z2039⟩,(R u127 Z3037 127)⟩,⟨⟨Z562,(R (R Z4631 u103 103) u112 112),Z562,Z562⟩,⟨(R u84 Z1444 84),(R Z5534 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2243,(R Z7565 u64 64),Z2243,Z2243⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z962,(R Z4915 u14 14),Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6820 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z7799,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4099,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1170 u24 24),(R Z5102 u14 14),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1861,(R Z7157 u64 64),Z1861,Z1861⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z488,(R Z4338 u103 103),Z488,Z488⟩,⟨Z1351,(R Z5263 u112 112),Z1351,Z1351⟩,⟨(R u109 Z2128 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z593,Z4744,Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5612 u112 112),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2270,(R Z7636 u24 24),Z2270,Z2270⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1027 84),Z4966,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1762,Z6849,Z1762,Z1762⟩,(R u113 Z2550 113)⟩,⟨⟨Z320,(R Z4143 u14 14),Z320,Z320⟩,⟨Z1197,(R (R Z5130 u14 14) u103 103),Z1197,Z1197⟩,⟨(R u102 Z1956 102),(R (R Z7294 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z507,Z4432,Z507,Z507⟩,⟨Z1382,Z5431,Z1382,Z1382⟩,⟨Z2180,(R (R Z7456 u16 16) u80 80),Z2180,Z2180⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4772,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5726 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2306 45),(R Z7655 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),Z4826,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z7705,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3994,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1091,Z5014,Z1091,Z1091⟩,⟨Z1826,Z7060,Z1826,Z1826⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z376 u24 24),Z4198,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u93 Z1286 93),Z5209,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1984,(R Z7382 u64 64),Z1984,Z1984⟩,Z2992⟩,⟨⟨Z547,(R Z4533 u112 112),Z547,Z547⟩,⟨Z1416,Z5509,Z1416,Z1416⟩,⟨Z2224,(R (R Z7480 u16 16) u80 80),Z2224,Z2224⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z923 84),(R Z4876 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1645,(R (R Z6783 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u49 Z2490 49),Z7746,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z250,(R Z4050 u14 14),Z250,Z250⟩,⟨Z1139,(R Z5066 u14 14),Z1139,Z1139⟩,⟨Z1847,(R Z7111 u24 24),Z1847,Z1847⟩,(R Z2705 u61 61)⟩,⟨⟨(R u1 Z408 1),Z4232,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1333,Z5235,Z1333,Z1333⟩,⟨(R u56 Z2049 56),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u127 Z3044 127)⟩,⟨⟨Z567,(R Z4655 u112 112),Z567,Z567⟩,⟨Z1451,(R Z5546 u112 112),Z1451,Z1451⟩,⟨Z2249,Z7580,Z2249,Z2249⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3803,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z970 84),Z4924,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6824 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7814 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,(R Z4122 u14 14),Z290,Z290⟩,⟨Z1177,(R (R Z5107 u14 14) u103 103),Z1177,Z1177⟩,⟨Z1866,(R Z7171 u64 64),Z1866,Z1866⟩,(R u56 Z2794 56)⟩,⟨⟨Z495,(R Z4349 u112 112),Z495,Z495⟩,⟨Z1355,(R Z5286 u103 103),Z1355,Z1355⟩,⟨Z2156,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2156,Z2156⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z600,(R Z4754 u14 14),Z600,Z600⟩,⟨(R u93 Z1487 93),(R Z5633 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z7642 u24 24) u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3536⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,⟨(R u84 Z1033 84),Z4972,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1789,Z6858,Z1789,Z1789⟩,(R u113 Z2554 113)⟩,⟨⟨Z332,(R Z4148 u14 14),Z332,Z332⟩,⟨(R u84 Z1228 84),(R Z5138 u14 14),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u102 Z1962 102),(R (R Z7300 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u113 Z2921 113)⟩,⟨⟨Z511,Z4447,Z511,Z511⟩,⟨Z1388,Z5437,Z1388,Z1388⟩,⟨Z2185,(R (R Z7461 u16 16) u80 80),Z2185,Z2185⟩,(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩,⟨⟨(R Z718 u80 80),Z4777,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5738 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2315 109),(R (R Z7659 u24 24) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z4802,Z724,Z724⟩,⟨Z1553,(R (R Z5823 u103 103) u112 112),Z1553,Z1553⟩,⟨(R u109 Z2324 109),(R Z7664 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3878,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1038 84),(R Z4983 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1814 u103 103),(R Z6868 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2574⟩,⟨⟨(R Z348 u103 103),(R Z4162 u14 14),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1235,(R (R Z5149 u14 14) u103 103),Z1235,Z1235⟩,⟨(R u102 Z1967 102),(R Z7336 u24 24),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u113 Z2939 113)⟩,⟨⟨Z522,Z4487,Z522,Z522⟩,⟨Z1402,(R Z5449 u112 112),Z1402,Z1402⟩,⟨Z2197,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2197,Z2197⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4833 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6342 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2397 45),(R Z7717 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u84 Z186 84),Z4006,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1114,(R (R Z5031 u103 103) u112 112),Z1114,Z1114⟩,⟨Z1831,(R (R Z7074 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2615 113)⟩,⟨⟨Z385,Z4208,Z385,Z385⟩,⟨Z1304,Z5215,Z1304,Z1304⟩,⟨Z2002,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2002,Z2002⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z555,(R Z4560 u103 103),Z555,Z555⟩,⟨Z1425,Z5515,Z1425,Z1425⟩,⟨Z2236,(R (R Z7486 u16 16) u80 80),Z2236,Z2236⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R Z4904 u14 14),Z936,Z936⟩,⟨(R Z1655 u80 80),(R (R Z6790 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),Z7771,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z4064,Z276,Z276⟩,⟨Z1145,(R Z5090 u14 14),Z1145,Z1145⟩,⟨Z1853,Z7129,Z1853,Z1853⟩,Z2734⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z5242 u112 112),Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3060 60)⟩,⟨⟨Z575,Z4736,Z575,Z575⟩,⟨(R u29 Z1469 29),Z5587,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2255,Z7609,Z2255,Z2255⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1018 84),(R Z4932 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1749 102),Z6831,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2526 49),(R Z7831 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,(R Z4132 u14 14),Z300,Z300⟩,⟨Z1184,(R Z5116 u14 14),Z1184,Z1184⟩,⟨(R u45 Z1886 45),(R (R Z7199 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u56 Z2841 56)⟩,⟨⟨Z500,Z4378,Z500,Z500⟩,⟨Z1368,Z5418,Z1368,Z1368⟩,⟨Z2165,(R (R Z7448 u16 16) u80 80),Z2165,Z2165⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z613 u80 80),(R (R Z4760 u14 14) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5658 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7648 u24 24),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),(R Z4808 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),(R Z7678 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z174,(R Z3978 u14 14),Z174,Z174⟩,⟨Z1042,Z4991,Z1042,Z1042⟩,⟨Z1819,(R (R Z6939 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z352 u103 103),(R (R Z4169 u14 14) u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 Z1244 84),(R (R Z5165 u14 14) u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u102 Z1971 102),Z7343,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u60 Z2950 60)⟩,⟨⟨Z539,(R Z4522 u103 103),Z539,Z539⟩,⟨Z1408,(R Z5459 u112 112),Z1408,Z1408⟩,⟨Z2212,(R (R Z7471 u16 16) u80 80),Z2212,Z2212⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z905 u20 20),(R Z4844 u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6650 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2446,Z7734,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z221 65),(R Z4020 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1120,(R Z5058 u14 14),Z1120,Z1120⟩,⟨Z1835,(R (R Z7079 u16 16) u80 80),Z1835,Z1835⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z395,Z4216,Z395,Z395⟩,⟨Z1315,Z5223,Z1315,Z1315⟩,⟨(R u56 Z2036 56),(R (R Z7414 u16 16) u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u60 Z3008 60)⟩,⟨⟨Z559,(R Z4623 u103 103),Z559,Z559⟩,⟨Z1440,Z5525,Z1440,Z1440⟩,⟨Z2240,(R (R Z7511 u24 24) u64 64),Z2240,Z2240⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨(R Z958 u20 20),(R Z4909 u14 14),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6810,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z7776,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4091 u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1160,(R Z5095 u14 14),Z1160,Z1160⟩,⟨Z1858,Z7147,Z1858,Z1858⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z475,Z4326,Z475,Z475⟩,⟨Z1348,(R Z5260 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z585,Z4740,Z585,Z585⟩,⟨(R u29 Z1474 29),Z5602,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2260,(R Z7633 u24 24),Z2260,Z2260⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1024 84),Z4959,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1753,Z6842,Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R Z7850 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,(R Z4139 u14 14),Z309,Z309⟩,⟨Z1193,(R Z5121 u14 14),Z1193,Z1193⟩,⟨(R u102 Z1951 102),(R Z7231 u24 24),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z504,Z4423,Z504,Z504⟩,⟨Z1375,Z5424,Z1375,Z1375⟩,⟨Z2176,(R (R Z7453 u16 16) u80 80),Z2176,Z2176⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z617 u80 80),Z4769,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5693 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),(R Z7652 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),(R Z4818 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z7689,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z178,Z3984,Z178,Z178⟩,⟨(R u93 Z1077 93),Z5005,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R Z6972 u24 24),Z1823,Z1823⟩,(R u49 Z2591 49)⟩,⟨⟨Z360,Z4194,Z360,Z360⟩,⟨(R u29 Z1260 29),(R (R Z5173 u14 14) u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u102 Z1975 102),Z7370,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u60 Z2962 60)⟩,⟨⟨Z544,Z4528,Z544,Z544⟩,⟨Z1412,Z5488,Z1412,Z1412⟩,⟨Z2220,(R (R Z7477 u16 16) u80 80),Z2220,Z2220⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z920 84),(R Z4860 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1639,Z6771,Z1639,Z1639⟩,⟨(R (R Z2459 u16 16) u64 64),Z7743,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R Z5062 u14 14),Z1133,Z1133⟩,⟨Z1839,(R Z7106 u64 64),Z1839,Z1839⟩,(R u84 Z2670 84)⟩,⟨⟨(R Z403 u80 80),Z4227,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1327,Z5228,Z1327,Z1327⟩,⟨(R u56 Z2040 56),(R (R Z7421 u16 16) u80 80),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u127 Z3038 127)⟩,⟨⟨Z563,(R (R Z4632 u103 103) u112 112),Z563,Z563⟩,⟨Z1445,Z5535,Z1445,Z1445⟩,⟨(R u60 Z2245 60),(R Z7568 u24 24),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z967 84),(R (R Z4916 u14 14) u112 112),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6821 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z7800,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,Z4100,Z287,Z287⟩,⟨(R Z1171 u24 24),(R Z5103 u14 14),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1862,(R Z7162 u64 64),Z1862,Z1862⟩,Z2787⟩,⟨⟨Z489,(R Z4340 u103 103),Z489,Z489⟩,⟨Z1352,(R Z5269 u103 103),Z1352,Z1352⟩,⟨Z2133,(R (R Z7439 u16 16) u80 80),Z2133,Z2133⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z594,(R Z4746 u112 112),Z594,Z594⟩,⟨(R u93 Z1484 93),(R Z5625 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2272,(R Z7638 u24 24),Z2272,Z2272⟩,Z3527⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨(R u84 Z1028 84),Z4967,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1765,Z6850,Z1765,Z1765⟩,(R u113 Z2551 113)⟩,⟨⟨Z328,(R Z4144 u14 14),Z328,Z328⟩,⟨Z1198,(R Z5131 u14 14),Z1198,Z1198⟩,⟨(R u102 Z1957 102),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z508,(R Z4439 u103 103),Z508,Z508⟩,⟨Z1383,Z5432,Z1383,Z1383⟩,⟨Z2182,(R (R Z7458 u16 16) u80 80),Z2182,Z2182⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4773,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5727 u103 103) u112 112),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7656 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z776,Z4827,Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),Z7707,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z182,Z3996,Z182,Z182⟩,⟨Z1095,Z5015,Z1095,Z1095⟩,⟨Z1827,(R (R Z7069 u16 16) u80 80),Z1827,Z1827⟩,(R u113 Z2605 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4200,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z5210,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,(R Z7394 u64 64),Z1996,Z1996⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z548,(R Z4534 u112 112),Z548,Z548⟩,⟨(R u60 Z1417 60),Z5510,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2225,(R (R Z7481 u16 16) u80 80),Z2225,Z2225⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z924 84),(R Z4877 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1647,(R (R Z6784 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u49 Z2497 49),Z7748,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z259,(R Z4052 u14 14),Z259,Z259⟩,⟨Z1141,(R Z5067 u14 14),Z1141,Z1141⟩,⟨Z1849,(R (R Z7117 u24 24) u64 64),Z1849,Z1849⟩,(R u113 Z2708 113)⟩,⟨⟨Z429,(R Z4234 u112 112),Z429,Z429⟩,⟨Z1335,Z5236,Z1335,Z1335⟩,⟨(R u56 Z2050 56),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z568,(R Z4656 u112 112),Z568,Z568⟩,⟨(R u84 Z1453 84),(R Z5559 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2250 60),Z7589,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3806,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,Z4926,Z979,Z979⟩,⟨(R Z1734 u38 38),(R Z6825 u24 24),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2520 113),(R Z7816 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4123 u14 14),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1178,(R Z5108 u14 14),Z1178,Z1178⟩,⟨Z1867,(R Z7172 u64 64),Z1867,Z1867⟩,(R u56 Z2797 56)⟩,⟨⟨Z496,(R Z4350 u112 112),Z496,Z496⟩,⟨Z1356,(R (R Z5287 u103 103) u112 112),Z1356,Z1356⟩,⟨Z2157,(R (R Z7444 u16 16) u80 80),Z2157,Z2157⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z601,(R Z4755 u14 14),Z601,Z601⟩,⟨(R u93 Z1489 93),(R Z5638 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2290 u112 112),(R Z7643 u24 24),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3538⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3874,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1034 84),Z4973,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1799,Z6859,Z1799,Z1799⟩,(R u113 Z2555 113)⟩,⟨⟨Z334,(R Z4152 u14 14),Z334,Z334⟩,⟨Z1229,(R (R Z5140 u14 14) u103 103),Z1229,Z1229⟩,⟨(R u102 Z1963 102),(R (R Z7305 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u113 Z2927 113)⟩,⟨⟨Z512,(R Z4451 u112 112),Z512,Z512⟩,⟨Z1389,(R Z5438 u112 112),Z1389,Z1389⟩,⟨Z2186,(R (R Z7462 u16 16) u80 80),Z2186,Z2186⟩,Z3318⟩,⟨⟨(R Z719 u80 80),(R Z4779 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5763 u103 103) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),(R Z7660 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28914 ok28914)
