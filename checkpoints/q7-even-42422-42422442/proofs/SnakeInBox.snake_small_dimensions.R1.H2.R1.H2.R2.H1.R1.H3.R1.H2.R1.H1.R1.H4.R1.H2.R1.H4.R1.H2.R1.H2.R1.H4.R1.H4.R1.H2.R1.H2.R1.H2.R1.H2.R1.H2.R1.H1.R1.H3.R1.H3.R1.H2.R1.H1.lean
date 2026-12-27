import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 7305658333195195957270) (lf 57349)) (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 7084360464600666636328) (lf 35737953542185) (lf 35737953542185)) (node (lf 137453853360282) (lf 12349300792) (lf 137453853360282) (lf 137453853360282))) (node (node (lf 1122313) (lf 3244397) (lf 135255768875116) (lf 1122313)) (node (lf 127005338443943) (lf 8855247882485865283600) (lf 127005338443943) (lf 127005338443943)) (node (lf 532543) (lf 8855337970971087274030) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 882806692436803640) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750407) (lf 878288799225069596) (lf 1153040265016705092) (lf 25840603750407)) (node (lf 95119232770189) (lf 7896026202248525037592) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 738675560167014408) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194347) (lf 1130534362850115672) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312389) (lf 1080958479508570156) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 8855401011470265925660) (lf 1482805) (lf 1482805)) (node (lf 16443449541) (lf 891797947900542990) (lf 16443449541) (lf 16443449541)) (node (lf 2056435) (lf 129751768203276) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335435) (lf 3391803) (lf 135250937036836) (lf 1335435)) (node (lf 1302559) (lf 6198808649475800924176) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 109962437656616) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555800657) (lf 16375832692) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 110511187370119) (lf 3408255) (lf 8560118002699601379364) (lf 110511187370119)) (node (lf 7046766631) (lf 8855401004873196158992) (lf 7046766631) (lf 7046766631)) (node (lf 141300197728441) (lf 105565196386356) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 140754334187576) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 10940022812) (lf 1153056760107286632) (lf 11745222795)) (node (lf 7449468943) (lf 123155503644696) (lf 7449468943) (lf 7449468943)) (node (lf 119310502125765) (lf 1071941932593037320) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161873) (lf 140754334679156) (lf 7584161873) (lf 7584161873))) (node (node (lf 118207768879251) (lf 11677491246) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 7379472335485979164702) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 698140415546802196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 9530114062) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 129754720993336) (lf 9463472261)) (node (lf 1351843) (lf 8855148803294062952464) (lf 1351843) (lf 1351843)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 1044925283906158628) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399558) (lf 1080943082922598416) (lf 8707908128071660404772) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 8855148807692109463576) (lf 128104447402149) (lf 128104447402149)) (node (lf 1459205866317692932) (lf 8265105215404137693238) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 132506789404873) (lf 140754334285892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957257) (lf 963877533244899358) (lf 5435957257) (lf 5435957257)) (node (lf 4362461229) (lf 7895963154052764991516) (lf 4362461229) (lf 4362461229)) (node (lf 1933508) (lf 747682759690207244) (lf 1933508) (lf 1933508)) (node (lf 7852564533) (lf 127552476479496) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551489900690) (lf 1080963977066709046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 7084369466302363254814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1130531059751780372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 8559964871516177481748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 14496235600) (lf 1543626759)) (node (lf 125906229502117) (lf 7379472327789397770256) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575925) (lf 7084360467899201519662) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537246859) (lf 819744752580083736) (lf 1107986671322398776) (lf 10537246859)) (node (lf 3020251147) (lf 6641611576436974796824) (lf 3020251147) (lf 3020251147)) (node (lf 14430052551) (lf 8855401035659521736776) (lf 14430052551) (lf 14430052551)) (node (lf 1126030764565946538) (lf 118757658394704) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 29139004497941) (lf 1080971124227833896) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583834153) (lf 95667980976156) (lf 7583834153) (lf 7583834153)) (node (lf 62128917192721) (lf 1130534357749841932) (lf 62128917192721) (lf 62128917192721)) (node (lf 135805122822326) (lf 972852292208951304) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10330573028832560988168) (lf 963880284506996808) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925158) (lf 117658348077086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 1130512368188047382) (lf 119311441666201) (lf 119311441666201)) (node (lf 3440925) (lf 7969822183543728963604) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 8707908120375079010326) (lf 155659)) (node (lf 1302683) (lf 5829855753602429288464) (lf 1302683) (lf 1302683)) (node (lf 3825639465) (lf 8855247895680004816936) (lf 3825639465) (lf 3825639465)) (node (lf 794719) (lf 13288824902) (lf 794719) (lf 794719))) (node (node (lf 40134926016521) (lf 3285391) (lf 17181868148) (lf 40134926016521)) (node (lf 6715398561535624495238) (lf 8264961079325340647440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228243487) (lf 8855446057362144362542) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041038983332) (lf 138001057972280) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448981879765196806) (lf 878297595318222876) (lf 140750776565830) (lf 9961448981879765196806)) (node (lf 130304812884133) (lf 7379562404179991855128) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 828747552714588168) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 1071984265065775208) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 810743601377476654) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 6346436652957855711262) (lf 64325255864341) (lf 64325255864341)) (node (lf 134154915823812) (lf 972862741193359374) (lf 134154915823812) (lf 134154915823812)) (node (lf 210014640521278) (lf 738667310071709708) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 118758396592166) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 7379400270195359711248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288604825) (lf 123156577386536) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401457348688) (lf 2097307) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110510650499205) (lf 878285499884830736) (lf 9002893903664964468772) (lf 110510650499205)) (node (lf 3825541157) (lf 131951059927056) (lf 3825541157) (lf 3825541157)) (node (lf 140750441922748) (lf 8265105214304626065460) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 138001863278660) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745353871) (lf 774708756708950046) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 6420178592157042720796) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125705) (lf 1107970729612066824) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303419347177) (lf 8559919828922833928200) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615582834823) (lf 963869287243235380) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 6715398556030482104350) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1130493676355878932) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326211) (lf 134149948997646) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 17181376568) (lf 10000375941)) (node (lf 1351717) (lf 6641584550441164013584) (lf 1351717) (lf 1351717)) (node (lf 2056381) (lf 7896071249239915102252) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 1130534359360454692) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 9664225296) (lf 9076626837863919976486) (lf 9597722763)) (node (lf 101716168319113) (lf 7379454317788934766616) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646789) (lf 131953610063926) (lf 1646789) (lf 1646789)) (node (lf 132506789388457) (lf 1130522267014070342) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724123619464) (lf 10940039198) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154452497) (lf 6420241642551826022428) (lf 3154452497) (lf 3154452497)) (node (lf 15839297676) (lf 882790748511567884) (lf 15839297676) (lf 15839297676)) (node (lf 2023543) (lf 7969732104954111623176) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 900825483422752832) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 100066161770526) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 1130537656821645332) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 107762072190996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 16509747280) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 6641611572038928285712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074909) (lf 7379517380278345973806) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 1130522264866586662) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940485) (lf 900809545872900120) (lf 1153056756886061112) (lf 9731940485)) (node (lf 11611234443) (lf 7895990173451506008088) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 131954818023496) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175177963) (lf 138004547862608) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516071190675) (lf 783720904101576748) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161132302352) (lf 98966515908636) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1761491) (lf 1130538755796418572) (lf 1761491) (lf 1761491)) (node (lf 7986913337) (lf 78074720927756) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280507017) (lf 13423108168) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 6641602578033813061672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 1044920335768289302) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3408159) (lf 10066984982) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 107763145932836) (lf 1204357)) (node (lf 10478020865789331144716) (lf 6641512492847125954576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362543129) (lf 100066832859176) (lf 4362543129) (lf 4362543129)) (node (lf 778271) (lf 14496784472) (lf 778271) (lf 778271))) (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 7305658340891777351716) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 7379517383576880857140) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 1130531062167699512) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 900809546141335580) (lf 1044953867785797712) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 105563317338136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745221) (lf 891797947497889800) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856946281) (lf 1130534364192292972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836387863) (lf 864786796906020910) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 7084306415907579953182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134154915709076) (lf 1130533258372415502) (lf 134154915709076) (lf 134154915709076)) (node (lf 17248944352) (lf 81373390077966) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 134151559610406) (lf 2483101701)) (node (lf 999886538786652302) (lf 6346391609265000529936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 833265998702641304) (lf 7895990184446622285868) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101313240) (lf 828752501791981604) (lf 15101313240) (lf 15101313240))) (node (node (lf 92919001391241) (lf 774698305241579536) (lf 8707755005684329529380) (lf 92919001391241)) (node (lf 57728185999397) (lf 6641530511643681980440) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 7379562420672666271798) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1130531062973005892) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973581) (lf 864780749256523806) (lf 1140973581) (lf 1140973581)) (node (lf 131404458745999) (lf 7379409283991684235292) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595131529) (lf 698136016963354636) (lf 128106595131529) (lf 128106595131529)) (node (lf 140753663525096) (lf 7305586267904576503816) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 8855220868584682405918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1130504671472320532) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 6789140487533087719438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 127556503011396) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 7895963147455695224848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056383) (lf 7896107278036934131756) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 1130538757407031332) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 711652308504789016) (lf 8560262118987189125158) (lf 24740957888523)) (node (lf 828755251310133384) (lf 6420241640352802766872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 8855486620552901755048) (lf 1071965573368102982) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 774711505823563816) (lf 1543675923) (lf 1543675923)) (node (lf 7583686673) (lf 7379472334386467536924) (lf 7583686673) (lf 7583686673)) (node (lf 15973728454) (lf 85221547048972) (lf 15973728454) (lf 15973728454)) (node (lf 974903) (lf 7969822176946659196936) (lf 974903) (lf 974903))) (node (node (lf 31337759301641) (lf 1008911876090257472) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 8855301933377975222302) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 738675561106538518) (lf 6510288969) (lf 6510288969)) (node (lf 3277077) (lf 127553281785876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 130856380121176) (lf 11208302727)) (node (lf 56628540153895) (lf 7895990169053459496976) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 1071947981182058534) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 963877532842246168) (lf 1153030369411907652) (lf 95118293049477)) (node (lf 1417261) (lf 6715425574329711493144) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 698134917183275016) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823917) (lf 138005084799056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147925139) (lf 819749693805658147) (lf 12147925139) (lf 12147925139)) (node (lf 92487031301390908245950482) (lf 100066027552796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 10403037198) (lf 14430134419) (lf 14430134419)) (node (lf 7852597337) (lf 90169349013516) (lf 7852597337) (lf 7852597337))) (node (node (lf 119309428007061) (lf 1080981571400237142) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 94569274638376) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 1130534358420930582) (lf 778323) (lf 778323)) (node (lf 3178789) (lf 6125057705276382412822) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 127554355527716) (lf 1204359)) (node (lf 86321998758028) (lf 8264825971336519286800) (lf 86321998758028) (lf 86321998758028)) (node (lf 101717107974313) (lf 105564391079976) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827031) (lf 15838961772) (lf 1827031) (lf 1827031))) (node (node (lf 84122371432583) (lf 3219847) (lf 9076545771971115532324) (lf 84122371432583)) (node (lf 22542605918217) (lf 8265042144118633463824) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 7379562419573154644020) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 1098979474550980664) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671497359) (lf 963877533110681628) (lf 140751984590928) (lf 10671497359)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1130522262853320712) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211025) (lf 1108016360619688046) (lf 7584211025) (lf 7584211025))) (node (node (lf 47832447049751) (lf 1008901984982138926) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 6420241643651337650206) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 1130537656418992142) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303352131776) (lf 90169483231246) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 108863999754296) (lf 4630618117)) (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 499763) (lf 7084360466799689891884) (lf 499763) (lf 499763)) (node (lf 876645) (lf 891802896575283236) (lf 876645) (lf 876645))) (node (node (lf 6198790635083801870468) (lf 864770297789153296) (lf 8560262117887677497380) (lf 6198790635083801870468)) (node (lf 7046766601) (lf 6715326495137909162008) (lf 7046766601) (lf 7046766601)) (node (lf 1630403) (lf 7896107283534492270646) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 1098986071620747332) (lf 7584161865) (lf 7584161865))) (node (node (lf 5435957263) (lf 900806791725080606) (lf 5435957263) (lf 5435957263)) (node (lf 1071961176664260750) (lf 86871887822876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1044945627757707400) (lf 10403020812) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880243) (lf 107761266884616) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782210711) (lf 900819991971561526) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 7896017198347805163550) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 85222083919892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 8560027918612425900046) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3473751) (lf 118760544075846) (lf 1006706695)) (node (lf 95119098552453) (lf 6420241635954756255760) (lf 95119098552453) (lf 95119098552453)) (node (lf 1400987) (lf 117659287601196) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 1130504672680280102) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 783715955561054232) (lf 7969876246530466807864) (lf 86321394720907)) (node (lf 1044936279962468488) (lf 7895981166252251250712) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027664485213765386246) (lf 8855446067257749012544) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449976939) (lf 1107994370387132486) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 819747502097350696) (lf 14161207443) (lf 14161207443)) (node (lf 4362444817) (lf 6641611578635998052380) (lf 4362444817) (lf 4362444817)) (node (lf 130856783495310) (lf 1044920335097200652) (lf 130856783495310) (lf 130856783495310)) (node (lf 135805928259798) (lf 1153029265873731592) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945329673) (lf 12886237248) (lf 48929945329673) (lf 48929945329673)) (node (lf 100617327796375) (lf 8855337962174994251806) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1130504671606538262) (lf 15101272279) (lf 15101272279)) (node (lf 3375385) (lf 135249863294996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 134155988795496) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 6715425569931664982032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 8855301942174068244526) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1107976778201088038) (lf 15638241477) (lf 15638241477))) (node (node (lf 6346382602072256233604) (lf 10201096216) (lf 140750642348100) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 8855247886883911794712) (lf 3020201997) (lf 3020201997)) (node (lf 48933166964805) (lf 1130484879457419272) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 1044953871208480856) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 864785690951942188) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 12282388627) (lf 12282388627)) (node (lf 14564352149) (lf 747682759824424974) (lf 14564352149) (lf 14564352149)) (node (lf 1693418338862825528) (lf 108861046964236) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 972878684850667668) (lf 15033172003) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543159) (lf 8264925063722461151272) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 11007123492) (lf 2056415) (lf 2056415)) (node (lf 3309861) (lf 7969732112650693017622) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 9076545764274534137878) (lf 90117)) (node (lf 237595) (lf 16107044931) (lf 237595) (lf 237595)) (node (lf 35737953542169) (lf 7379508369780556333096) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 16845832248) (lf 6510321693) (lf 6510321693))) (node (node (lf 40133315338247) (lf 3309933) (lf 17181802604) (lf 40133315338247)) (node (lf 100616656707719) (lf 98965710602256) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309039) (lf 109962840309806) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 1130511270958104632) (lf 16443547845) (lf 16443547845))) (node (node (lf 81604190059559036492267526) (lf 756694358065217564) (lf 1153049061109858372) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 8264961083723387158552) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 1130493675550572552) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090799) (lf 1130537661385048152) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147990677) (lf 11543085091) (lf 12147990677) (lf 12147990677)) (node (lf 31339638579237) (lf 117658213859356) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564237461) (lf 1130512367651176462) (lf 14564237461) (lf 14564237461)) (node (lf 2056427) (lf 134149814779916) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597579) (lf 3506491) (lf 17181212708) (lf 1597579)) (node (lf 10551816850382935736334) (lf 6420169578360718196752) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288703145) (lf 8855401018067335692328) (lf 106115288703145) (lf 106115288703145)) (node (lf 12986944728738600517712) (lf 16846323828) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111943) (lf 3441023) (lf 9076626836764408348708) (lf 110512261111943)) (node (lf 31338833174537) (lf 117657408552976) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624304824) (lf 7896107282434980642868) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 891820488761327684) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 10469531676) (lf 1153056760509939822) (lf 96217938911367)) (node (lf 61026049810471) (lf 131951596797976) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 1130534357481406472) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192107241) (lf 140754334695542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301511) (lf 13087653934) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702859460757) (lf 7895981169550786134046) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511405016791359471638) (lf 1130485979774369812) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 118756785979406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 130854232637496) (lf 10000343173)) (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 1548467) (lf 7084369473998944649260) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 1130531060825522212) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399556) (lf 1080953530431176720) (lf 9076843009546522525732) (lf 7379454317793767399556)) (node (lf 101716168335497) (lf 86871619387416) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940559313576148996) (lf 8855401025763917086774) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 108862053679174) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79724190736521) (lf 1008895937332641822) (lf 79724190736521) (lf 79724190736521)) (node (lf 3154485265) (lf 8264898035527627112476) (lf 3154485265) (lf 3154485265)) (node (lf 1605772) (lf 1130494775330652172) (lf 1605772) (lf 1605772)) (node (lf 16443662517) (lf 134149546344456) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 1080971125167358006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 7379517371482252951582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1130533258775068692) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 90169885884436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 15570108496) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 8264916043329066860560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 91269867634726) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988683) (lf 819738699561877528) (lf 140749837041720) (lf 11610988683)) (node (lf 7181017131) (lf 6715398552731947221016) (lf 7181017131) (lf 7181017131)) (node (lf 15503794375) (lf 117661166649416) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 138003205521488) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465157) (lf 11275624488) (lf 29139004465157) (lf 29139004465157)) (node (lf 7583637521) (lf 7084360458003596869660) (lf 7583637521) (lf 7583637521)) (node (lf 1513271052884049936) (lf 1098963530625744908) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1112522164304265398) (lf 8560262102494514708488) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84122774184073) (lf 1008916274136809539) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 85222218137622) (lf 15101272265) (lf 15101272265)) (node (lf 3490077) (lf 90170020102166) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 1153056754604359702) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 6198790635077291409424) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 98967321215016) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 16845946950) (lf 6510338079) (lf 6510338079))) (node (node (lf 40134926082057) (lf 3309935) (lf 17181884534) (lf 40134926082057)) (node (lf 8486322024707362447522) (lf 8855256889685120040976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 516143) (lf 123156980039726) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 972878684984377400) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 810737553593761820) (lf 8560262136579375169606) (lf 87420906365067)) (node (lf 130303739076749) (lf 7896071238244798824472) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 1130504670667014152) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 1130534363923857512) (lf 16040911023) (lf 16040911023))) (node (node (lf 17044108140563) (lf 878300895061114926) (lf 17044108140563) (lf 17044108140563)) (node (lf 64324987297813) (lf 6420223629252828135454) (lf 64324987297813) (lf 64324987297813)) (node (lf 118761350267028) (lf 1130522263255973902) (lf 118761350267028) (lf 118761350267028)) (node (lf 210014103650366) (lf 7969732107153134878732) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1089541) (lf 3408193) (lf 127554489745446) (lf 1089541)) (node (lf 10551960982613777367054) (lf 8855139796094808195088) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7084382990303170461848) (lf 131952670539816) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1585320401457315920) (lf 2097403) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92919001325701) (lf 878288798419763216) (lf 9076680879959936892964) (lf 92919001325701)) (node (lf 2751766537) (lf 5829873772398985314328) (lf 2751766537) (lf 2751766537)) (node (lf 140750441922744) (lf 117659824472116) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 972885282054144068) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 783715955963707422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 6641539521041959993372) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147913) (lf 1130538755527983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507124990184) (lf 78074452492296) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118207768879239) (lf 1008905279020490804) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 7084333437505344225310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 747682760227078164) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 135249460641806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 108864805060676) (lf 11074117765)) (node (lf 29140078370853) (lf 6715371526736136437776) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 1098968479434702884) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 13087408144) (lf 1153022670817132582) (lf 11476787339)) (node (lf 128105521160357) (lf 7895963151853741735960) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490495621) (lf 7896107289032050409536) (lf 13490495621) (lf 13490495621)) (node (lf 132506789159081) (lf 1044943975603830854) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731948684) (lf 10603749406) (lf 9731948684) (lf 9731948684)) (node (lf 7583686697) (lf 6641602571436743295004) (lf 7583686697) (lf 7583686697)) (node (lf 14966907023) (lf 1130511268005314572) (lf 14966907023) (lf 14966907023)) (node (lf 974963) (lf 7305658325498614562824) (lf 974963) (lf 974963))) (node (node (lf 13745439023113) (lf 963875884313002048) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 7379562407478526738462) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 1130538756333289492) (lf 5973401673) (lf 5973401673)) (node (lf 3293455) (lf 108861583835156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 2097232) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 6715398548333900709904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094009373) (lf 7896026214343152943150) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 1044926383417786406) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293082253) (lf 900803493190197272) (lf 891820483728162884) (lf 95118293082253)) (node (lf 15772000427) (lf 8264925054926368129048) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 123159664394326) (lf 15503909063) (lf 15503909063)) (node (lf 132507057873069) (lf 130852286480464) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268876947) (lf 878297596391964716) (lf 10268876947) (lf 10268876947)) (node (lf 11216124835160998084624) (lf 7084369465202851627036) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1990867) (lf 140747891376140) (lf 1990867) (lf 1990867)) (node (lf 7986815065) (lf 81373255860236) (lf 7986815065) (lf 7986815065))) (node (node (lf 119309428007063) (lf 13422362691) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515577) (lf 7084324435803647606824) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130531059885998102) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 127553416003606) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 108862657576996) (lf 1335429)) (node (lf 10478164998020038606868) (lf 7084234350616960499728) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825541145) (lf 7379562412976084877352) (lf 3825541145) (lf 3825541145)) (node (lf 15101321431) (lf 16846094424) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 7969741127546529169444) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 8855301925681393827856) (lf 1384489) (lf 1384489)) (node (lf 12953575583) (lf 8264961099116549947444) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 1130533261190987832) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387271) (lf 900827138327379996) (lf 1062968266563715152) (lf 96216999387271)) (node (lf 1062952877763674252) (lf 7896107267041817853976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933166948361) (lf 1130512367248523272) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211053) (lf 1130537662727225452) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832447000599) (lf 900815593925050414) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 7379454321087469649950) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 17248944320) (lf 6051198666989325418510) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 135251071254566) (lf 4630585349)) (node (lf 999903581552459926) (lf 6420178585559972954128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495894168) (lf 8264925065921484406828) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 140752589668568) (lf 1130504672546062372) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110511187435657) (lf 783715955024183312) (lf 9002902910864219226148) (lf 110511187435657)) (node (lf 57727112224777) (lf 7379400274593406222360) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 7896071254737473241142) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 1130533261996294212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 864777994370547742) (lf 44531361898509) (lf 44531361898509)) (node (lf 855780147877691534) (lf 7895918118056491204636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107668906121) (lf 698139315498287116) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577896691) (lf 90169080578056) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 882790749048438804) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 7231862345302922264590) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 135253084520516) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 8264898028930557345808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 8265042159511796252716) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 140748495478820) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 878288798956634136) (lf 9076770953051996094502) (lf 24740957921293)) (node (lf 1044936279962468516) (lf 6641602569237720039448) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1876165) (lf 8265105220901695832128) (lf 1876165) (lf 1876165)) (node (lf 1049465172316979368) (lf 1130534361642156102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422740499) (lf 878296496611885096) (lf 3422740499) (lf 3422740499)) (node (lf 4362444841) (lf 7895981168451274506268) (lf 4362444841) (lf 4362444841)) (node (lf 14899789966) (lf 137998105182220) (lf 14899789966) (lf 14899789966)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346057) (lf 1080969474624847936) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 105563719991326) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 1130493676490096662) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162391) (lf 129752305074196) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 134154915053656) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 8264925050528321617936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058221) (lf 7379562416274619760686) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 1130534359494672422) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246853) (lf 1008889885857701912) (lf 972885277557784644) (lf 10537246853)) (node (lf 3020251173) (lf 7084360455804573614104) (lf 3020251173) (lf 3020251173)) (node (lf 8486466154191170060422) (lf 1130480481410842632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177901) (lf 135250333057104) (lf 16175177901) (lf 16175177901))) (node (node (lf 86321931657349) (lf 819749701120606252) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 7379562406379015110684) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 16845488142) (lf 16309182611) (lf 16309182611)) (node (lf 7852597305) (lf 91268860657676) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007049) (lf 14362632278) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655861) (lf 6715398561528040243240) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 1130537656955863062) (lf 778267) (lf 778267)) (node (lf 3195173) (lf 6789140491931134230550) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 129753378816036) (lf 1335431)) (node (lf 103364630364308) (lf 8855121781696298680336) (lf 103364630364308) (lf 103364630364308)) (node (lf 101717107974297) (lf 7896107275837910876200) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 16846258284) (lf 14967038111) (lf 14967038111))) (node (node (lf 92918464454791) (lf 3416479) (lf 1153012775078117412) (lf 92918464454791)) (node (lf 57727112241189) (lf 8855337954478412857360) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1130537659237564472) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745239183) (lf 1008895937198424092) (lf 1108013059601662032) (lf 11745239183)) (node (lf 3154468903) (lf 8855401009271242670104) (lf 3154468903) (lf 3154468903)) (node (lf 57729796874249) (lf 1044920334828765192) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722695761) (lf 1130538762373087342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517546404981246148614) (lf 1080959579020197934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702859493557) (lf 6641602572536254922782) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 1107970730014720014) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303352131776) (lf 91268994875406) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 12348686392) (lf 2483200005)) (node (lf 319523) (lf 7379409277394614468624) (lf 319523) (lf 319523)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 843843) (lf 1130512369127571492) (lf 843843) (lf 843843))) (node (node (lf 7379382255801213173892) (lf 900827137522073616) (lf 8781623046772594769956) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 7379409281792660979736) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728707) (lf 8265042165009354391606) (lf 1728707) (lf 1728707)) (node (lf 7584161833) (lf 1130537660042870852) (lf 7584161833) (lf 7584161833))) (node (node (lf 1140957193) (lf 900827138461597726) (lf 1140957193) (lf 1140957193)) (node (lf 1071961176664227982) (lf 6346436651858344083484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1044953874296258696) (lf 16845471756) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224480056519836713138) (lf 108860778528776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 900827140072210486) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508503) (lf 8264952079822667284510) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 972862741596012564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 8781388847497343172622) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 127556637229126) (lf 1543577607)) (node (lf 99517145063557) (lf 6641602564839673528336) (lf 99517145063557) (lf 99517145063557)) (node (lf 2056363) (lf 8855446056262632734764) (lf 2056363) (lf 2056363)) (node (lf 1597603) (lf 882796796832153638) (lf 1597603) (lf 1597603))) (node (node (lf 95117487743115) (lf 783709902542848024) (lf 891813886658396216) (lf 95117487743115)) (node (lf 1044936279962452104) (lf 8264916047727113371672) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736542807803314182) (lf 123158187999296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960491) (lf 1130538759688732742) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 864783498371137576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834157) (lf 7084333436405832597532) (lf 7583834157) (lf 7583834157)) (node (lf 62128917192777) (lf 1130531059214909452) (lf 62128917192777) (lf 62128917192777)) (node (lf 135805928259766) (lf 891787498379329544) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846101) (lf 12885450816) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015642742935) (lf 109961766567966) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 882790749182656534) (lf 14564384969) (lf 14564384969)) (node (lf 3424537) (lf 17181081620) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 135255500439656) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 7084360451406527102992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 105564793733166) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 1130538757541249062) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 13087473688) (lf 8560262135479863541828) (lf 1171471)) (node (lf 7315234853) (lf 98966247473176) (lf 7315234853) (lf 7315234853)) (node (lf 57729259987013) (lf 1130485978969063432) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211051) (lf 1130531064315183192) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268876933) (lf 900814494413422636) (lf 10268876933) (lf 10268876933)) (node (lf 16308953267) (lf 105563585773596) (lf 16308953267) (lf 16308953267)) (node (lf 16443400389) (lf 1130504671069667342) (lf 16443400389) (lf 16443400389)) (node (lf 1693418338862694456) (lf 9395896332) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7969822186296669536392) (lf 15033720928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 8855220874082240544808) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826971) (lf 16845668388) (lf 1826971) (lf 1826971)) (node (lf 3326245) (lf 8560027923010472411158) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 8560117995003019984918) (lf 90119)) (node (lf 253979) (lf 16107724912) (lf 253979) (lf 253979)) (node (lf 4362543157) (lf 7896017203845363302440) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 13154607172) (lf 1826911) (lf 1826911))) (node (node (lf 22541666230281) (lf 3162479) (lf 135255903092846) (lf 22541666230281)) (node (lf 100617059360903) (lf 7084369458605781860368) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 8855401021365870575662) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 1130512370469748792) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961376916589078724614) (lf 783715955829489692) (lf 972886377069412422) (lf 9961376916589078724614)) (node (lf 130303739125901) (lf 8855256894083166552088) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 747682759421771784) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194343) (lf 1130538760896692312) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925125) (lf 11544059948) (lf 12147925125) (lf 12147925125)) (node (lf 31339638464533) (lf 123155772080156) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449493) (lf 85221681266702) (lf 16443449493) (lf 16443449493)) (node (lf 210014640652382) (lf 135249326424076) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1335443) (lf 3522875) (lf 101166210285606) (lf 1335443)) (node (lf 10551960965571011592206) (lf 6641530507245635469328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288703129) (lf 117659019165736) (lf 106115288703129) (lf 106115288703129)) (node (lf 12986944728738600517712) (lf 16510050422) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84122371432581) (lf 3506559) (lf 7305793448880598712356) (lf 84122371432581)) (node (lf 57728185999399) (lf 8855446040869469945872) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231151800) (lf 8265042163909842763828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 1130512371275055172) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480967) (lf 13087506460) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 6198817663272125448220) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 1098963530357309448) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419363565) (lf 76974940848136) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985504407) (lf 819754099167117364) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 16845537300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 129751902421006) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 134152767569976) (lf 11074084997)) (node (lf 1400995) (lf 6346436645261274316816) (lf 1400995) (lf 1400995)) (node (lf 1548459) (lf 7379517379178834346028) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 1130533259848810532) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 7969822193439333613606) (lf 1138699)) (node (lf 128105521160359) (lf 6641584554839210524696) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940559313576148996) (lf 117659958689846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608430249) (lf 138001997496390) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724123619464) (lf 1008893184392585246) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583686701) (lf 8855193845887406506012) (lf 7583686701) (lf 7583686701)) (node (lf 1933452) (lf 828747552983023628) (lf 1933452) (lf 1933452)) (node (lf 16443547829) (lf 135249057988616) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900678) (lf 12215148598) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 7896026205547059920926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 1071941933398343700) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 91269397528596) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 15838576720) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 8855211853688846254096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575901) (lf 98967723868206) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 137999850012710) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 878301993096364056) (lf 1153051259327840312) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 7084333434206809341976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512007) (lf 8855446071655795523656) (lf 13490512007) (lf 13490512007)) (node (lf 1639371844329750628) (lf 127553751547984) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10182836929063844724740) (lf 13087604776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7583834129) (lf 8264952078723155656732) (lf 7583834129) (lf 7583834129)) (node (lf 1513271053890756624) (lf 1130537656284774412) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986913385) (lf 1153049057083326472) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 131951999451166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 972862741730230294) (lf 15101272217) (lf 15101272217)) (node (lf 3522845) (lf 101165136543766) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 91270471270436) (lf 1106053)) (node (lf 1269899) (lf 6346364587667236257808) (lf 1269899) (lf 1269899)) (node (lf 35737953443865) (lf 7379517376979811090472) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 1269840) (lf 778327) (lf 778327))) (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 6789149506826970382372) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 100065222246416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 516127) (lf 131953073193006) (lf 516127) (lf 516127)) (node (lf 7449944167) (lf 1130522266074546232) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 819740898585133084) (lf 1153040265150922822) (lf 96216999387275)) (node (lf 846771849111306380) (lf 8265006119719660945432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874309) (lf 882790748243132424) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080995317913796782) (lf 1099005862830047336) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47830433718291) (lf 819750800632234030) (lf 47830433718291) (lf 47830433718291)) (node (lf 93089501971846011145191444) (lf 6641584558137745408030) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134154915823764) (lf 1044920335231418382) (lf 134154915823764) (lf 134154915823764)) (node (lf 1720439936224313406) (lf 8560027917512914272268) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 872488965) (lf 3440961) (lf 129753513033766) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 85771570872336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495992488) (lf 7084333445201925619756) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1585320401323098192) (lf 747687708499165220) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110511187370117) (lf 878294295977984016) (lf 7969885242734605287460) (lf 110511187370117)) (node (lf 7046766629) (lf 6198808653873847435288) (lf 7046766629) (lf 7046766629)) (node (lf 140750441906360) (lf 123157382692916) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781959) (lf 1130522266879852612) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 878297595452440606) (lf 1187857) (lf 1187857)) (node (lf 131404458746023) (lf 6715326497336932417564) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 140747891343368) (lf 128107668906181) (lf 128107668906181)) (node (lf 140753663541484) (lf 81372987424776) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118209782161559) (lf 1080971125033140276) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1130494775867523092) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 17181032462) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13153992772) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 7084306408210998558736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564843) (lf 8855301941074556616748) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 1130537657895387172) (lf 1892547) (lf 1892547))) (node (node (lf 765696608578928779) (lf 878287699444989976) (lf 7969876236634862157862) (lf 765696608578928779)) (node (lf 128104447385737) (lf 8264898033328603856920) (lf 128104447385737) (lf 128104447385737)) (node (lf 15369576645) (lf 8265042170506912530496) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110461640) (lf 1130531063107223622) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731948680) (lf 13087522846) (lf 9731948680) (lf 9731948680)) (node (lf 4362461201) (lf 6715389547731715719196) (lf 4362461201) (lf 4362461201)) (node (lf 16040648847) (lf 891797947766325260) (lf 16040648847) (lf 16040648847)) (node (lf 974951) (lf 7969741112153366380552) (lf 974951) (lf 974951))) (node (node (lf 31337759301653) (lf 963875879145463872) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669491) (lf 7896071241543333707806) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 10403102742) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 9932767252) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 127557845188696) (lf 9597689991)) (node (lf 1368103) (lf 7084333429808762830864) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537279629) (lf 900827138058944536) (lf 7969885260326791331908) (lf 10537279629)) (node (lf 11745452171) (lf 8855220865286147522584) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 131955757547606) (lf 14430036103) (lf 14430036103)) (node (lf 15906726061) (lf 138004682096720) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626131) (lf 810742494416699427) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 7896026204447548293148) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 698140415144149006) (lf 1728659) (lf 1728659)) (node (lf 7986815033) (lf 7231790286609372577804) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094446217) (lf 13423370312) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 7379472340983537303592) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 1130533258909286422) (lf 761939) (lf 761939)) (node (lf 3490079) (lf 135249997512726) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 11006509092) (lf 1597573)) (node (lf 10478164998020038606860) (lf 7379382255796850196496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94298575369917379513745432) (lf 8265006128515753967656) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1843423) (lf 15570526312) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 8560036937906308562980) (lf 79791760605869320014209030)) (node (lf 2751782949) (lf 105562780467216) (lf 2751782949) (lf 2751782949)) (node (lf 12819292335) (lf 8855256909476329340980) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 1071957876786708536) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 963859940924637212) (lf 1071975465952673872) (lf 9731956871)) (node (lf 8707709974640019669132) (lf 8265042148516679974936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 85221278613512) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913489) (lf 1099009161364930670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650327059) (lf 963865988708352046) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025331) (lf 7895963155152276619294) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 1130534357884059662) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248813248) (lf 82472901722126) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 17181229094) (lf 1409392645)) (node (lf 999903581552459918) (lf 6641539514444890226704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845361676440) (lf 8855220876281263800364) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17181712606) (lf 882795697320525860) (lf 17181712606) (lf 17181712606))) (node (node (lf 110512261177481) (lf 878297594512916496) (lf 9076689887159191650340) (lf 110512261177481)) (node (lf 3825541129) (lf 7895909108658213191704) (lf 3825541129) (lf 3825541129)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1071964473856475204) (lf 1908841) (lf 1908841))) (node (node (lf 1140973577) (lf 900806791724818462) (lf 1140973577) (lf 1140973577)) (node (lf 1071961176664260774) (lf 8264852999531353325596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1044953874296258756) (lf 1130484879725854732) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443662547) (lf 91268592222216) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 864791194952532022) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796951) (lf 6715425577628246376478) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1130511268542185492) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 7305649321597894688782) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 17181474884) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 8855193839290336739344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466523) (lf 8855337969871575646252) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 140754334023716) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888517) (lf 756694357796782104) (lf 1153049059096592422) (lf 24740957888517)) (node (lf 1044928033423917192) (lf 7084324427007554584600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1613957) (lf 8855401031261475225664) (lf 1613957) (lf 1613957)) (node (lf 1080992019110232232) (lf 1098987171132375110) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 10134659219) (lf 10134659219)) (node (lf 3020234769) (lf 8855211860285916020764) (lf 3020234769) (lf 3020234769)) (node (lf 15973531790) (lf 972862741059141644) (lf 15973531790) (lf 15973531790)) (node (lf 7986667575) (lf 882780299124572168) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846103) (lf 1080969471201927232) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669479) (lf 7896107270340352737310) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 747682760361295894) (lf 6510288921) (lf 6510288921)) (node (lf 3211543) (lf 130851816718356) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 135254426697816) (lf 10134610055)) (node (lf 88859811120685952419553314) (lf 8855220860888101011472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12685058205) (lf 7896071250339426730030) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 1098969578946330662) (lf 15906709733) (lf 15906709733))) (node (node (lf 11610988677) (lf 1080971123154092056) (lf 1044942872669454404) (lf 11610988677)) (node (lf 3020251149) (lf 7379508360984463310872) (lf 3020251149) (lf 3020251149)) (node (lf 1646665) (lf 698136016694919176) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 138005219033168) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339658901) (lf 864785690750451747) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 7896071240443822080028) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 738675560569667598) (lf 14564352197) (lf 14564352197)) (node (lf 7852466233) (lf 101164465455116) (lf 7852466233) (lf 7852466233))) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558569) (lf 7084333443002902364200) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765570287955020955674) (lf 1107970730551590934) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3227941) (lf 7231862349700968775702) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 130852890460196) (lf 1597575)) (node (lf 103364630364300) (lf 83572547584016) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115288719529) (lf 8265042157312772997160) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826975) (lf 15973179502) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 3359103) (lf 7305739405685070168100) (lf 110510650499207)) (node (lf 3825541159) (lf 109960827043856) (lf 3825541159) (lf 3825541159)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 1130538758749208632) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 1008892084880957468) (lf 140753058463824) (lf 96217938911371)) (node (lf 3154436111) (lf 117657945423896) (lf 3154436111) (lf 3154436111)) (node (lf 57730333745161) (lf 1130531058946473992) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194665) (lf 140753461534830) (lf 7584194665) (lf 7584194665))) (node (node (lf 87421443301523) (lf 1080971124630487086) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 6715389548831227346974) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1130538755930636302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 101164599672846) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 118759604551736) (lf 4630683653)) (node (lf 352291) (lf 7895918111459421437968) (lf 352291) (lf 352291)) (node (lf 417835) (lf 8264952087519248678956) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 972867689868099620) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 963877532305375248) (lf 9002983975657512042532) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 7895918115857467949080) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 8855337975369133785142) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 1107993270875504708) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361882121) (lf 963859941058854942) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 6641584557038233780252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296242312) (lf 738675560435449868) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007157) (lf 9127460872) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 963877534855512118) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258007) (lf 8855247890182446678046) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076770979996205891734) (lf 1130522263658627092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 9002749776382260445198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 135253218738246) (lf 2617319431)) (node (lf 125906229469349) (lf 6715389541134645952528) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056347) (lf 123156845821996) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 1130511269750145062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940491) (lf 878297595049787416) (lf 972878680488017976) (lf 9731940491)) (node (lf 1400875) (lf 8855211858086892765208) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 131954281152576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 140750777180230) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 900812295390167080) (lf 1220629) (lf 1220629)) (node (lf 7583670289) (lf 7895990175650529263644) (lf 7583670289) (lf 7583670289)) (node (lf 53331750363153) (lf 1130533258238197772) (lf 53331750363153) (lf 53331750363153)) (node (lf 135805928128694) (lf 7969885227341442498568) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48932092846089) (lf 13087801408) (lf 48932092846089) (lf 48932092846089)) (node (lf 135801968320663) (lf 8265105202209998159902) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 1130511268676403222) (lf 14564384921) (lf 14564384921)) (node (lf 3375389) (lf 7305649324896429572116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 17181769832) (lf 13355901063)) (node (lf 100617059377319) (lf 7379508356586416799760) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 7896107279136445759534) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 140748629696550) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 734173611149213724) (lf 8707836088069808390212) (lf 25840603766799)) (node (lf 7315234829) (lf 7084369463003828371480) (lf 7315234829) (lf 7315234829)) (node (lf 40136939708425) (lf 10402988040) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 1130533263338471512) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147957909) (lf 963864889196724268) (lf 12147957909) (lf 12147957909)) (node (lf 16308920467) (lf 8855337961075482624028) (lf 16308920467) (lf 16308920467)) (node (lf 14161584277) (lf 882790748645785614) (lf 14161584277) (lf 14161584277)) (node (lf 1693418338057388088) (lf 118756651761676) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 972878684850667656) (lf 15033172035) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825655849) (lf 95668786282536) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 11141341222) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 8781388851895389683734) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 8560172038198548529174) (lf 155655)) (node (lf 1286299) (lf 5756068777307456864272) (lf 1286299) (lf 1286299)) (node (lf 31339638497305) (lf 8264952085320225423400) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338135) (lf 16845930564) (lf 6510338135) (lf 6510338135))) (node (node (lf 40133852274697) (lf 3244399) (lf 135256305746036) (lf 40133852274697)) (node (lf 127005875364007) (lf 7379517363785671557136) (lf 127005875364007) (lf 127005875364007)) (node (lf 516151) (lf 117659421818926) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 101165472284728) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 783712101566103580) (lf 1098987168514834502) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 100065759117336) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192058031) (lf 1130533264412213352) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6641530511650192507012) (lf 13087637548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 131951865233436) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443285653) (lf 137998239399950) (lf 16443285653) (lf 16443285653)) (node (lf 210014640652350) (lf 17181016076) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597587) (lf 3350935) (lf 11140726822) (lf 1597587)) (node (lf 10551960982613777399830) (lf 7084252365015470014480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101716973658265) (lf 8855446054063609479208) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457348696) (lf 16846340214) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92918464454789) (lf 3539327) (lf 7969876235535350530084) (lf 92918464454789)) (node (lf 57727112241161) (lf 123154966773776) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 109963242962996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 107762542051396) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222791) (lf 756694358199435294) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 6346391615862070296604) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 1130537656016338952) (lf 128107668906183) (lf 128107668906183)) (node (lf 141303419363561) (lf 6124949611188743929864) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171548823) (lf 864790095440904244) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 94568603549726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 738675560972320788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260675) (lf 130851414065166) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 135252279214136) (lf 13221568645)) (node (lf 1466531) (lf 6420223621556246741008) (lf 1466531) (lf 1466531)) (node (lf 1548443) (lf 100067101294636) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 1071946881670430756) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 10939924496) (lf 8560118003799113007142) (lf 1006739467)) (node (lf 128104447402121) (lf 7084306412609045069848) (lf 128104447402121) (lf 128104447402121)) (node (lf 1459221259480481796) (lf 123157516910646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789388489) (lf 972886381565771846) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724123619464) (lf 1080971123556745246) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362461225) (lf 92369446043676) (lf 4362461225) (lf 4362461225)) (node (lf 15839297676) (lf 1130504670935449612) (lf 15839297676) (lf 15839297676)) (node (lf 134706416615604) (lf 17180983304) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551422750854) (lf 13087719478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 8264961087021922041886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 1130534358286712852) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 101165002326036) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 15972810832) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 94567664025616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 7084369475098456277038) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 972868789379727398) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 864780748853870616) (lf 1153052358839484472) (lf 95117487743109)) (node (lf 11745468587) (lf 7379481339386699038744) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 123158724870216) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429734148749317144620) (lf 138004279394384) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321931657363) (lf 783720896249823267) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124825265393434640) (lf 8855247889082935050268) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12396716473473078722576) (lf 1107970729880502284) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986913369) (lf 1153056753664835592) (lf 7986913369) (lf 7986913369))) (node (node (lf 101715094462601) (lf 1080973874818842696) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 6420241649148895789096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 1130522263792844822) (lf 14564270233) (lf 14564270233)) (node (lf 3359007) (lf 108861718052886) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 101166076067876) (lf 1138821)) (node (lf 1286173) (lf 6420151563962208682000) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 7896026211044618059816) (lf 4362543145) (lf 4362543145)) (node (lf 6376054815) (lf 2056272) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 7231871364596804927524) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 7379562399781945344016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 1044936279022436408) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 1153049061244076102) (lf 9731956875)) (node (lf 1062952877763674276) (lf 8855301930079440338968) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 1130538761970434152) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 819750794189783086) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 6715371534432717832222) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154513055892) (lf 1130531059349127182) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303419248833) (lf 8560036924712169029644) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 130853024677926) (lf 1409359877)) (node (lf 855771350710796430) (lf 6198817656675055681552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845495992472) (lf 7379481350381815316524) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 141302345490649) (lf 1130494776941264932) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 110512261111941) (lf 774708755769425936) (lf 8560181053094384680996) (lf 110512261111941)) (node (lf 31338833158153) (lf 6420169582758764707864) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 131953475846196) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1044942876092203076) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 810737553727979550) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 7084261378811794538524) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 140754333794312) (lf 119310502109321) (lf 119310502109321)) (node (lf 140753663541480) (lf 6124994647185017716744) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 828747553519894548) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 6125057700878335901710) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 118760409858116) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 7379454313390888255504) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 1107975678689460260) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 734173610880778264) (lf 972868784883367974) (lf 1155085)) (node (lf 128105521160329) (lf 92369177608216) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495621) (lf 8855337980866691924032) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110461608) (lf 1130533262130511942) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731932296) (lf 774711497837576227) (lf 9731932296) (lf 9731932296)) (node (lf 7583834159) (lf 7084324429206577840156) (lf 7583834159) (lf 7583834159)) (node (lf 16040845455) (lf 1130512367516958732) (lf 16040845455) (lf 16040845455)) (node (lf 974935) (lf 8560036922513145774088) (lf 974935) (lf 974935))) (node (node (lf 48929945346069) (lf 1008911880586788928) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 8265006123018195828766) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 16845553686) (lf 5973401625) (lf 5973401625)) (node (lf 3195157) (lf 118757188632596) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 129756868477016) (lf 10134560903)) (node (lf 30239724216359) (lf 7379481334988652527632) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559213) (lf 8855256906177794457646) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611021453) (lf 963853888912908312) (lf 8560181070686570725444) (lf 11611021453)) (node (lf 15772016811) (lf 95667712540696) (lf 15772016811) (lf 15772016811)) (node (lf 15503777927) (lf 131956428636256) (lf 15503777927) (lf 15503777927)) (node (lf 16175177957) (lf 134150821412944) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537312403) (lf 810742501865848876) (lf 10537312403) (lf 10537312403)) (node (lf 7717953587) (lf 8264961085922410414108) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 1130485979371716622) (lf 16309215443) (lf 16309215443)) (node (lf 7986683961) (lf 6051207673089068548108) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280490633) (lf 1008923970718318659) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813353) (lf 8264916056523206393896) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 1071941933532561430) (lf 761883) (lf 761883)) (node (lf 3522847) (lf 17181098006) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 118758262374436) (lf 1138823)) (node (lf 103914386137229) (lf 7895891089861657165840) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719541) (lf 8855301938875533361192) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321375) (lf 16846225512) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869320014209028) (lf 3187075) (lf 9002758795676143108132) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 7896107262643771342864) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 100067638165556) (lf 12819292319) (lf 12819292319)) (node (lf 7449927719) (lf 1130534360702631992) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 963856087936163868) (lf 1108004263508508752) (lf 96217938927759)) (node (lf 1062952877763625100) (lf 109961363914776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333810761) (lf 137997836746760) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584211049) (lf 1130537662861443182) (lf 7584211049) (lf 7584211049))) (node (node (lf 47830836371475) (lf 963877534318641198) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447589) (lf 92369580261406) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1098963530759962638) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303352131776) (lf 6051207674188580175886) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 107764488110136) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 6715326490739862650896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516157) (lf 95669054717996) (lf 516157) (lf 516157)) (node (lf 843877) (lf 1130511269615927332) (lf 843877) (lf 843877))) (node (node (lf 110512261243017) (lf 864780748316999696) (lf 1153030367264423972) (lf 110512261243017)) (node (lf 7046897705) (lf 85772107743256) (lf 7046897705) (lf 7046897705)) (node (lf 1614019) (lf 105565330604086) (lf 1614019) (lf 1614019)) (node (lf 7584161895) (lf 1130534361507938372) (lf 7584161895) (lf 7584161895))) (node (node (lf 44531361898505) (lf 900809546275553310) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071952929991475342) (lf 8855148809891132719132) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 972888033719779464) (lf 698140415009931276) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577880275) (lf 101164197019656) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 864791188510081078) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1130512368053829652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 7969732108252646506510) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3424599) (lf 13288210502) (lf 1105927)) (node (lf 99517413531813) (lf 92368640737296) (lf 99517413531813) (lf 99517413531813)) (node (lf 2056371) (lf 109962706092076) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 828753601303609382) (lf 1990851) (lf 1990851))) (node (node (lf 9887652990688889487364) (lf 774708756306296856) (lf 882806687403638840) (lf 9887652990688889487364)) (node (lf 8560118005452542083208) (lf 7379472332187444281368) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 1080992018976014504) (lf 1130537660177088582) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14161191059) (lf 878297596123529256) (lf 14161191059) (lf 14161191059)) (node (lf 7583670313) (lf 94568469331996) (lf 7583670313) (lf 7583670313)) (node (lf 15973728398) (lf 1130522263121756172) (lf 15973728398) (lf 15973728398)) (node (lf 135805995245751) (lf 7969876220142187741192) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759285257) (lf 12885426211) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669463) (lf 8265042151815214858270) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 1130494776001740822) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 134150351650836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 17181638744) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 95667175669776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12684992669) (lf 8265006131814288850990) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 1130537658029604902) (lf 16443580645) (lf 16443580645))) (node (node (lf 11611119757) (lf 10939990040) (lf 1098986069003206724) (lf 11611119757)) (node (lf 7315234859) (lf 8264952076524132401176) (lf 7315234859) (lf 7315234859)) (node (lf 44535120453701) (lf 698139315229851656) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080994218402152620) (lf 17181925456) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10537345173) (lf 864785697394393132) (lf 10537345173) (lf 10537345173)) (node (lf 16308936883) (lf 8265006121918684200988) (lf 16308936883) (lf 16308936883)) (node (lf 16443449555) (lf 1130493675953225742) (lf 16443449555) (lf 16443449555)) (node (lf 7047159865) (lf 107761535320076) (lf 7047159865) (lf 7047159865))) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 7379481348182792060968) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 1130538756467507222) (lf 1827027) (lf 1827027)) (node (lf 3260709) (lf 7305649325995941199894) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 134151425392676) (lf 1204363)) (node (lf 846763051944411276) (lf 5829873768000938803216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719513) (lf 8855337967672552390696) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 16846274670) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 3383707) (lf 7969822192339821985828) (lf 92919001325703)) (node (lf 2751782921) (lf 8265105194513416765456) (lf 2751782921) (lf 2751782921)) (node (lf 141300197744825) (lf 8855301945472603127860) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 140749837656120) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 1080971123422527516) (lf 140753998102608) (lf 10671480971)) (node (lf 7449468967) (lf 8855446045267516456984) (lf 7449468967) (lf 7449468967)) (node (lf 99135164195684672269221896) (lf 1130533257969762312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584194641) (lf 1130538762775740532) (lf 7584194641) (lf 7584194641))) (node (node (lf 100615582834835) (lf 11678277678) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 7084324430306089467934) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 140747891392526) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3187075) (lf 108861181181966) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 127555697705016) (lf 4630814725)) (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 11584834534455200006170) (lf 8855247897879028072492) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892581) (lf 1130522264732368932) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793297612932) (lf 1008885487811190800) (lf 9076770951952484466724) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 8264852997332330070040) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459221259681833026) (lf 109963377180726) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 108807456308923179341512744) (lf 1130538759554515012) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 963857187447791646) (lf 5435957261) (lf 5435957261)) (node (lf 3154485289) (lf 7084306414808068325404) (lf 3154485289) (lf 3154485289)) (node (lf 15906414733) (lf 1130493675819008012) (lf 15906414733) (lf 15906414733)) (node (lf 7852679221) (lf 118756383326216) (lf 7852679221) (lf 7852679221))) (node (node (lf 7895918115861830975622) (lf 1008906378532118582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 98966650126366) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1044920335634071572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 9076536752677232869390) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 17181491270) (lf 4764803079)) (node (lf 99517413499013) (lf 7084324422609508073488) (lf 99517413499013) (lf 99517413499013)) (node (lf 9224227824150015983770) (lf 131952938975276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 891803996086911014) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 810737553325326360) (lf 1044936275599687736) (lf 95118293049483)) (node (lf 3154485291) (lf 94568200896536) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 8265105225299742343240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 140754334302278) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 963877533915988008) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362412049) (lf 8855220867485170778140) (lf 4362412049) (lf 4362412049)) (node (lf 62127843385361) (lf 1071941932861472780) (lf 62127843385361) (lf 62127843385361)) (node (lf 1112522164304265398) (lf 1153030365385375752) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560988180) (lf 963880277192015939) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7010591510958326464662) (lf 8855401012569777553438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 891797948437413910) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391773) (lf 7969732111551181389844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 134156257230956) (lf 13356032135)) (node (lf 96218610196615) (lf 8264952072126085890064) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592287) (lf 8265042160611307880494) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 140754334040102) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 8781623064364780814404) (lf 25840603750411)) (node (lf 59926403915789) (lf 7379517368183718068248) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852103) (lf 16845438984) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503521126143666995246) (lf 1071975468972752984) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626117) (lf 1008900880973979692) (lf 99516339626117) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 109961632350236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400341) (lf 1130511268139532302) (lf 16443400341) (lf 16443400341)) (node (lf 1693417238545760312) (lf 127552744914956) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972878684850651272) (lf 15033983072) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825655833) (lf 6715425583125804515368) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 16845684774) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 9076536757075279380502) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p39523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8c13b922701254a06349806704f149fe11d8151039a0edc13c88898336200c3ebc8890fad0ec6167853301810eb61d88443075949f61028609091a1e2489a8226a4f7186427085b6a4f3184c318518180fe460293bc1770b1949d630a8634838b07147e381d9207907160eb81dd1f9d07060e2801903814226844902307163f6a7a1cf2d1e860e2c79952738482012c13152718826103c579526f82aa061a936c5e30c6149ae343826aa4d30f741eb82d28afb15f430052678dba1c32932c0c901f1498e3998746a4c31ccc3418746846b111c22086170469497e08f8028a4bb12541ef525b8cb200a292cc155037d495e31f86418c821c3292ac5f90aa521fe413887e85ff1e7c43b4251847200dc17f8250a4a7060c1d55251819204aa3b0c6190c011ce68ae845f0e720dfa3aec75d0c961d828a9c20922a61802927c16f2251493612182918d5e0a42925c491231908ce30e8232904b229c21f8833104949261e192479146206e44a881aa31712648c552458eb61d641ee85b8843b081c10e52438c2e18c2920c24505d200a2909c05f242548fe8998429030d48f61dc8278a47712442515239822a053241fc7b50f3f1e7c41f84daa46f15ac39d523580361972919c69d09b712c426d5231896201ac26e522f86e6117a916c44708b20c32915c2430d561972914c279244f45043da51e18a064782912c5310d99488e30a8552a4430b0c35580710519487e04887f38fe6487644c87b6901f2244407521b8d7e09dc90cd14110ed485e44b880aa41b15d430051e1a3c248340485215a3e62132909c4b109b64846048920f907e483644b87b4a4173bc4904c7651de9481e28d85011a2548161738332a4073a6c1c28dc8a40315ac30051ff80da154a8fec65d0f021cdc30051e1896208ec3fe883f04f21d4c26e51d78e4a475c8f051fb8a5a1b328ebc58123ad47e634f86cea3ef0ffc2088cb0a3eb002c3f888970f39095611c917904a9224e232849c8f5b1eb444944c3895e130a7b6c037007e3db28f9c897107d47c68f7902b052a40628f7c2ad054240328f6c3b9181947ae11c8250a3d301bc05d45778aee18028f3c06d23cb01cc2a951e38d3e1b328f0d1e10e4a19f437b87930f2211bc31791e30416083422784590a8603bc07a84a323ce1d1c2f29133082e47928f3c64b0cae19643868029024e0ccc03f8552a3cb082c10485d90bc607043ae91e504861aac32e801d051d479636a80c11c1a389470a8cfd1b9a37f43908141077e2a2a8f1c7250f2218bc3c9854308de19f407783050e6a1d1c2bb860108a2478c25147358f021cd28f1c3952266458c22f85e301821b547078e0719fe385c390850d02822a6a8f0c72523ad477e7128e110ed638528eec4af0cca143426151db8f861fd28ecc2e708bd475e3c891d58c2a18c239ac7350c01474e1c286670076094a065c2e7019604aa8e7d1cf23a304fc0988fa0a39f3da409c8f7aa28b125c8a251cd8992150a8e5c205090a063c11347858e9e1e128e4c86f10e220ba8e3c209046547163078205032208943d1c5a1095b45f43f544ab84820114342839f059209a2061c4ad088212aa060c0c3001a03023d0c00b0f461e828e1c62923831e2c8dfc89d10d11f6e44a87daa37b090c1e982c5051d46ee3338250a37315a42dd51b78b5a13ca2bdc57b0c0146d6352828ea3670f748d051b181960c9c09551af8cee1b3a8d6c6ad23571ccc1eb875ea2370dec22f50c5a18a1dac86450d38eee1db486950e186e60f8286fd11b21ba437c3b590e0a23746ac888876f223546ae3bb876d222d46a60aa81c2903b222440e51a7896e09040298028a34b15a430047cf91321f3a442c8971109364e6ca8d930c0120ee433883aa34722643f951a18e661d7a8c8c381085d1fee2d6875e8f571eac3fd40cd841a03323d8c7ef0c521ec443947e7a3221f9a8cfc6f9067146764348628a3371abc147519984860a428cbc155037946560948338a32711dc10d5191913e21a28c7c18102de00a20bdc16b02f600a28c6c2e70671462e30e8209025208d28c4c2430d620a428c3c8390f8722443e1517b840e45ea3e8c8890fa122064488880a30b33bc3798c5ca307226441b51818d620a3a8bfc7df10d5216e438885aa2fb1eb442b517b88e208728bcc83b10ce1fe28bbc46f22b545d640b88950fc145ce41b889910f145c636e86f6a2df0b9c19a516d8d421b3236bc6d70ee21dcc81e46d7a07e1dd483646d58daa18fc36b5079a08a41cc3bb9078a2d71a9c3ad5169830a13542c8516788de128a8b2c4290945458e2129130a2c315b4014515f81e608728aec245048e117a8adc2e70625456641587df91361f7a8abc25708e60c328aac46318ad454e0ac8232902b226c40a51518976180218ac0f504be0c528a7c4d5005145361b99148a29711945bf514985ce11cc22f485388ea05d489447b38f66214c2d0514782fa07fa8a2c209034a08ca8a1c7f12283225c3fe48318f6220c289fc155005144f61048234a27715a42c65139905244de44f87e6a26b22943f6c8710fd9227644f889ca267108c898c46d094544be239830ea25b227444f8828a257081c07b87e388ee08723d7c7af0fc5086e1038177043544a6103821aa24f080c301846504254496102860b08fe089a316c0b703fd18ae31685eb0c55) (ReplayFast.packedGroup 6 0x2222447c6dd23ad21d686990c48daf1b5c83c487180b24c82373c7130dcd21be02e92b490cf12dc94e486580d64b62431c4b1252d217e03592fc90a308e48dd47858c1a1e12425c67923f5084e1018212844708141114229840a08a2127c239049d093611c824c84a708e4129421584060852108c203042112fe25784be898312bc26044c7895e131a116c2050459089e1028226844b0814112427b847609ea139c23b04e5137625884dc84ef08ec13b4275847609d226fc4b109bd20ce288934e8fdf20cc3f747e590661f92408c8711021209e438886e8f53209c3d447bd904e1ef2423c867108d1f2e43387ca9047223c4254817912a205a404c89b10111e9e44d87a69033227c40c42e591220b92410c89110a10dc644c83708f8322643e0479d912e1e7231ec8750c7917d643285f49023218c2fa480990be17d221fc823087d1e9e410843e86e320441b842e590120b92005c7a700151e963d2800a8f3b1e7400547a98f52002a96ac06525a949e62ec9278876307cc1d852b780d64ada1f3c4b907cd4b4e28392d2a4d7090493552218486488291bc781246d09463368250a46701ac9194f6d80763db28e9c2b123a5459e2489166a36301dc8d847e3840e1f8a0adc20b02b51cee3c0873a851b090c146428b84860a2a10cc2070431087e103821e84d709041354269848209a2132c24104c9099e12082668513090c14446e18f061b82279c4b909e50dfe123837e84c709041314231841208c211bc209046d08be104822ea33701ec8cd488d8d5a22328dec07b2379462603f9188a6b701940358faea6b3114c22683e0a6af00a4326828ca6ab06740145353821600a231cc6390dfd0c5e161918086230c442228316a6a31c24395534f807a13129a6c1872697007c07c521b8542486a9a4c11b02954d1e29484b90b5a0f9a8a6c0470a690cb624a914c851f0b0c038824324421aac194832d051d0e662508398a68b01c416192c2900f209c4035319856e4c62970c2a525c10a3e14793438792117a9a0c23b0d2212c4150831f04ee201c413884925ba137299fc6a70eb1486e11d831f0e2e486a90cd2190d7d4cf6023852f252116fe34885bea533054494c533b8d220bfa8e1c6092385466e12183dd23354ce695286bea66f18642dd533584860f54357828aa66718742a852c384864b0a998d261265f0e040b252a389624a8a996c6af07aa4682995c6510eb14ae62578665257109e611d8278a5c308ec34992e0a56708ec96a8325256520fe348883e825f04bc048429180f6090c1ee8290a6531a4426d53278c721afa8c0c24323014c9601781d901254c8e0908028a547165c26e486184764a8a262c4af0cca131242bc59d0bea215c44a8860a3030f4c8c053218d264ad298fc6650d1a1c5c35f531d82760242961c6af258521fe3de887f0d7d4c6e43f87bca6331c7435f531782a2073c0cd530d83da4c3298ad22701194a2603e92888af315e4300527f8a961802446c4b900fa16d4279488780ce49fa3e6c31d0d3a08ec2589315110e22344488827108620043e684df04f6066408453158db21c4c37f47c5912e1f12989c891110d1b9e17e866b0dcd4c463fe836691130efc2cd8889256d4c2e34e806b04760c7c98552178476485a987c1ef261b010c05f530b8db209dc37f8807104e2232984c0c5020d4c1e08d80c0903f227c40f843ea58b1a8c9625305847604d418e8095244e09ca95ac23b053e4ad2981c7330eb14c0631b84daa5ff1ef4413884909b312c426c52fd876e4ada97dc1ef25f3010c05d475f8ebe0ecc957c06b255e4ada97bc24323014bd60f180bea36b090c8da52f38712284296fc06b25bd4bc60358097255f4abc40352ef8d424682976c4db25d7041c3e48842a58f1a843674837906e226403592c6a42f09dc1b487fda42e1ff2974c69d00d616fa973c48f07be110c25152e58d4a0b1c965c53125954b8e01e8151098a066c41a87d3912e1f4a970c3b704f10e661cc8434a5bf4ab49548096a5634ac404940978476025a373c6d90dcd4b762c9875c846708cc92852898d4612e42939288a5b719343278028a5b312c41df9297256e4aa69548846a58b19e496251b789721a8429391b6a5af1b6438986950dfd4b5634a84daa5a7017c95652d18c6e484a967c243051d4b363518523259719e436952c98006041a963c841246548f611d805d012f1a6c91e4095812a000404b52c58a461b32961c3d5051d07960f291a8a5831a7490952bf895e4ae295ec11b02994aee2a6814ca43b487441b52b98066131295bc23b0d3a09e28dec6a5237948a611d81d1076e48a404a52b5863a09da959c847255209da958c7bd255f209c4249232a55b12c434c859509b94aae8c188408b7f16fc40352a990ce20123cfc79f10694a9e353916b0ca3194438652a5a3e621da951c31f04ed4a86257866f098916fe413884909b516f62de85f70b7d4a7e2ee91b8a53b1ccc341865ca53312bc03484fb0b364a5c94c819aa5370efc9404f89806200b47c452998fae211294bc6990b36137294ac87d2527024c3ddc8670f754a460f4806f017d0f9e356807309e50f961f2844b07cd4a3e33b86d2a3a708e48e9528184764a02946c1c30382004408c80baa51720043e4c8910f914a262d784f2a50f004400681bca50b00340df52838476)) (q (ReplayFast.packedGroup 6 0x29a49b993bf01620f2494c81ed278d4a668099299213e424c14e9380a533404c7f9859718364034858c29d201d3fce0328ff326be3fc21e4c3c91f313f7e7fc8ff30eee3fea1e4d0b1251a29a49b98071277e02c451e93a5268a07b41218041039215549bb86ab24424b3c38483b30792107c7f1815b26c2404c9e18fdf217242fc94c90a6a74b403c7f19013202e165c60d82b7203142c67cc937314d228f49469015277e02c49d290b0a79f4f3c7f853a5a01a4f3c9d290b905424e029d2c59723e2306a858d3a521614f3e0318ff71ff60a849b353bfa02a15548ea93b1277e4f3c07e93bd18fa337c384856119c14f4624b822ea79f4ef45ea53cd876e4aba9b9c07307ce47ec9e681f326e6403a9d3d0150a7e1cac06e8557005217dc0ad844b067640649d3900ca79b01cc8fd938ca7331c2436a4a69a02a29a49cc93c520294f2639386cc94d329a47cc53a3858e01c405e536b8d424c0a550ca8b03322a82534d01526d629a40f7936c94d34e8c9e4867925ca07cc2c083ad26d640542aa869f25961b3405887091f86403c806901f071204e418e8a68a7474dac9d153cb84861aac967802906f2056a9e4d36b251a40540fc9229059e4f1e2aa93770d3e4a3c2c6536ba02a01cc8fd93c727154d069a090a10542423251eca3d0a8524d69b591dc820b041449a9394a78b404c27b9010a7833fdc27b8ff4a73301cc8fd9398a72b1f243d24f6fa55613723cfcf6f1ff63fdc7fa869100ca00e43cf91dc9f17208441c4a3d9f1628f40f781f30b0240549ca814b278928f651e8f8b202a4e549da93c0947b28f49e3c1f30b0240648078773203d4f161d68a7d201e3f0c1c4901ea787165c60d8ccb06c233823d0c06304763f0c7b88fe302a200d406387a0947b40549ca8a3d1f164f060a5928d277f2a5c9ded013202e165c7f153bba0321ddc807539fa13e42e41529092947b3e2c946901500e60f9c90d93a90aae18749c681f3272a4e7c51e538d87ce4e3251ec3e5147a2a5c54381990eaa3ffa9d3d3a720394e7e058939ea76b01cc8fd4f8ba76a01cc04f8f8b277315549dbc69f25954ed67c591fb0cf2155434f86cd0e4615127c5d0151f1601cc9b74f8ba02a3e2c9b753b39c7238ec3004f8b9f164a3480a83e724364e7c0f9938aa73f0f94807900d273e4ecc607874f20414ece1529018a76318741184f8ba02a4e549b7829309e6486c34582d303e63e2a51ec3e5147a28dc3aa90a321324e7e1db83b91ffd4c068c184c0a5674c04261528da51a01bc95991fb273d4ebe7da84f71f654dae3ce8834a5674dac946c06f2566004494653a5a15e0a84848536ba6d64e7e9598047008607a49c253959f324e460998f70a70b4ddc2c5536ba5660044037928d111a079c0f4936b27094e3e8b993aaa7134eac332803d270f21e496cd183098542c68578fb521224bf434993ad228221dc35f93ab0cc2429429f90b0a5674b64037939100de4acc8fd92d9202a0a4c16382cf211a3ec484e806326ce13fc84f81e90aa64c6630a85e89f1b171c2ea8b129f174e249c38063063a09dc40087c9020e031c7c685171f154ace96c806f202a4e3c0f49291017604b49d2939f25660b0c7d890a126324272959c293202a17a430f9095a12a3ee47da8faf0e424e549195095a566159c426914123e64ebc857923321294ebe9d6909126b64ca29d6c063063a1a4c13b52b3a5fa1c8484a869d25164acc95753ab8cca1afa9d4c6a909e54e9e38a832519014e96037938f03d24e7c9d1d36f20294e867dc85011f694e7e27986a9273b17a49cdc6150aad4e6680c850d20214e4e7dc850d1f654e3e96c806f271e4e4c9c853978d221c8426d9395a42a159a9c9d01524520a4c80782c326fd4e4605f81e7201d4e3e446938da032405c3b59020a717406428b9016a7133edc28b8fb8a70f424c28b9094a517018c18e8277251604229c2d09f21461dac8505379a5524ada96cc06f25b202fc94881e326d647ec2aa93770d3e4de4368872720454de633c858aa5b301bc14992d926f20b1c8fd937ea7070e8c2c45381a6b63edc9b39092a6ff3e64809900d26fb01949b3535da6ba48ca9bcd2d900de40549b581e9017604b49bc937b9f324064809931980ca1a443909318a6f322349b9d0190eda4082860c7210e3e43029b5d0170eee406296cc06f26d607a496c815525194b66037937326d607a496c53778bee154a9bac49507c14b668fd85550d3e4ad4946815925b14dce80a806f07d60b4c9b8d21b26df40642809012a6d70fac037901526d647ec9b6d01709fe404a9b5c2d3243648a29b4c0d900514d9e919869d063a4d729b2c78f01854d8e30b913ca45348a4856850121714d8625b80dd00514d7e919869d063a0a749aec849100e09da9a0c2b7053a4252995c6ab05194c8699090ad09ee429a990c50b09fe429298cc4db10862084982c5670c3e17a297ec721215d4b8e38f838915f14b66366884b0cee163a95ac72724ea17a2959c221253b0ecc0e052978fa2002a946c1bf03864a0e24b92458c3a44f2914c51709fe42ba90dc6b109e547ee35184f2a3c3073c97151d78d3647828ddc06b2681434e35792448f9b018c3e650c5853e4c1283cc0752519227e02e928291370a8c91448998d26486a44bc66126312256353932a91231a54959488980d6) (q (ReplayFast.packedGroup 6 0x40627f8d0170a52404a1e4d0b9273e427c1db83c89f173e2c2b14891912214a48524891a15a149485347a189ea07a40f390b921264e7c84f87730d26018c3b690bd217e1e8485d8891064a1c5485682770a4a45047fd90a69f7b3ef408285c3097a14d480c87710ed640847f8901e9fbb170c8ea8a529f7f135c80c876b0ee23ec67d885549f7b40447ddc1050a4a42bc3b58771212a42d27dbc6750d9d3ed63ef91269f67111410e4fb1a0421e8480f4faf874216227cbc491094d285e80792e11fc51d7e08284f50526285c299852b0d8a0b3c3af908d21261dd43b790971fea42623afcbd51f623edc7da87750ede3ef47df87330ebd2f560318bd526ce42b25ead37d213a1dd43b790b31fea3fda50bd019020a0a4c27a90151f2e285c7d780670d261c847dd8fb510ca3efc7ee8fb70a5e3ecc9d5887722822f549404fdd8ee23fd47de4fbb89ea14a42928fb71f661dac3b886651f7e3ef444c87a11f75285e80a810505a63e5c05b80b5052613d40308fdd2152424409c87210d22136c42191f3104221dc2b393ab211e14bc9c085970baa285a854c105052613d480a869321524eb439088052282211c43b9233275642b4852c52f214942a627a876b0ee23fdc9d68805108e48cc84ad0b31feb1e842aa4fdd89ea14a42928fdd21261dac3b89099212e3fc635693029fbb0a4c3498ff50d260a4c3b587710e424eb48a0887727561afc85590a90cbe1ab48d0873308321d1a7cbc2d3020a0a4c27a90151fba3fc47cb8faf1f6a1a4c390935b212a3edc2978fb305fe4eaa84ac76b0ee23efc7de83d70f4246ec7dd4ff1a02a04141698fdd016e02d414984f5279e3fc484881390e42019434884db212a47cc43b93ab211e14bc9c08ffd8baa171c50b4ffb90ee4eaa7f8d01509ea02dc7f880630d260a4c7fe83b31ff53ff634984f504f24abc8a092fd215a21dc29793ab21493fc634982930ed63fc47fdc1c104424a2a7fbc06326ce42d27f8c293076649a495790b49fbb0a4c27a85290a4a3fc47ee8f971f6e1dac3b88fbf235a3ef27f8cff121261dac3b89099235a425a7eec6931fba3fd67ef90a69fbb1a4c3b587711fba3f7e33287210d7e21dc8a093ac9fbb3fd485591ad21513ee626d871526712f561d9875c962721dc51ed1f324651e7e3ff88052306211c91990a5269e3f721e4c76d217e1a4c13c8773228242f443b873327564cfc38a90ba820b3e64082807107924d7c082807107921e7c97947cd817e01040a5479fa02a4a341e487cd020a1e7c038921b058628f48094abb82e2056a51ed015027228f49bd900f03aa405a51ec1391626165c9bd9016926b00e48ee47a18e664cfa3cfc07124361e8405f804700821e7a3d0cffb00e2486c7fb869100ca136c421882105863f7c09c8721260904167cc900d020a0f2494687cd1fc648cc42488070d3a01943d093b1126a0ecc51e47a196261e840cc8a3d863a09ea082c105276a404a49ac93517aa063c65c4935832606445e1484b84f24aa426e418da28209e2082cf99251a1f3408293cf0792212c8f8818c909704143e6829326fd1e869d88aba820b1f341e4928d202a01cc9d4884b018202fc096802b008e01040218104831b28f49e88f92820b4ec47f180610f4224d45ea8939031a04140638f70926b018480c900d031606447b890110476277c06389348f430184475900d1ee240743d080c7064a1f1c0834f939592306c0c88b92947b2b2460d81931819212e80a928d0f9a01cc9d484f30d160a4c4258a3d201a018480c901d2022199444c4a3da02a4a341e487cd271a01cc9d484f30d160a4c4258a3d0296029c32784b90b064e9a51ec073017601049c88a15152e064c0c893d291130c7413b484b9ff63fc47fe8063064a1c5413b880122824c4c43b93270dfd1f361e490150f9a212c7d7807124364ebc9d08047058e02fa425d28d0f9a3e5c51e83c9202a019c7dc93b51f6a4ebc34e8679109603040968a690bd21b547df861f0e1e166c26f92150ac9212e94687cd1f2e40541e48a3d1f724ed49d785831f2605447da8293059e3ec40e688891f7e1a842aa92b510953ee69d08fb927260f9c2c08fbf0eca3ef23e6c3c90f9a4b8c038935f858e4bce05f804102960302971c7cd00e24dc480a4ff3a72a041a3e6c3c925c60304096935f1fe628f494690150bd2187c97984f726de1f349dc908e8f9b03040a59015025a4f14965853f0d3e406c3e6901ca6df019436a870f27823fc433c92cb0d3a29a434f8fff1ffa1594192884d228247cc13d875509bd4bce7f99012a5c74d7c167900f202a4a347f9935f059e0f2451e813925e6052c7f193c50b02160c29f8555256a407c1d68fc32036073497152f39fc60b3c9e285810b060eb48078fc325e6407a9b6c6930d3a42ba979c1cd25e54d7e80a936f1fe701cc9d48ff314794a2e09c928a9fe70f249ce4a698d421b4a51ed01526da01cc8fd938a87933e641e481f326e629a451e8041251a4f1c7f980b101324d7c807900d053a4dfa7f9c1f32746404c7f9900f201a0a749e64ff383e63fcc80953d394764f4454353c7a026019480a90190d2204e439093c389b6210c9dfc8210ac54e962389128a6c3124c11743c987923e6294cc03d25410f261e4937314d24a349df80b101324a649afc6a5051a4e642aa5299a51a) (ReplayFast.packedGroup 6 0x12343c4945da26a08a2a2dc16104255166229830ea8af11341875455830644a23bdc77b28a71eb4451481190222292a28c4910951513e2488338a89b1d543c4544b890e1d443c454458c265112a24c11726c5511e21480c2a88b17643195443822e0ce2a20c26d066950fe352828a90b7216c452543d8d0a0992a1dc0eb043950e62478417226150de0278262a86b06243a483e2a00309f41994f4b8cf60992798c48f083e129a797d0011e6201ac0348f2e9e6340047a580671e61400602d805d00be4002907c05d0a0e1a74049920f09b950ce339938aa863078c92c542f8cf650b60228266a8574ed429581ad017d4ed629593b4a853016409a808ca84f075c9c287f3012944fe03a913ea84b050404a54238d3a09daa10d38b0276487aa0fc63704ed507603b908ca83700c409d921f27ed506609d8094a82f1a4c33394158e421afaa09c67b0d9d212e2c983b31095504601993b8a03301dc80c5401805e5002a07c04b04cd50361c2824ca81713d42615409855619c41c5808d280f1fcc12953dd809e4f72a02c6732155500e30d913ca803144c26153ff8d0e014c92253fd851a0cb496753fb809e1a141d28268a7f319949d353f78cce4e2a9fac66527e74e9c04853f1891e458a9f7c6910a1200c4333887ea7db00cc04953278cce1a3438b9327271504be0168059025d4fae15e9180a7d316bc290921a90ff21fc04853e78b5616a430047f78fee094a9f2c1dd01293ee63468fb8a7c7014c93453e18ce24e2a934c2c124d1218634b8860a7bf20843dc53dd859619ec9edc39d04d14f6633b86cca7af0e1460153d58ce6130a9e9c695005a04f490953cf86e60f8a9e4c165278f1f4440153c58cf24f0e29686d2a7830edc60653bd81224eee9138276a7734e9c04953af8d46149c36953a7a5b21eda9d0c6a50da54e7e03d9268a73b1ac41464307872e0c1a9cac071017d4e4e39085010d7d4e463df80d6a71f07a48f4538d80da050c0f480baa71700dc17c91eaa70b00f49c0c38504a54dfe2998045059a4a429bdc59309bd4dce03383b704f14dc63428268a16f42dc43c536f86e612541f1536d88e6456a9b3c67b0a564d7e35186d2a6b706840ad535380de079c05f534f859a01140389268a67319ec133532b892244ca993d1a310f21afa3b0c5690ec14c162fb8630a60700fc33984c3070a4bf641e87ab04a54bce01f92ef8ce64b62971c06b0d3a2182970ca3d0fe14b5e58986bea53b0ab4288929ca56b018c18e8693242d4ace38786cc860f0c1c13152ab8ada056a951c69f27911fde3fb87d102c94a76339928da3d64a2e8bc84c2a4d31a9433d9245a59e0a34134832d04cd485634382688317062c3ce4a97952e28540c88a3aa377186c8dc51b388de128c2268312a35b1a1c133518780de079c05c50bfa5b2210285ec04504c542ee30c8556a16f468c12950b580e614ac05e50b38c3a471a858c0470a6202f2607c3eb07ca0edc60750af807e199c856d3870d7d42ae01f84c29fbf1a4c7ef501387a6462480992f6a1531a4c1538276a14f187c3cc50a580ba0a9c992509d8d3a01ac18f935ca12f00f426050958d62046c14650918de61caa847c6910a024f0a846c32f0d56466280ec15526a6496280cc32f2655404e13e8129038140469c789349ff701a49514ff98d5e46ca7fbc41f094504160828f989feb17542b34ff1891e12927eec0391fb93f8e313880910d53f762b1884f109a460c8f992b29f7f019496a832125d53ef61b983a69f631abc14647a18b0e0ea234cc2ef0cb90e6e19c845305da00a40ad83998bee155a084c15b005104160848071020a13d41cd84d700ca3ec416193451bf237ec810869909b6210c42293130fae1e8429986a5237a405c14692cf277a3f8c3b3831907664c5c80f90231f8619dc0f683990d9e0a3c394901d25ae406a3d0c06509ea4d14810869909b621048c190190f421d9480b901f0a5e40443328585098600f47e14fb18736135c0848105201e3ef429990170eea1dbc7d84fbda01e40643b6877320423eec80f4b1b8bf6154a50bd2ab25a9224626b8554873704240828b1b11223ef425e86b5142e38e471d85351f7e07cc1619345216a1d9485990b70aaa0a3c1cd84a108693efe84e876d0ee642d48598fbb8d5e4c0a58dcb1b1f76404a7decfbd215e14cc8564fbd8a5214ac85c4a17942e04123d0c7a120313eee082852b20312c6e08486b50f434eec3b5934520410f2624984a883df17542e38b1a82133e64806901502721e840f7810509ea0f24298901100ca48cc42488070d3a0c7413d83b310861f240848107000621048c192a11fc60efc7fb43c9820a13d43d0937d05424062084c3c902112f5633580c700720bf406b918709851e8680681051fea04143d08ff0942f14a480b47a1a02a041427a8fbb23e240643498721275a450443b93ab20211e7e24992448793088494e827a83df403408281ef03e607b41e4852b0a624e123afc69f0cea1c8c36743c983de079c08283c91f7e285a1e4c1ef03e63ef480b41ef820a1d7c27a81ef0a6614ac8588bd483df018c27a934126ce4d040319015027202cc27a8fdd11221e841e484bd0a5207bc9b690af0f3e22221e4c3c91ff13f7652885c71fb93fde81092ef203d3fd62959012942f019427a92331092201c80b81f3142e)))) (q (q (ReplayFast.packedGroup 6 0x14846af8d290b5a4ea29f7cd3d0062199c26150d3a1a602440e4805b27dd4cc615c91ab0972082c10682410d02469c0148d490056013c699933121a655dc0e493efab1e34da998c7b70f76460c43e92a1263e4eac6b18d5f0d1e1a4c36e8d671a821ccc91551ab841608346a691ab0d22017c8d38d4900664cb6aaf93aaa5db00b4abc51ab9a7a35348a7c05f27dd3fd633290ac9f7f17ec2a84e9980d62262725c0c702623efa6e8c54d0291368603292ec9ad70ab49fb46b78b5a4cb21d0c54508b2082c223820d0d6e0e846788d0d0cfe469c1868d01055a4c9c69086dd1a5a1c9437b4d25805a082c1049419012207240ee81d300ba38c46e895611c590e8615c85c30a8a11641058447041a1ddc3b8876b0742469c1868d291a4a358c74c8e4b28364c9c02e80591e2a39d46cb83d5211934a615c8d671c9e506c993805f00b23c6476c854d1b353496106820b234e0ae42c38d251d3e35ac7298da12ada4fda692c5870e66083410591a70cfe0ae422384550e8e0e9c692870f0e4a34a47fa90d31b43082c10481c903a607646d083d70379434e04a9419028235427fac68d0bf617fc3db87bb0f9e21f435f86671a7a40546d3802d27a6076499893b302a21ab46e885b5235534a615c8d5f1c8e37149fb81d92ad9349633f84b70416083437b8655229d0e862ff8e811d720e8475e46b78b86151425e87770ee21dac69282b90d6d34962ff8d091a4a34a41d0c67d0e660e842c546b78ed61dc42e1803327f24ae441a9183228247cc43c931f0d6e4eac3908ff52b26434c02f95950b9e024a869d0d31da93fd602e827706a2024235bd3f92572460c43c931f107220843b584bd0b8617fc34886930d6e16247fa90d38bf617fc76c8e5f0e66434a7fad59302823fd404a53f980664fe2acac05f09b9564e6a88eeb025e15346c255918dba48aa7d7c5ff0b16082c10385ff1f5e061aac7c20b041216bc0df558d84be0c3292dc20b041a195c92d558980be0abcac4558b854656260ee8092a5b7082c10692daab0f17ecac2c69f0d461542980c09126021edaac1c6752b031c8c366557f87722ffaabec6790a5a4e82abdc6850b1d55e615c953eaaef016c0e5808caaeb011c021858aaae7031c09880d6aae316041d74f8b9f16130aab7c51b0a9a3b2aab6c7f90f765062ab5c7c101ad220e441883b09855556aaa87f8aad3468c4065567aace014c0238d00aacf34340228e34aacb050409d8d50aac70f4c943556187a606f2aafd31b01215576305950aaab70c840988366aab31a9414647fd863e1a5c02e83670ffa09daaabc5ad07c5555641d84c69b27364c190831d1ce1364e2fd85ff1af20c7c6c955539cb60c746be555186a22602aa5c20b041a552aaa7c0b50d9614e2aa6d2270121552e13382410c8a00a2aa4c47f0939551eaa185312a8b551414a82ab1a095516716829f1a01550eaa182ad054238b2aa1ce41052a39aaaa0d183254154fe348921292d7082c106896b12d200a2a9ec191044954ee358807f27fd10ae0c18177085554e613e842105b154de0be842703f554d637486ef0cb954ce1228243066554c6301945aaa5f06c40db8028aa5b13242a0552b8c12080c3018808aa5315a42ed858aaa4f0bb419c5525896e1502a91c609289646fc3135521892e186c0dc91c6aa3f125c0d2822eaa3b186c0d38230aa37186c0d391c6aa33125c0da822eaa2f09f492e82d908a61c9c19a55158c0653faa89c60329fe45fc31355118c0653fc8bf86288fcf1f9c315550f8d82139c29a550d81e6087aa85c2292a131f9c31355078bba5392a82c89d226e1234a6382290df203ec2ac55038c321562a80c5690c3213842ed927b0b721d240c4927ca9ff11ac0698214a9fb1c9419a54fb84fa0cdaa7cc11509da1552a7bc0cf01f6052aa7ac09b029952f624694bca9071114220827f290553ce07694eca9e302c40a7433b84fe0b4219bc33b089a0cdaa77c0cf29db05dc10c54c588ea5312a75c11b29d31c2419c54e7880a0fe464854e582ee162aa71c27d29c34d6419a54df81da0862a6ec4910669536e357828aa9b315c40ad54d789224592a6ac4ed0aa5534e35d8c20a9a311c410d54cf80ee0a22a66d2f70aa9532e446921b07c1532637e94c7891a18443c554c582ea087aa61c49122c51946325865087430e843a348258ea20db44128788a9830bcc1c654bf8f1a52f689a822ca33f03ec8cf54bb8d020992a5cc6fd0f0d52de13e8334a96b03b48bd54b3887a0bcc1c754b182fa07d2a57c28524b952b637886eb0cb952ae052814ea9531204a40c60d2901529e3a794a589021e227fbc48f1fed528e17394a182360ccaa4fc85b0b41527620e84a2a9372274a25c6092895525e0739496a9331bf43c5549781b600a2a4ac10f0199524e3a4818907c95246308944aa91f03bc0a747e38fc644a402480df02ce00a2a46c26d0781522e40d87eaa9131aac145543b88ee50eaa43c70906695216142948382260ccaa40c74f0f1151fe075821f06260c340b9947aa8fb0c34a3dc68104d151e62379450a8ef15a42dc5475a48e0f02a39c36d0ea209bc1e0881b1146512aa38c751197151be2ef91d4a8db05f41d5546b8bca4752a34c077005118ce30a8632a8cf03bc2a254658de603bc18954638c2e4512a24c499289151862e3862aa8bf) (q (ReplayFast.packedGroup 6 0x356468d8ee51d965594105820d0c7246ac720463980be140c01682ab25a25082046c18b011a3852115c50f22f23e22046c5451a2202342a1420184023aac2878ee08403144c28c8ea6831b1844a2f408d8a8a19d4106820b09720234121802908b2111c2fd8455234e148c028830d2436155c0c695650c7233dc6829211074e080444681fb04562b5c17c90151c7a349472387b915eb1c649df4201a42234842238455074e486c2fd85ff0b7606241009189035a08ac56b82f91c7a38c43b78e4e95af081c5a88c3b15ae05846dd81dd1b5d08ae2238455074e34f46998d4503ae0e1457a4201841203ec1008207023609f451d8a2914c229f4543846906da12343088cf1045534869ce8d098236293a682c5fb0bfe0b148c08d0194d216ea67bc20d041612e4121802900a2148c8d386b119ee0b149e14cf7841203ec3588201088e081c22a83a7110a466408d8a3b1452298453e8a8708d20db42468611045233c63f487a705e60bd469e46398a8a02342238459041a082c8d3830d031a5594291921b0b2612e4121802900a200ac35886391aa234f46998519055635548db92891ace34dc02d8151039655dca0487b51ac61f4c947819b058a0eec6a246398bf6148c2ab921b041a082c25c8243005201448d3802b088e115431c90151b720be467b8ee103b233c48de83a71d0e0e1452d8ad3023606b48c44cf18556378cabb87b72346503467892cc99ef0aac35892891bc6016c0e5957728121edc77791a3251e5034678c2c51d0d18e6291921b041a082c25c8243005201448d3844708aa146431c9189273a0b141d388851c7a36ec74582f903ae0e1456981ad03f522162278455236e4a241f146398a46083410584b9048600a402891a70cea1ac408d88851c8e0be49598638910b148c106820b0972090c0148051234e19d435887190c720be472987290d9918e633a8a650e5218e452282ab278638f231cc447089e1154162827d074e129452e8a5b14be0fb474f418d841a082c25c8243005201448d384bd19e2345469095670e320be49668cf7088e11541628d09074e0e1461f87291a590236105820d011a33c468a8d05027e06346f78d21063e1a5c38c8543234e340401b82f906ce203440591a3110a18e48f54defab46150a688cdd10a8506360468d051a22151433a820b0bfe0834149829d2a8a0634684408d8a8a344433a820b0bfe08340468293053e0ad4aa28e57031b469c9ee93af0b1502362a1818d011a350402e9565041608348d395a3211a357c6a4c091244e21820c6c08d1a823544ab28d110416083428785191a9235548d395a30b064a248468d5f1a6634dc0e59314811b5594688820b041a00b473e8543234e02347318e2d0a32399c2c192891b56375402d81cb2812160473a408daaca39f468885432b4600b402e92ed1dd6146477f95a1236e4a240468f191bde1ed434d83bf0319568e6888dd10a89568677f8583251237140e58deea5db116410685fb089e082437c833525da155aacfce630a1e396a98ac05d262a2182aceceeb0a1e3ad273ece7d0a85566e04a957703b237549448e66a2f345e49ea4e7daaca3444351854508b2082c223820d234e148c1868dd12b36017473e559b841a082c8d386752b3639f67318e711c5a1c6417c8c550e5239f2acdc02d01221ee441087b522822184366870f0ac63baa6e8c723258934460c584590416111c1068d591a363b94735813b053e566c7848d111d5e469c1868e4105aa0be46e88a449a23566c784805d053e04ec016850f01221edc3da91832282130c31b886f1a21566e02e829f027600b4105820d0e320c7c4308801100a203c3dd836701220be42878e41234e3abaaccc145148d565e1058207009e0e740f881869d1f0ad474755939a8239c472f8e4b1af155e601680331a9155b62fd8558a7ef4fdc9fc8a5f068a2a4a9fcc341069e29929fbca5914ea0d6c53652d38d2a484a908c2ab056a38c28edd1db01ad450e8a18860a11b00c40168d3c9f130aaca194d118a9a363267ac05f24224b4a458c3330e190e8616086ce831742341d0820b041a34348d3818b19e2340468a82f9006e0ab49fb85010fea34443e1854d2ae633d20c5c44708b2083410583a11a1a469c186908d09ea082428e82b90a361424ab28ee11aa23e2480a8ec304720be49fb854d27521fc43fc81491b0a16bc3dd88b11462031c02c8de3031650a2846c3a10416083484691a71a1b343428a851b1d4d343668a850d1a1942361d0820d041242346788d211a02345438b82f9055a4fdc09f87f5101e556c1b38cf506324bb60a7812aa11b082c106851d0572145428d85092aca3a9c7708d511f123bac80a8ec3096e1c5c17c93f70fea1fe440787bb06ce0c7c731824327d200a46f180512aee36e2694ceff263e3aaa1d0ccfd05720e842a29565211a35546a887211a514236106820b23564232869d58f1bb5423667e956507424bb48468df921a64fe2ab0c32f1c59423615c86b50bf617fc9d9941b264e017402c805b1da2397c6c08ddf20324234aafc3d305b54fe615c941b264e016477f854d1b114fbe068879ca663082c10691aba34e150a869c2b927ee506c99387f900b2016c3dd94190392563c6f7854d1ad934a68d593311a7a199c01890d30f6e1eec8c1887d27de1afc6a4868d0d1e) (ReplayFast.packedGroup 6 0x36346dfc02d1a713636745808d0206340403b8e190e4a3b746df8d8d031639aa6dfc6910a123a2c3e092129b2f1b74392870c9a6334c42848d8d8a063b92698cecb0a363b0a686cd7525aa391a680cb1b02073a2c04680810f82386422c844f00fe01e41998103245a0b540a4920f148e4844522834514a91f1e7358e71263e396a081c081011a01fc3e382d900f201f402b8e8b1a02040c6c6851b1b09040e04087c11a62146c686851d1bc635447318ee1005a031c18e8583020636e43da95769a6335646f48e6b1cfa3b9401680c70a32040c77c87b52b2e55dc6df4d0180f201f403f80570f8234046ac8de91b1a39ac73e954a9a031f0402b807f00fa01e409785fb1a02155a097cd851bc63544731812f005a031c18e945e9a03006c70c86dd0d020074354865d00f201f403f80570f821c846808d791ada34c4349802d01221ed43dd914110fa4a6c35f8d9b0cc61ccc6cb4d0180fe1f0409787b522824eb46fe412f825e34e23e3c08d00f201fc74580810f821f1c73e8d0100f213940a48a4e9a03146c3e5ce63063a36123e3c44f011a01e422c807f06663a2c04095988f83386414987cb1c024894680896b011a01fc14987cb1c0234044b5808d244a01dc70085fb0ab21b743e5829308aa17fc9128de505720aac7658d8d1c82017c09a868112d602346ac801d001a00b4063922b04d2099c1cf82f10e764cd418c81070f8e1f04ab94de585723a3a3e5ce53052619d43e5896b1bca4b1a729c5fb2b0a11542ff87cb052625ac046800d267219d4134801d04821b3c375865d1a5b1d0c39d496b809625aa3e5c7cb052655143528e5312a634b2729c7cb2a8a0a4c15586a51ca6254e33a8952a3bf013c2c84faf8092051a700c7cb19f934066fc82b31c2933de0d681f899e3078c05c496b8d020c2c13347cb99ee37f40388cf1052602344b587ca99ef33c414e8e0099e30a4c7d781f32aca33dc96191df03e617ec0f385ff258616ec9da8cf099ef3ebc0f381f3052617ec2ff8cf724ce19d42958d01276933de67b9266aad3050c0464cf7852633daab2c29300da01c403992670bf655924b5c30b12d555963af85589f5f3ebcaa3c00d00820232727c20b041a393a7d7d5671f5d550e0368b1a9f5f551cab28293017e02e404681432ad2550c2998faeaad3082c2fd820d04860342aa3d5650526559c05f8e310486551aab3c5fb23cd559614985fb0d02099c18591e70119554e90e93248fef19c41c587f6aa9700b409780c728bf040c3da53c385964eba9cec29f063a07441db9429244e09ca41bc83727a94e5e105820d048601fc01453318ce600fc90fd21f23d5359e103820d01f201342a0463b8532024211dc20b041a359a081c23b0f8a450413b8273020618ec0ca879ca65b184411453118a0655ba976c661054e1afa959cd0d265a3a9a6f2cde524224aca968ceeb10c2398a960d13909394ace04680791f7d4a5e03f939c9bcb484490745cd8b9a06446f2528b8a024e5a933ce15054237f2912c29f057239aa908c7251c51483e2fd8556a3c70c7452351ab8c22524489a91caa30335ac8bcd56906cd3e2698d88969e1b140c9e94eff863e4c444304eefa52e059274fc1d30b2e483a745c08d1a7204c409d8d7100da33f272bc03f0ce64a2ca194e3d9cae38f427d85111d8d395e7518eaf0a0a3aaa71ece3d1d95393e3228647005138f627c8ef89bdf14042868ea281a300a425c8552811b023406882431cad367e25c855092d70114aa549538e521b3a3e5cdf905523802068c08d0a8a1164223844f041a0824998830d01a2367c3e583351f7e04ac4a982932a8619d4ac3852b0da5254e09689531c7a34e24a9ce4f12d51f2e0688545011a3834998844708b20c344a98def0f95367e0688953088e1164998830d1c1a02342a28d9f1bde34f26cfc7cb1a7b37f418f8e1c8f9717ec2ff854d1a9a4ecc76582f91ad61c843fc883b126a3a8c76e8e310e4a2602068c459266238340468545089e0ccc69e80d11b261f2c71c803705f239f46b587f50ff21f0c41d8d9f126a554a6cfd573008e4b6c93387251b3d39f66c6831d1cd538e6716831d1ae91f2e2fd87230a864b142a940d19c1a34f409f844f08b20ccc4a9844726620c342a282070bf639f44b4890505f2034471c8e2d1aea018c2a18557020e1f2c4028dd11c5a550c9d68e409cfb023472bce310a85393e52c80a717cd38c6105820d096e011c0144d3d92a60234105820d1a9a12e469e80291b5f011c2a14d3d9c1a113c22c83331a8234c409c831d029622ca4a9cdaf09ae111c22c9331061a383404685451a7a3efc6f785432a8604fc105820d008e00a47188e4f1bf20be44a980b5115d393e4bd8e3d85f237e2718c44708aa140427f8e411df216042c182f91e1a36fc1d7838b12dd37be2a2808d0cea561c39192250a8534f626b85fb1a8234f42a18def1ab214c468885509bdf0a542808dbb9626505a6d7c4b70a85359e12080450051349622c844f041a0824095854d0669254e105820d12a2254c0144d2189ae3efa68dc38717d118e672d818b853e4b02002c4f70072158c7ee884f000a55aa046c08d0bf615442a2818b011a18e433a87230d3e47343664d118cea1c8c8f14d0581221edc8c192d1098533de2fd8cf18ebe154261dc6a50d9d2b5e38c85628c73))) (q (ReplayFast.packedGroup 6 0x1f1e02e809103161edc75195411da90da6006808d009a0da427e850f1d850da675185031d4d020e006808d009a040c70c8459089e1a8c041826d06d246dc94485272b060cd43e38e0d0a1e38123e3c455089e09b41f48d3d1c4a37341df8c6886d30174351804b009201340158013001a005470c86750f8208041b487c71b4e36e4460c141110b024497787b68f8f0134100805d00561f043e387b70f6a460c8a088610986012c3e08e190c6e19cc13b8e4706321eaa3e3c091264a050477047ab8dba1316391870c86d3080402e87c11c3236cc71a8ea71d5613140a09325262a50243da8eb51d72450436e865d0e663af434d886f0a9a35f2041ce190206003404680cf0092012c04183690f561f1a438c673284d20ce33993848f8f17fc006808d009a01242c547ab8d46003433a84470bf611548db92890a4e560c3d58557074e221407d918902361f1c0a08db9202a3bcc6f18e87070a0eec64847c78412081c5148a3b14fa1844246846904521fa43ef82150422180c0b08a990bca28521b4c08302060034046804b0092013401587c11cb636ac71686731cc605049d3959a8107040c006808d0096012402683690106567c081800d011a012c024804d0056386433a87c10a1e08046dc901525121eac3398de31d0e55dc3f993848107143c70c86750f82398c6dc8083010e143c27a91fb0b26080480a91b7251219cc7798de302a21eac743938507761fc43e9819a8f570b149d74369801a0234024804d1b66396c262836902823a9a262c1d9098a3aaa1b4c00d011a012c0268e35009236cc08184f500561f0410091fb0b261a8c8db92891d7a376c02d957702a250243da8eb90fa64a3c0cd82c507763a02081ce1902060da470a851b0a2a3402262c1c90396434a1eec241009600a21b4ce15020638641b483dd006634021eec10306d234c41b484c50f820f743d5805700f21f1c73147ab87ba0da426287ab1cc601743e0854d0f8f361409a954d10e11eae1ee8665097a0da426287c10f56364c41980590f8e20f609a80908f8f1ed43dd914110fa42a43e348339af23bac02e88988f5702046928eeb025a1a3438b8e6300ba4aca1eec369098a12e4081939700920f746dc87ab0f823bac346871727111eae2a686b7826a36121eec7c1098a19941b493a70cca4e1c04883dd0a9a4c7c77543dd80b236121b4c4c502061f046a488c1001a0134024804b1ab2050439083dd0a9a36043329387263e4eac7238dc50d1e509c78c8e9507aa493418c86b7107220f440787bd0f560da404a8253093607248c846b7a63e4a844198f150d6e34a26c0c2091c6a36cc3338eb50d1a1afc43c887d23461eec8e980952aee3a040e495631bb50f76390804d0282012c02484b90f8238641ee8e351b6635f4333805901221edc3dd91a310fa094c35f838b0d1e1a3475c8ebd1b023ad21eec72102821f048ee8209107a460c3de8879012202549d5805900b607243478d6d1b360f749434d818dba1ccc33e922a9ab3050408188c1009200346a484c50f823564048809500ba016c0e48dab1baa563c0ec8e669ab3040c460804b009a004c6a484c50f821eec43e8d591b021eec43e87b7230612e43e08e191cb61f1c39086dd0d524a849d58e750d1e19f473c87330cb936063e087bb10fa505a6acce351c5a199439086930d7d23066a484c50972040c3e08e19041608349cb853f028235646c080910f6e1ed48c1914123ba38d472d824110e200a403c88c09b03082c106805700ba00a41208e2c9ab3040c6a48141098a12e49cb87c11ab2386429f87c10f6e1eec8c1887d23ba505c72d4d598122354602e8dfc9a93131425c8103010238640158033006200bc9cb853f1c6a36cc340896b061609ac1ce82d8898b040c70c8fbf098a34de019853f1c0934c66808e18898b1f0470c8207041a35246a88d31025a03e426282f1061620f469b90149a6335446988ec2898b13146804d518f8205046a887b70122017c7044d51a30635448ee8e049aa314fc70c4d499c321f04006804d009603a46a49183098a3a8c6808e3502821c848a74d499a9221049948e089a930834104805f00ba016472f8d81065e04aa6a0d183098934de3d588509a631f04a9f4d018a7e3a9a460c53f1af9040e3e0808d0206340403b88c11a6234dc6a08e5f1ce24f4c7314d378f82023468080771182040c6988d371a9255e4016802f1a9a357c6998e990cc6161c6b14d49811a015c74587c101221ed48a090a9063e1f043498e8b24263b4269bc08d00ae3a2c6ac8e6b1e1200b46a448c1811a340403b81031d1637944608ecb1ab239ac016818a9183040c6808de5011a01d402b8e8b0f82230440287bb108e0244abc802d005e353469b8d330b061a447fd8d5491831f040818d011bca023402b8e8b11821a4490984db005a210c6a888210e42158a460c7c1020634046c68de511823864046807500ee397c6ef929b1db21a9c6cb8edc9183023403a807700ae0c6408988c11d96397c6df90a89183023402b8e8b096223046ac8e6b005a1a749de48c1811a015c7458081040e37a46df90a91a823754a0d8721005a38b452a88c114562a6c04882d90a761ed43dc9597101e36ac1b3815127dd36fe04680571d1620143dd8dbf012137a66a88e63005a55348544de5a6223b942848ec29b1b) (q (ReplayFast.packedGroup 6 0x83409785cd01a235c422782432a66264c18e8dfc8b9b551c10585fb041a02d4068844f048654cc4aa8dfd063a35c2097c4590bf6113c2ff820900e60274038806f0136026419985b917ee3e4c4ae4103aa8e1f0470c820b040e083409784f50b9a023407c8d210a7e0bc40818243005212e441b8c91058e1adc4564103aa8e083410385cd011a03e41788e190a7e348409784f50f82082408192511a4a0c6456b87b91a01040e2e6808d2a8e3864690812f09ea14fc106820701f20bc43e084590416113c19986b7020638e445988b50051040e3e0812f09ea3864aa385cd011a348429f820d040e03e417886b70206082c47487b9097214ac7578ea700521c8446146b78f561ee439945cd825e13d4aa3823b0f8238642fd85ff00e601c405180a100da01bc2dc85cd1d16348429f88e9020917362278459066608245238a0b145e29440c8895c825f1f0411d86b7011a3a2c227807108b201b419985cd025e01cc2fd85ff00de16e41048e7d0f962574527809f152d25766ea831d1ad91f2e3e585010a2e3b1a2e6c0730bf617fc03785b9041229bc5238a711466027c2e68a0e825f1adc0468e191a2201cc09746b7aa8e08ec70c85fb0bfe348429f86b725b601cc038806d00de16e408288e91c7a1a7cab648e9841a081c07c82f10f821ee468646b79c32551c106820701f21bd429f8d2104761adcab3925b017a02ec41b84b9272e0b4c21387471c4238543b88e10906f3864106820701f20bc4690810304761f0471e8d051c823abc3dcc67314511adeaa38e19041a081c07c86f51a511156339803f106d08ee70c87b909721adcaa380730a524e5c72792db011a08ec22a81030d9a34c222ac7c10d6e1ee403985290972551c9cb820d041600a411d808d1c3214fc96d84f30b5e4d1c22a844f07d223a42fd81430aae344470a48e9811a551c35a8d3102863814706820912ba02c42868937137223a40c78dcc92bb113c22c833312ba255428687ca9a6302ec05e81f305a534a608186cc8f73020c67e87b91c32551caa1808d0a7e34c4694808d0f8238642fd85510aa6046c3848d211a0934c610485fb041a154cab4812a9a5337bc76184fb1d4d1ee63dc8e14992317ecab48c910aa13486103820d061603e2686cea31cb64df46be4d05840e083407c82f1041617ec2ff82091a0a00a4686866514524ecc80a869127261c8443b88c50e66494451e95610aa134362fd82091d463a9c71a86910e42199c35f88c510ee1eac51e92511cb60cbc2a84d058412090c58d925106322b5c3338a291a033a8c3e38e5a95af17ec2ff93b31c5a1f1e03587c6945300fc9464837a5420e2c97e47b981061ee42998cfc8f7338646888fbe8f573a9c09c8d7c8e67405409c8d748d6f020c67e4639807e19cc8f5412f8bf601b42ac4103840e083437980f881073864081812f09ea34447df81031c3217ec041808d00f220dc2ab420180f23492041c12f1c3214fc25c8083272e040c22c820b089e1154106863900f21534acf82012b3a00a419a831f251246dc1f4898d0ea2389231cc12f09ea386408186a30cea5604907412f825e18e4704412f825e020c3e08e1909724e5c29f8a290d6e34940968d511c0a12e49cb820d041600a412087ab006602443da914110c2153439946b78972020c9cb86b700ba01646bc46b7889e12e4041939708b20ccc35b820d041628a4014824124b604bc70c853f0f821ee456b8d7d1cb638d418e80311326024427087b522824cfc444869b1d792b5e1208e190a7e12e404193970f8200cc04887b70f6a460c8a087ab27aa130c71c941e945304bc0818e190a7e12e404193970f82015c03e80790d6e20dc3dc896b059628a401993009453376c72d8eb51d021a5c44d48378d4619d439184e50d991ee635b87330f723a9c96880332a991cce72387331d691ee638c87ab10c24efc40047ab9c5a396c399c031110904be31c80830f820234745873300ae0074761939700fa01e409747338a86023400e8e8b01063864081808108b2113c3d58733272e01e4199814914de37446c94733811a015c745863902061f0470c8d4d1a2200b404887b910421cca3d5c543011a015c745863902061f0470c85231a9a00b404887b910421ccc34f87ab1db91cce56b8ed08c73040c3998639005a00bc69995790b06355484693dd1a8a161c3ba8d628e67386469b86399a421ccc26b8e19020619d43e085fb0dba1c8c37b853f05e20c2c0778a290aa6324431c81411cc620dc680463980be4cc431c4c91841a0824197807702551ade0a086b69453017c80a8e3502823412460c01d24691cce26b8e190206023446086dd0e461a7c39948c180be1f0474580910f6a47cc8a08e19020619d44608a290d4a484c31b86951abe508468682c10d9e1ca478e4a2989ae564c6c994229183017c74580910f6a450404680771c3a21846fe47338bf61ccc38647ab8bf6365c399c1270aa50da641981d725261fe2041c0831f7e386408183690d4a17ec3d5832f0106154a1b4c36901060034046804b009a00ac3e08e5b1c5a397c02f84fd1182398a1b4c05d010600ac70c81030f820da47df869f0f560c6439987c71db23b0c34d814127791f1e34e935c8e6738643e0808302060da47df869f002619d400a86dd0cba0034046804d00561ccc3e381411c19) (ReplayFast.packedGroup 6 0x17740fc5287a50e01bc05c53bf8c1e12346a8819925154ebe9d782af054640329d7cf35052e3cca9cfd39f054a0a8c7a0539fa0560aec79a539d89165202968c8190fb90a360d2828d1451465630e91c725a244f2146c3e30d5e0a3403b822e9db312249ce43c59db2336c9cf842318520f1424893ae878b4efc76c8cdb273e109420b8cc716420fac8ca8be3031e121474593870ea209b41e25195a77e0b9c76c8cdb273e108c6148363232a33ba9eac04106194efe76c8cdb273e108c9df478d8e921e329cfd39f1db2336c8b393be9d170b9c199916f01f61be4745932ca7a703eca7453d184c2266a9dfcc29275f0d2464553ad80e24b3a9cfced919b650e49cf8be31db2336c66393af27594ee689a8e18a75f1e443a8818d01f603f464584910e1246329d6ced90186336a9cfced919b6124c899539d8dfa3c74745d135298d1bc63788e8aa32b12648ca5397831e0f0a9c9c189238d4e1e30891caa70b03dc2a25363a6ee16e29aed4db23120a2403d85bc9db30d9476c8ceea6ab1254173847304ae106413e830f22de1c8c1694ed986be4d541738ed8a6ab0d34645533f8f2a38aa2f9c5f30f1146563849194a64f1d246ab532388960dd498ad21b22794c463a894b886470c8c3c353018c3235f2977c0cf25db095c18852db86b2317296cc41b19ed4b460ce921aa56b1bcc18852b389c214da92dc25b074d3b66239925b1851229e76c88a6a53b13842aa5293a5ee16f2946cd57251744d411352779aae50d4113526b8c3a1c240948556a4bf091c7ee519fa98e467c996525b84ae494e379830ea49b069c11b52359c5238ac19642eb8f060bac22f4f1d8c223c72916c1a326a9489603680bca437049492f52198e7a10f62ee856924ed0c8e21e8323078148462448228a41f049c991514984160dd48a450018b8607f2091c123200146de0bf950ca35b3e74a679024a32305f41d3515f899254a2363c07b051913363638261099905b60b6817f00513a563658e94a29f069411b4edd8d963b72869c4c90a9143161d68d850b2142a623a9252a14b44e41145095aa5e471a846c34d06ca322234cc453088a116434c50119632066455f5001823a00a27fcd1c722a6070a5e3cb03198206445e34fdf87520eac02782669fbb0dd40144fbf866a0ebc19c4fb99ace151234cd15d0d32117a7c9c34d06b230ca1d7c077259d07960f283ae878b522c1e24f8d86ee117a7b7c4b7097214d278ec0fd04513c660cc8222899b13343a286889e2b0d7c1a68bf89e13132482a4ef980e20a22779ce2906593bae1c9845e9dcb060c10f4ee186be0d946134edd84fa02dc16c4ed99062127276ac5e729c93b4623b80f706253b2e24b845e9d8f11d4a2a4ec38332183c1134ebd88e6060c75cc0f7043d3ad635d907c9d5f0bb45384eab85ce44ba753c4c90b213a8e38087050cb93a5605b8e8f84ae0b6a745c47304c20b9c1874e878e061c1c32e4e818076502273ec4f71fb90f1e27d83c69cf30a7c98a4e7580ba4e72738c139251539ae34992ec9ccf0174ac54e638a0e562267ac50719e9397e23394b29cb70ab4a0d4e53807e4a72727c5011f71391e15092b49c831a449c94e3d85824e7a71cc50d202138d62868fde9c5b0174862489b80ba226a70cc48b293138466c487aa84a719c41294e05869a4fe2115c031045538062b495069bdf183ca9e4de9805e55da5eac13117a93796234945a9bc714748524ddf807650326edc2ad264d3756159914e9ba301fc84a4dcd806e4f526e2c5d11f192226031888886e308fc1b842e5847a0b926abc6111aad35462438d509b2f1a9c6cb4dbf80d6508a6dcc07d2b1d36ce03794309b5716c47fc430780960c1a6d3c07d27d1366e15093ac90c701a44314d9389264d8a37fc7130d2a0c8436c86fe9b1b081c8af42378c3a08da456c6811159362625c93969b0b014c8d64d81859a50ba6bec07f243535e6029926a9adb123489b889d1ad935d6249951a9adb18446ab82270e9206242dd4d638c0611a42ea862722fe54c26afd129043a03248c74d598642531a6abc48d0f11355613e925c9aa31834a264d4d8c2244dc44e822707761e2211bc499025208da6a4c6090c4d1f8e23b87e29a8b03aca624d3d8c0e180c3134d379aae35543004d3383724f423d1c7a3044d34a62268d2588820c3a690c60f0322089a688c119028d34362e4862a9a0b182c31491c310d21be489b924b01f608a2680c6170f1e18d2648c61d15af046489e4a978c4e46fc3c44a71892a4002528c5ed0bd612043a7949f0f1128a60d2849707bd26e619a8339019251a24cdc47328b20ea24aec545116b22d42ab48e98f6208a245ad25100f21542456c04b061609aa21dc67d2b210f1e019866527721a4401986650b9e3dbc26143c5878e10ec1e2483780ba42a23e5c6810612099a3e0c76127691eae291807f0e671d848fd46b780de05540f181c28bf7175c2ea85cf19bd0f76105820d07b917362d6875c84a70e2c129423b807e4b62068d21904ed020e04180d119f9040e21482d081a3040c068812f80da55a2068ce19047603440978073163504beaa3820b0bf60834046853f0c6204bc25c93970052155c7068e05089e1164199850d0a163be46c48e670e460c744cc855b133504be7028e1109f23822068c1032a8e08ec3e0820b0bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x204c3c383c50922586c9e98b65166a57942468e8b16de5684136836d07e651d46ab53d388de5144afe93d2ac3b44dc44e919ea7a71e4410183c5195a11a49e955fd88de57f2b0dc8130f0e49acb0cc79128f148063c09200ac2f1184b00495d891e5272409c8130f0e322c245812d17c63c7476c87ed19de2294379939d298e33ac37c861912b95856270853a9027204c645834d19b5584e1f68cc6ac23100c8ac8de4ac1b090412182d29027204c614560984b203d4188560384121d82409c3c5195a204c5c24b038c7e1c32409d6090f0e11bc8b2820308d258343c88c8b1606331c590836d02c2580c409516589264592b07c193249158363c3849308de5272b05c37907c558263c396078926581623784a8ac071d4419148138fba204c108838d019e092495a560189024d32affc829113a5202a46c75129190cf689b889d265a531c07d86f90679523624383f306da08143088d57031a209445180fb05ba206ca468332abfb1244a4e5567891e1074252473f8e7e1d0431e54418d461972a17c3f9192531b6245848718d91e1e61487872bfa50bca208c5ca85f31745c2956708d6080c5f195e527a7331c5f1848d0c2212441e28cad285e4f4c41255fd98ba0d7467753d385ba4f4aafdce2b2beb38a43b055e5892a09f420e95e50fda22946ab94c70e921be4a7055e5883a1234308932d044e03ec0c4958f94e2114c6aa558b8e1253eaa60c4952bc91f86ac787e08f0f31743c3944186b2336a9cfc35918794d36202849ca28b01249a6481986f235523c3cc29078a124c9cf8b85195a080c2349145198e0db41f98751090e53042148b2102c208443ee889d10320c8c40f87870782322c16e86f92881530666384870ea232b41f9958b195a0db4234820318ba2c840b082110fba1f8440f88172981451620e83c5195a2e149cf8493025a18748a28b2102c2102cafa55f984fa5432afbc0fb14e157d689e8f751f8e01249325249890e1d549248d508f53057c0b187a89607102c1f98b02abe70c34af3c6812bcd57c61428332abdf1be43c255ed85ce456caf5c30f009657a633d8268abcf011413455e5a26e227493b8453233d4a7e0d68619253d1a262698688abc71c2439655e188f612728cfc48d233d3b0e2428ec2abbf18fc3a355dd8fbe084a90ac0532429522e0cc860f0786522c11354998cee1d1a9b8c04b26e15136a269498abb7012c02483a6abb3418479f81371f4533063a88cc0abaf560441450e98eba43a2ae9c023002a03e2ad9c611091a089a6a6c48d1a994cb6246932caa8f1b042718538878b551c8c583c4a5b711d4ae943c5ab66336c1e292daab9b562402283a6ab6750e45f18cc7090a57342128b210c224e1c3a895b2abab49dc41455d382ea503ca6255d1893a44e49c355cf8f2a4122ae6d5472b9711b491d55c98e12155a2d0c5ed0b41571e17680e10199571633d86770759570e2708552a6c718649b1550d825254325eec193031e2f72ae0c6f901f60cdaa66d4cd066d56fe3ed87eaab7b13242c555bb8cfa1bdaadcc8a70f1556de17680ccab6b09141218334ab47483cad155b3a26a1e22ad8c4751dca060ca07545da98e1234308945cab130e9cac48266ab5f1a0437b55ad85020cdaad5c5690bb613242c455a98cea1b3c324c6490ded569e0da81af005152bea57807b066556960949560ab470cdca93828500510ef624386111aae0ef4113542fa85e331a7c6c7811f1956863a88b6e98b7316c5f7835d184d316e1aa836318b552bea578338ab3f1aac967559da8b6010400b80f8a36f11d48db559b8d961cbaaccc751208d565e42d859ca4b715c4300417f88ea05fc92d53158c3a454498a55938fd6563e3ed81dea81f5624a0783a6ab17411c6ba875ca4ef18442469276aacf559c62e5277a26e227493b5589874e1a141d55587892e0f82991c61d26453b2e1b98eca887f3c743f6843eaa7b0ea43408fde957f2c0ca9e8abeab0b22943f68d20ab0322746ab55798d0245c2abbc07503790c8e241889d10320c8c40f556f85a20b6c3529198aadb15142a0804d24c955ae1a18c4aaad3494400692649f273e4cab3c34319153e4e7c98c4aaacb124c89e556388260782ab0c61d0aad44c62499130aa9b1ab43ad554b8c3a45123d7c7af1149551e6458343078a3172a17d42f17c555162499162a73f31740698b84a35b4e7c81f91ad054e3cdaaa1c5fd0b1555069cf8f37204a0a9c81f5159a2b212723d1c60f0f453b867708c1506c63362a9fc1a3276154f607e942ea95f1c2c9678332a83f06a4a574f159e2a507a988c483262152ce239839329654f56239825f27a954a6355870ca51b1d240c4928caa1b1c2419b55078e9e06325d7cc6d175e46ac57547a58de61cb2370c6e10cb90b9617287a4a9d31e44061528b891a184494594c699831d3c66054e58e121e42745c48d1d15536e1b983dea9731fac04385d70fb60782a59c30308bd52665fc8363191151a68e380752279517e44e8d50a8b7010405c5459a43608baa2acd0b056e3472a26c3510692309aa1ac6c30cb950c60659251062550be3a8818ca84f1384a0d542388a60c327d0c79520ed3cae79581411f41507ea0f8c76a843010405d541f86923052a0dc6190aa1505e03693f901715036350875aa81301b405e93f9801e04aa9f7c17d27d3) (q (ReplayFast.packedGroup 6 0x58fe6e2921685d711cc08f82090482097c1c9839f2a5e486c175875d2d4530be30e861f20de127c20b91c7185e58fc2f485af0aa158fe30e91c71d8e04942ed81c3002249948e64c2fa0de105c0948423299e126c38796bd0e525a0c90b9669185e1744b1f833f14dd5af683784232d77187455d872aa0df187c3ca4ecb84123b2a159c2b320dd5156a2a82b505723a420b6c16d225142de18f90b6ad0f119410a510bad0e43ec27e910aad73091418756878a1214548765655aa4631a25c4d65517120d7cb434b89971228ba837d0611e7e41b428d906ead6f1b8c0414b4fad6e2d3c1a68b48ad6f0d641a18b5aad6b1ac4a9a4b25a65a2c92b59c1ad29b55ac63619198ad5f19dc33d83a8a1a30a7c15c90d0985f0d241aa8c2ea42f418479f90712052050402e831f053e42de34b9216a0df41b479f906f2052405c3308e6b006242dab56c48f09224622b55d52316595aa63048a97031a122c2438ba8ad4f25444adc35912b5292ea918a4aad4b182454b56a3a8ea19727c5d2cd1f1600cc8274f8b8e1e1ca4966906f209e19ac7c556a188ea497c1d583a9048205b2849d0931e9a0a547a4509385560a7c849569f891a5572b4ed6772a915a6e14885b6ad330624b385571830a096cab89698ac4f109c0be9626a6b715b49ad565b842a11acb2d5679848259e2b4cc1852d2f096c02a48b3ad2a22cc1a088aead2b0d641a68968ad27174466556918ba2338ab47c0e900512aee2a092cd0aa10dd61ba8abaad1b180c5a3542d8d0250b29adc37526b55426305950904495a2e09a81391e795a263a283a8ad0f28c41a99654ad0b1d0c91b5683899214f2b40c6790b1159fe007800d025559f690e8e66838f07fc0fe8169038d59ee3ef8214acf3090c168565da20a44442848f60ac9f593c20783f9171d5926b24965cacef11942318b56aceb07b40f38108ace701cc02280bcace3182ca848226a14b11fc8524eeb872e3baab37cc43150a544c5b5566d9b0a58c429e566b82f205a490d42b3acd659b414d82b31e9959b67a482a7212559ae85c8f6305324342b34c5d50ba22b22b1ed6592c793deeb348f7b02763cf2b34c13f02823c92b33c65d2b6a23020d3c1a70bc216e2b32c07500ee536a5c4c3591711598e8c192beacc3118c4c2563f8ba229825f5d63f17d53f7623a820722ba3f7422f502f86420c74817564d904e18a2b22c5c7184958f65cf8bab068628e25f5d6452c7a59345f55645985a2fd41aa8a6cac7f5914b1f53858de64e125c8c34714ad2e2eb308b91069a0d7c5c55661946628e41a38a2e97232eac1a48b90acbf03b410e565d97222eac19f8b9eacb7315c2e98adeacb359645cc834d146159661a083591465595e305847f11d159565c88b9f06aa28e2617cc2f0ba62b42b29d2c104515946244955cac9f2e441fe8bc0ac9b0cfc1a18a4cac97171c56c5649ac922e2c1a08b88ac930d1c1a98b98ac8f182c23f950aac7f58fc52c8353148d59161ac834d06be2f9ab21c46314cd5906303859cac7f0d041a38a44ac7b0d2419f8a5ea33f227489b82e7092a467ab1dc1192a3958e6058814cac6f125c648547b89123482988c313009e51ea54fccef153e4c44a3c834b19154c4654f931119dd2a7e54f8c28a72f107c061531186ae3172320d1f90d3e1902923c5cf0322564c6904a9f81860fac20e8429153e2a94214924717c6524445287ed270e2c82923c41d198d2a9630e849315ad2a7e3c38a7f154a2a2450c848706da1d44b078a9f0c324c4451f8d57248e4e5a988c751090e124c8e3918b031229cc1e192472621528613e94a097bb49cca1b821e978f2f745e34abf890a2afab1ac67522e1584e342874686d300cc1b447f381261fcc8f548c1a85e230432e53f980da4fe405d55779af209ac3408540a02358bcabb4bdd97ba4042991d613195946860788173043d07961eb952f264646840f2563383ce471ab18c045017158be00f8019025523064608023025558b62a68534ac57091c012801b037e0fa2a9fc42704b602ac168548b890a522aa39c1732a7d20660cf8818a8a7514c3be53938c3a4e4aa26c199249142561f7848b28e53b8630d90949d73112ca074c5b88ee3ae23c3cc5b0f0e3b8262dcc5b0f0e51e4a26548d88d2523278ec48b1e3952eea5d92731af2151a62dcc5b0f0f0a4c3c3836519dd35b630c8d6caa7f03cc10c45f3837208da191c89d0be60c8a8fed21b2a7e00a2636c6ad23f91e1e3c38cda975f11443b047358c3a1cd47514abf8fd6206c9cb47878f0e11c4a2887872c5211c4ab383c518da030c2148baf157e58ac5f18f1d0fd6206c6638751272d3b463798ed0ac572eec8d58c92a72f0db41f89396ab0b1234ac2948087230fc41c8528d892a09f424686111aaa4a341f04b03a2e21b74581562988e20f22b13c5e70c59589613e84211451588e0ac8600a86b1b24a1a542f8042006c095517587e20f0a5b7d1751bc92cd61f695e08f0f1e1c6144813889e1d823c3c78710262cd45b783c517c6587ca178cacac4344b4a48542f878a32d45f1848d19b6118424e8829113a355c3a88cc6996b32d4a178c9c996b10141f98cb4aba31234ae8561f84fa1254745561b86da0e3aafec27d2b7312548b747378eba1cdc2dc55a1890256e2a3ac5730e754f4e7a3814120d52dbe8c58812966b) (ReplayFast.packedGroup 6 0x2f0c885965d1eae14347b141e5a3621cac0f2854b1dca1b2c55d4ee5838e1cac0f286a32362045423684f3175f128c227c44f175d0dd62ea964a83cb071c8d8810f022a2a94236822d0a8a1504a928551009a17dc30c943924be07041ba91a703c93ae63018b7117064efc59c46e18c3e071c11691b10dc23ae477287949fbf180c4924ee58e520b643718083021e045408d846d1dca50e48c44eb9a0de1b8437180830e52071c8d8810f022a08b430f846d1dca152c23684a31d7211442bc4eb988da053c75c84a2971f18245c7848d2a153b968988ee50ec217a2370c61f0f2a071c39591b1021e0454116861f08da3f7c36196790d961b242f486190ad2367c370855125120dd401495db2ae13f7e236872b246e128c22596af1fbe1614a07535788d6085291bc14f038d4846434889d298e59223d7c7af224d478e2358c4ea36305340e350a984864d5a116c61f045a1e523d0d1590429120e0b4935a845b10948a3846d038e1094251814d01f611e4a1c8aa5296a170c0be85dd03ea18240c4822d0517182431386030516063459c428b96e21d4c5c1422d90d244dc44e822d29022f820e3cec7038d07963d083a6838f0a2c38486f9038e170c85481e50c3e3cac24187949e9b160c2a04483a8724244304862710d222742414d2d8b020eaa525c0fd2ca10dde23f8d208517187c3ca8a4b1e9a0a2c0e381e50c3e11b420b849f0aaa0e6439590d109721734371808322ba1d842f484e32a6a0ddc6964a4b8c3e1e5414581c70b860794236943909461554b568ec72a820b6452545778af215dc1d54f4d8c3e5af47a6489388fe224a7a6c61f1e9a1e5254bc60b091a2a5a7a6c28b1e9a0b640f2846d09465ab42aa4f4d8c3e1e5414581c70b860794a1c95cb0aaa4a5c429954114975a347958a4a9d1f35f42aa42b381fa4842145c1c703ca59b494482b329620a2a723d6790da50ace30f96bd0517071c0f2966d0a4e187c85d85e8838f07941598e4720de50e4ae581c70e4e1c14747828b1e563d348a39614838f391c8a38e47056641bc0e38e8f287248da0e3c2b308e6391c83784a3089a112ca1c849b2152079438787292cda5abc18786a304ae1b4c27084e5038e46c2868c5f90aad391e0f2870f21a25a14b3695690e1241bc24d841708461094a448f2b2d7e391a868c61f2d7a55a4384968b03ca3cac837841708464bdc8688f4d9f4640a47a691e29c8f3cfc7d1906d205204d4723568b8c3e5af439381e50e1e187c3ca849b082e108c8d856858a7659b639385549f1718642dc42b38566451c7c5566780fa13cab1fc017001a03e290bc6b10cb93ff630587dd0fbe44dc4358229027218a2370c2470dc13e2e15981e50e1e0e0430f8f8b0e4a1c9c3ca846d1d8e50e42518f2b1ffa5afc79f906120da146c83896a29ffb14ecb5682d92c7d3e2e0f282b31f163ff485d8dc49ffb07942aa870f20de126cae594392312485a7c5c55509c23e2c7958ffc9f17576479f90612d0613d43658f8aacab42ec27946e188a60ddc37042b383ca1c3c1c0906f084a105c21195690e4a1c9c38494891e5658fcb5f82b32c9b36142a0563f8a761384272966d1ffa0acaab4d06f084a108c20b92378936079438791b18aaa4bdc90b8f2b21a35afc2708ffc9e575a2c7954f4da1a23d8c1508f4ca153079430f861d2aca1e52617c46b0425266eb2688a48e6b18246a484812381153e30494a4872b2fc41ac8a5685d7112c22083a883cb03ec1ca87250e4e1c242a687050e02153c617847303ca50c48d8807500ee0bac747899b2a8209844608377246e42a4b4687348e6f38340a08cfc8e6b1d2430f879528721cdc2e196a885d71c9c3928ec708e650c403b8075236203ec30f8795082e108c2a084d311821e041bb856b246e18043a4873724ce170cb4696a883cb30bc239906f0926128c8378493024a047c10483950e4a30bc23995430a9e1c1420b91c70a82134ca92873509aa3a8c92f82eb03ca48da241d4c70f1628cc2418a36aa870904b5c51b18e8a1d0c46051698bce14ea772c53b0a72160c2c084b7099e497c1d54c2f872a1c94763956c971f548c5c74395872a187c772879522ce3b943798ee50c3e1e5424d8473185e0e54387943100ea01dc2a08545116a132430c91690bd2160c0fa5169a28e58fa5e1d0712caa5944a918bc2a26317e42a84ee5872a187c77295cb0f293b967638c2f072a187cab491310dc6020c7bd879508da50e425184510ec23b92898c72b1d8e30bcab487290a8942463018a2ca0e3180c5bf4ee594862a8c9df8a8c985f0e5430f91310f292e7623a8ee48dd3548c5ce4395ad864244617861f20de126c2368425093e105c21196c3072a1cac37180831d8e1bbc37490710bd218643b08d9f0aa21e042759666a0e3473426485db2ad2574caa3875d1f7e599c2299684872b424439586e301063b1c387968320e24994024853f22d2550c1ca876108be37148d89216a0e3150c7bd8d852d7e405c830906d1e7e41c47be96c58a36376ab0acffd2c2a5afab61d06f0846109424d861f0e525b0c2a08abb0a5a18642f456c38e1e150455d8679099218643698dc50d4a485ab5fc5d12d7d5b062b68374ad7f175450a4c2f8c3e30bcb5ec4250f290bae13082eaad770ddcb4256a3aa462a1a617c61f185e1e5421186f32d75))) (q (ReplayFast.packedGroup 6 0x5af243ac29305925a8c8a0878110ea35fc6cd827907665ad4b6386ad2d9b16d43b156c7a3e60a4c8a0886104f20eccb6387812d9a1d8c35392331da55b362c985b109ba5b2e3bb8ec8ad8f1e0474b86a70ec6164c2da84dd1d095ad614996a32282218416496b51af63a5c2a68a3d1d095ad614996a3228221848f980971b3a3c6c2a692331db535fe43a82bf2d4647cc6bf84db1cc135fe15f82c91cb20a4c6cb8879230635fcb5652a188ae114415f82c91afe0f8425c87830f0217f41208dc10cba39743428e77253236b435b85af0b1135fe25c878308ba17e412086ad18da370434086851cba39bc3348e7690eb0a4c16682bf05925a8c6cb8879230645043c1878108ba17e4120800110ea5ad425c86ad268e16d44468c6d1b821d8c34283b31afe39749508e769aff366c13a831f2d8e35fc9508d98ad8f58b470f56b5857e5b1a43ac2bf059221d4b5a96ad00d65b263b68edaad8f382c0358dfead6b3a140358e589e0b39940358ec490eb0afc16496b52d8e114422b83e120f221d483c8f052d863a72782d07907721ddc78256c7ad6a0afc16496a3228237fc6cd8d9d077235eab5ac2bf05925a8c8a096c72d6a366c6ce876d1af55b1e15f82932d464504b6382751bfd5b1e15f96c71cf60c7c2a68f1aad8f115c22882bf05920f8483c96c38eda1dac74650798a5216bc0f49078ad4721dc16482bf059a0a4c6cb8e169b831e0c3c08241096e1a1c32e46698cd212fa634c6850b112b8e18e854d1b1d139e73683b908b6114435483351e160c7c63484e7016e14a46358ae31df616640ed8deb0d6e3702b42c4b91cda3a443c1845b0f0211742fc845108ae0904343852518da197478783e10d520ee419a8f0b063e31a26cbc78308ba17e41208d9709725a143438c6d2d455a16b428e591d061a4cb5cd3ab0e423a22b42c4b90f061e0422e85f904825a14636865d0d525ae43b68ebead734c7c3b68f1aad0b1a0434296850d261dcc73b5685912e1dcc7894d97ad0a5ae4b5e8d9706325b0c7308e5d0cca390473256c38f8e3a949d587211d89365eb5e8d971d0a3a0c3328e411d115af634886931cc1365e3c188972d7a1a9c386870f27563acc6cb8ec0ad7b1db475f8edb0cca390477a56b98f061e0412084b70d0e197435396a2ad6b3964b56c76d1cf55a8eb5196ab8eee1dac74e56a3ad463a3474e85812d531d9474d56a38ee65a2eb45968d8eda3c12b45c5810eda3c7ab42d6851d0a3b4c98f87730eee3a9476b85811d915a16b428e970ee63c5cb458eb70b021ddc780568b8cca390477656858d221c5c98f86bf0cc65a1484e8e5cad0b427472c8e770eee160473456838cca198c75d567b80e20b0c05e40d1854201ac068566985f647aab2ec06305420c74068565b80e2011415f80bcacab11c410f44df80d2166c26f40d18d2603427d7c0431f5d470e37e91c2abc30fe4af056518c2e124c8e35589831e472c1f8959284ab19cc12a47f385f60aac3f95371873e4dc294ac03305761a4494a93aaa5eb01bc02192f4a2331c6477f510d85f62fa2880d101221243c4285910ca203562488084f72231562626b84ff2b1159363799466ac970ecc8a092b6ac9301b405d531d805a0a7c98e463b806218ea918c05d053e0242441c69d24611b9e01c88830dcd585628584ff21e1562687c84f9221155c6807902505323cda4cdc99b294955a63058629237e355a263c46d05d6129212ac255098d54f68bf8624aa6317543154ee189263b82a8bc18f090a59c2a85c36d2c1d51b61b9841b28d954162378ff6a997174431554b1891a52029a6c461269951fe30385c70c4d51d62348212a7a301dcaac535b8e9e169292fd6550aa948de24596a49dbb108476e43c780be0f1a738c0651ce1398e0188e629c6b0a8471a51e388ca478a78cc4851e312066210881884a700ec129521188d254c28f0c1212b6d475e1be9474a383116404186e3088e0c4a1cdd533073534162468d04937356d44dc51b18c225412412c487104946b623b947e981f0624607501d80ea407275cc4af23c12e3e03591d696831254a8b47a180fa532a0e3cec7038d1ba626796c100511b8649e85c9119d0a2e23287a0838f187c0e3879483cb13ac89841c7838e053c07781e4845b47c493383011dd633fc15c8e1683cb0a2c37087290e4e0794211822d2a5a1ba46e24b2588d659ec3f4428b838e07942118417029a053c37087290e4e03ec0678aa505161ba630c8aba85170a2c75c886b2d3e1f7c37493572d551b860f28423082e071c0a6811b299e03ec0a78aa5045a2c94395854d2c9a47c4b4686e0964b25ac8f8968d171e170cb4196688cef2ab42e48b4083cb07940e380ef246d15fe33b93d083cb0794393857f05b246c430f8795287250722bfc1e50e121c9c37c822d038e15fc0a7814d019e03ec08c854d20325504763860924225a3431391ad0b861e2c29d88a1114a1f7c3f6965b164946b6240848b17e9442e30491c10c4d3b962d796668aff07943848727045a071c552814d287203ec2a69019235a15fc370cb8f0b8614ecb34457fa96a5a320f2d06f038e11b48d881e50dc61ca404186e1029e128c22584512d5a576c16c95892a7a15fc93f4bc38972090cb5a46e183ca1ca40e391b1023603ec55286e1045a14ec0a794390a7e52d42a886191b8a) (q (ReplayFast.packedGroup 6 0x47cc4418593032637dc03a91a8913f370435386a90f023b6c3b286c51dad212eb098f168ed31c7473546c5873e584a334c7131dfd137e1dd82cb1c2d12961788dc100ba1aa478584a51ab60c2c7838ee70e26050477f44a59b821aa478582f100ba04ec77f87191dcd0eee6f38e171096380c13584490bf2114422b85fd048219ec6f683bb0d861a84362869f07c2137c3b485b71af612942ee86688ed335ec3b48cb90e9e3c8a3b4c7511e4519a68fb8aff07f22c22273d4e719620fcc64c44df88ae11441f082410cf637b42fc85fd09ce19a476d84df0ed216da334c5031af63bda273cd7b0cd23b7a1ddc2410cf637b44258e03077609ac3c187811b8219742738ea50066227c2878ec4913f39840c482930f02227c3a487590eb616c40dc81ad07663b240ee8e2d11a623b66ab86112979227e730805d1db648f440287bb0122050476244e788a2115c273803309fa23b41f0889f08ae11441f0829325e2278436589bb8ea226ea4f0cd7b1cfd227e1498e7b0d3a227c3658dc9213a3c6a44fc6cd13760ffc44f8f23063e1c9c78d48ed89ce13f41498781089211443ac875b0b2616c40d683b31d1a39a40ee88ed0d96278473f4e8da6f2220a273c2930f02397434e8e8d1d7e1d643ad85930b620ecc27392b725525652746ce5d0d3a0a4c91e8805108e017c3a784dd0a063aa2425cde71c060eec13582411a3a19ec6f68d131d1a37044258d0e9d1b341c34e806b0526116c22884570d421a7c1f08d2b066a348c04b83b9063e2014635884726f5212e25e8ded1a26341c3c08e8d1a56212c27385b10eb1212e34e806b05261e043ac884b0eb53a366898d0705260ee49578d1309ee345a6f6c7830f0212e4a204de784d61ad416c4ddd805a00bc69a47698b021da476b47119b821a1c25b878308ba17e41208c6d0d521db478d8711210137663b296c30b023a6a6ebcd7b1d4104f6016813d012137263c1870d06321f1a6bfcec91d5a3c043548dc095c714549f645b9a3e64ca21ddc45708a20f7c13582930bf217f416c82730b721a2c361869f0d4617041dd8d7b1e450eee797845108ae0f7c57183bb09bf116c22883351cc23b4c1dc8d7e8777116c228833509be375c73983bb0b3631ac37e8cc289bf025c1dc8805108e137c6f88d7f863e31ae3a78c6a95c7116c228833508ae0f7c72c8dd91d0a3a5c1df859b15c519a676084fd1a5d16e6120845708a20f7c13582d90cf609cc3c187811b82197416c85f90bfa12e42e0845708a20f7c33485b91afe37246958edb09fa3afa6e4c9bd07720efc6ec4d7f9a0e398427e8e5c8cd312e422b845107be0a4c27a86cb0cd235ec73f85f90bfa12e42e08f23077226f63a789bc9af7112422889e189461e4a334ce591bb23a144328e9c8b7317e42fe84b90b82115c22883df137627843aa8e9d1cf60edc6fb44e789ce346476484fd1d59139e2738d0f0a0e3a92273c4f90a26344a139c781281909ae149878108a2115c15f82c904e6139c13583df0cd255342dc48879af63ab42868ee28b73221c22b845107be17e42fe85b90eb9221e9a38ddd0b02221c6bf8e84910f4d1c6ee85830b025af422b845107be14043ae85931d121dcc73b8dc9110e37ca6eed6bd08ae11441ef8de709f6377472e8e830ee61d7475d8593110e37ae2c28db49bcf5af422b845107be3a147308de10eba164c4438db70ee6161476b4d979b2e3a743b98f1e9b2f1db4b544d7f8ee63b5a6bdc5110a2e3aa2571c31f18d521d675f86b78eda3a0a334c4e70592380c3b68e2684d709cc27a82c9057e114422b806f04d622341f086690b5e41e49d490d08cd30b2413984f504d62234273876304d609cc27a82c9111a5aac273426b857e0b2413984e7052609ac43a8e0a84d713d4022866918d24e3c2d8858304d519a627a804508a2115c33483e10d6e2b8c9c7826b18d331a4280850d1d4931a676284fb1d5109ae022845b0892115c3438581075609aca328c690a023bd46b7c76d1d1131a62248457075611441f08e851cc23b6c6db8ed71d8a0ee41c4872119292b8e70585050ec75a3474646698cd21d8c43ac5051c251d8eb658e848cd3382c27a878109f614043ac8045271e04b422484570c7e1a9c7828e651dda3aa438b85810b063bfc1d582f104d5139e1668e1684e70b2415f82cd0526114422b96a3228219a47488e6d0ec637ac43a8ecd04e64d1c2948f0f07c2139c77248758cd20b34b5182bf147a39b2139c669059a0a4cb51914105923a4415f8e6d0ec637ac3c088751b1e0c74031888904e6025c34583b32d9a3c3a43ac2cd057e0b24334968509720a4cb5191411d2239b43c1845d0bf209042a68f0b0d2e0c7c13a8875077231b478748758bfa31a23b1c06710be0edc4308ecd04e62b8c7854669ad4647cc8a082c9057e0a4c22884571b2e21e48c1887507be35fc3498d9b253619a4033937310c235ec74b8e8d1ff6153474246698f0217e42fe8dd91ade379c6fb86691bc216e4035876310c21a9c6f846698f0611742fc824109721ab46368dc10d021a146ee8ded0cd237ca6f3cde707724b7cb5a529b9b361a4c94d8dd91ade4a846fb83b9256e5ad613a8de1063e15346f852a1a68e48cc6f0529b8d264dcc94d8e9d268e48cc7424d7f857e37fa43ac293057e0b246cb8879230621d434586932542) (ReplayFast.packedGroup 6 0x375e39391309b9748ac8984dbd9e0e4dac8404db58072130a6d6d09d1e2136ae02f802f03ae024a6bfc7810d5e0f543ad4cf9809e4f6a55dcabb0a0613f47544abb9a2e13dc68744ef89de13d413585f910ea36146e0869f0daa1bcc55d487584d6150c4b5854089df385c277887517e7481c68b85091d8921d643a806d0bf213bc2a94875808a13bc27a826b017e2fcc25b86450c9a09a427a844908ae21d46348cf9251e34be7668eb109ee3b9a5f9c4f504d6011405f844908ae35fc5f98d2f242935fe13584f5008a02f46bf801f017e13bc2248457048221d498781f30a86525ca0782629aff09ac02284f508ae17f4120802910962fce27a826b008a02f4277845b089221d46c294650daa2fcc6bf8ec50a0a3b9a6bfc51709fe3b325f9cec91df61404771487590ea2fcc76484f71dc52fce28584f91d8921d67528ea909fe3ab2425d291261e056a277c4f509de212c5f98aff04d6011403980bf1afe221c0f9934710e935fe27a84ef10962fcc57f826b008a01cc05f967315c612e426b878308b6117422485f908a2115c2fe82411b0a1a1c90a8dc105fe31b4354817d28ca45bc697858d0956437c28b87211afe39a46d1c2a1063e2fea697c58119f1212e2778ae310963ac4252cae304821a1c17f8e6d04d6361414f84a4909713bc28d851d1a5e368c3b687651bb2212c7784da38bf212e4120878308ba1a1c6368ef49a5f1e047568d2f1be23afa697c76d0eca3a0c4258eba9a5b12e43c1845d0bf2090475b868718da33ee2c08f1b0eca3c5a5f9c24109de343c34385f909721e0c22e8c6d1a562b8c68e8d170a2e34642c085118eca349a277c4b90f061e041208bf30cba13bc5f98aff0a1a144428a84f519f6345a44bcd231a0e116c22883350542225a67dc241097209ac22d84570bfa0114b3982671dc64a44987815b0052525ca4a4cf9a61e07cc1d54bf395fe143428a84bd09ea09ac3428d17110e3bc40228073017e07cc3b98e8895ff385c571c2410cf637b244bc31f17e51fee3c086ad0ff50eee97b95571af909ae13583bb057a0b0412082ff0d0a385c71187731c050e963578e852d923b32135c26b1c150bfe3c187810972485a135c2ff04d62b8c687889707760b0468e8691057a342c14987810ee6349c6979613074a35ec67c870f27112b8e1dd84d70f061e042fc84b70d0e48ac2a8489787760b0413582ff1a3a135c71647698b0634b217fc2ff07760b0470b43c7a5fe024a17fc3bb05fe370435783c70ee61ddcb4543c787760bfc6e086af057a376474e42ff8a121a441dd82bd05260bfc7418aff2d710bfe17f83bb057a0a4c44b83c715c63c0c67d81d11be61db478f85b18b621da267dc50900be4a543878d7b1e412b8e02f83bb052633ec1d28da315c61edc658d1831961368e1e381d703a236f46d18dab0eda372a67dc7812c25225e17f8ebb112e07740eb8deb1d59225e17f8ebb0a121a4402f829309b6212442387bd10fa024ca0c8897005e352c7598db5074a22b217fc3bb057a0bfc3b98e8285ff0a4c1dd82bd0a121a4402f82ff19f51da63c0876899f71a449d587730e1e375a3b4c6af0eb11b163c08df08b9b17e425b82410d0e1e0c22e8c6d1cf6212c2dfc7651ced0eee1dd8dfe89bf39944258e770cc6142402f8e41028221f43dd8091005e160c6d643bb8d8a21dc8a0826b077616fc26f82931096349c3b287711a5634642e683b307ae4a0467d45cd8f0217348b58d1325c6348a362c26b077616fc26f869305261e0c22e85f904821b1468784b70d0e1da44258d270cc61d9435f8d2b18da38b69038d168ed31c8468b46c584d60eec2df84df0d261b1469387711a321e043b28d2b1a5e1da427d8d131be31ab42d687588ed30a4c3c093ab263e1c3c6918793083a45aa362c84b077516fe26f86c50ed2142402e85be9b8f211c9944d958d0e12dc3c1845d0bf209046f386631dae3c0c636876b1e3d32c63328d948ed31b148a08877100a1eec26f869307760a4c120884b1b8e12dc3438de700ba198433187691e26146c98e8cb09bcf379c28d94149bcf1e0c22e85f91d8a3bc463692089b8f0eec42586c5228221dc3ff918309be0a4cb418dc70a36372628a8ea89b8f1a4c35f92b90e423aa26cac515257d1b1602e84df05261b1428d85091973366c4308eed1d8a15346c347698cc63bc2362c3bb0f021b1471184df0ed201746ca887923065a0c14988610d2609e41d98765257e32e26cad68305260174430869304f20ecc35f87211de21d9465c8033106e0d4491896630f6d32e63c08ebf22d63ada57fc6652cc621e2425c7810d891da602e84df0d260eec14988610ed23bb4390814110960e7c1ce8f171b8e198c017889f8d7e4c6c918484b80ba21846cd8d950d0e12dc349827907661e0c22e85f90482212c78d8c6d1da6278498e80951ac222b47888e6b10ee47cc44181931be201d444f49e18f6a47cc96e88829097017443087810eca212a44fc05d115a032478891a71cd6055443e8dc70f7600bc048476989be366c6e082930d26017413c83bb0f021a9c44f883f263a278457f87690eca32e46e488ad2c2635926e4c7812c263c4a65cc39f1e2632c629f8d6495ff137c1dd805d2676227a4f0c05d263a0ecc6ce8ef51ad21c840a08091012a00bc0e48dcb073a22b48408e6b10ee)))) (q (q (ReplayFast.packedGroup 6 0xee63b78777074b3bd43508ee6845b08b41358875242a112422b8768845b079443a8dc104d648541cf822d0d5e482c43a8dc1045a1a9470b422d83ca21d46e0822d18463b9a116c22d03ca09ac43a8ef5242a0e7c3b28ef0845b09ac43a9215073e21d46e086a70d421ab40f284ef1d8a3bc47328ee71dda198c74c41e590ea09ac90a8d8500a6112422b83a503ca14bc2c08583075607cc05f80c100da03bc0a541e590ea37040f286ad09e107960f2822d2d5607943b1822d874a21d4343826b0bfa08b20f2c3a510ea09ac34385fd03ca14bc1dc822d895608b21dcc3a510ea0794298852f1df62bfc7668dc10d0e12dc27787830f023a4426f8dcb1cd907961d28aff03ca21d46e0826b242a361402984ef08a2115c25e84a51d9e3b3474286f30d3e1a843528ed31db60f847308719077232f2252c5f90b9a05f425245cd889217e422b85fd075616042e686a10daa16dc3798dbd1d261dbc77e45cd9d223bec26f8e6d0d5e1dbc78744df853a4b7c84e8f0f0d4e3c2a25ec875074a2bfc135868700a617e42fe84ab19f216340f984a5a3fe02fa1d2c1e510ea1a1c13584df074a33e435984bd094a21d46e0868b09de09ac7678ecd1b6e25ac34f86a5005e353c7698ead1cc112f6359826b10ea1a1c1d28cf9242a0e7c26f81e51b821a2c6c282f1096e13bc3c18781048212f47678ed71b6e25ac331802f1a9e050415c8721054e379c730887b10fa48ac40787bb1da60d9caad8de90632360c6f083d3299d12f612088750d0e0bfc1d285cd10ea3704354872104d6485435982410d0e0ae40a085f9096e1e0c22e8c6d074a0e7c26f81e50d16361417884bd09de017441f80910f7621f46ca8eff1a591ace1358875242a0e941cf84df1a26349c5718e771a390e9626f88751b821a1c25b826b0f0611742fc845108ae09041d28d131a162b8c17f8c6d0d52347468383e11a560ee444b43a589be21d46e086b30d4a1ac41d246b38282137c13588751b0a0bc46e086b3094a3b347428e610d3e0ad402e91191da51ace0a084df03ca21d46e0868b09de09ac35a94550d6625ac3748d4f1d0a39840168e2d0eda0c7c76d86a71da51ba635a814110ea3704345826b1b0a0bc434384b709de1e0c22e85f9048231b435487210dd21c2c3888e971d5a3962388d6ad00ba1db477f8f1a8d6709ac43a8d8505e237047678e931cde1aa4388805d1dfe3c4226fc4d70f0621d425b87810d0e372c26f45118c3e1e4226fc4ef10ea370426f851102820794345826b0d661a7c3538f071cda25ac14f870b24251ace0a0805f10ea370434584ef0d6639cc26d8af510851ace0a081e510ea370413584ef053e42747888f0b12d61a8438d8f1b005a2e3a288c4d71bb2347226fc4ef09be14446838d2305424272288c6b509ae21d46e086b303ca09ac277805f057214444f08141012200b438d896b1b5927863da964b13c11c6e84e8d608a2307941358e6f1ce625ac7868d4289bf1ad40f288751b8209ac353851105721c6c7378e7b12d605043858cf51cd2137c3b68e588e3721d46e086a703ca20fc02f84ef02821c6c918483f8d6a21d4343826b005e1c2c4b590811b861db467c8e928e3713bc41f470b90ea1a1c135802d1bba33e4374451190ea3704353826b242a34ac3b68d0b073e14420f2c8751b821a2c34384ef04d617e412086e303ca36943858d1d0e3619846d18d130aa21aac68382a125ad368e68e845b08a20bfc3548d070e56348c19a8da28e1709ac43a8d850dc6116c22483131d6e3ac443a8dc104d6485402984b70bf2115c2fe82410aa61c2c0368143019204ac05c91a72cd648b40ad4eb784d621d46c286e308b6112418991311d6309ac43a8d850a4a03bcb394da590ea3704611cae31bb113c6353913083cb1b8c27881e48dd3356c6b4876d1a8d13c643a8dc109e22b8c354872a89e321d46e08dd910ea1a1c25b878104823a8c39541e583ca020437188751b8213c4252871f1bb214ec374466980ba0504334489f80ba19a614f866889e3079404086e30d6a1c6c27886e990ea1a1c277826b0bfa307c2a2945526e208b2278c6b503ca020443a8dc109c614ea116ccf90b1907960a08c230e3621d46e0868b04d64854278852d113e1aac15c84ef0cc21afc43e87bb1b4a3614371845b08920c4c29092550192079425b824114aa025408c811503921ba492c822c984709ac43a8da51b82227c35386ab09e2148429681e509de3b347368f0f0e3e0a7c6118755255d369643a889f0d0e12dc3c082411d45227e43a84f10a4244c2278c6e310ea37041358d8509de151407784f115c61aa4395889e89e313c4898489f82821c7c54d44f190ea1b8c7a68dc109de1a7c355822d9c2e37fc6d28661005e0a9a0f2c0810dc621d46e0826b242a361402984b709de11242fc845108ae17f4120854501de038c44f8f4d0b020eac27881e50d3e1aac7588f2b045a293a0f2c87503ca3702278c8751b8209ac90a84f10b5e5b048d34eb18d4e1704a9780750e1604aa44fc4c910e90a9e153869302821c8444f4ead863e38b274dc5f923fd3a360398529268e02fc94881f307c53a0e0f980be9cef1d943b88d2b0d8a3462678c06f19e139ae18f88369c5b0a7c09d805d277937ce1508dfe9be33bc43b287711dea1b147714deb80ca4ca26ecc69f2261) (q (ReplayFast.packedGroup 6 0x531c45287ed115612e444b86190aa622a607d932c912f22a4455864d004e007432b8759117a06fc3a781911bea402c6fb88970f213c164a388f52b0a27c24dec75113793c0e0f2830e9df712e425b90f9221213ec88e4ef78f225142777c1e508b611241874b8f897212dc5c74ee38972187409485529dbf12ec25b8ed49a5b1bdc2a04845812e27b48ea864d0c8a12e425b85370a6a21144ff87911a5a41aa76bc4b71d93574c2a14d8388e2128a5c7cb8f0a6d23166c188c4971f193432284b9096e14d405b86ce93cf0ddc89c954891372e3c25c84b7209a226c82b48bb917623142ae89e6917715842ad88ba9d8312dc39185409d77472424e498b921248444c546258c4a45fc9084eb783ca4912758c497034a4f3a756c2cd0da53a660d685bc9d27084c3ef882b109503de25b86f301ed3a4625b80ed0a853a260768b9c9d0b191432b87469cc3108c0614de781da087a6f0cec70e8d372e2408dca9bbb105c7f84dd989fa3d026e5c4612bfe58026e1c7990f0d37061b683f3289936f63a883fd04de43226dbc4250185069e30d81a69b6b02cc0ff4dad86e6105c24783de9b4b122c8854da39e8e0a6481a4d9fa0e640f41c390168a8f4ebcab840f781ee151a6cad1bf0c45362616682689b07251c07e899c9847124ca01483f8922481204bc0971b0613fc611826b107d360e25b8c230972412a57fc66d2cd120fe25c84b7107e43bc28b90ea907f141427f90f4812f20fc25c84b71b2a0a4c6d18d89058e025c8668aff22021c3c6c487270e52360c98590fc812f12dc6d18d8909ea193432286cd1b4613dc04b9113096e362425c87292201025e6d1883f1b2a12dc6c482c709ee433c03582cf1b5a0b346cf82930c9a195c6d287f122824adc04b83b30eb6445a6d6d0d909ee43726d2c2fb0c712bfe6d28aff20d936966d184fb096e413a6d1c4b920b1365625c905909ea193432286d31b29367e25c84b7264240526cac4b71b13362487984fb2221362628084f721f5360e88a84f721fd20fe41f8d8284ab00fc12a4d83897212dc6c18f571eba13dc7b04d83897212dc6c185030a1e43b26c1c4b9096e43cc27e91049ac34f348234d2d940a15844654cf9893244f267ac5e323a9339630a8d9e98db18543004c238972308c13584ee913713ec831426b8972415c835889b09fa13d432686450da61b3495182930e52419c79e9065059e0b34163866b20764054813803f00d6450c1354c238a1613dc82c4b8f897212dc5c7904b0a0241425c7c4f70a1a416a57fc4f50c9a1914366483f907e12e425b8aff1ea613fc7aa4aff8a1613e47ad483f8a2620fa57ac5c30c4d2b8e20d96b293c312e425b954e913712dc82648978c5e454243dc4b90c3a04642a9487588da12a2425c4810939211605a86ce907f12e425b85190a0e43aa3f9c66d0fe51d8e1e793428e371b7436f83388e1701c498646e980b204dc28d80908d5b016c35646b380be00c490f46af8cce1afa356c03103a20abc049459580ba4c7490e85948d4f3d8c1568f488b9b11c4a28459788e2357a2cac66b1b6913be277906d20c2140482c44f189e23f9c2cc905c89e3165c2ca8fec897b02cc0a185cd0d5a1acc9a286af09e212f480b871109561642278c4f10d5a1acc9a281e701661abc0a185bd0b9a0104353905b0ed64172353c0710d4e1ba403480651f291a9e0388fed1c4a41ec2cb8c1b055a1a9a374d2ad0b2a1dac4228feb1fa21f5c98b83b32b3e1552359c6ad0b9a07e403882430286010406e8029033e4b3c14486ab29991ab62e680b3028601040f4870a8d4f1ab408244f18b9a02cc0a180410d4e13c435981e903e617743748d7d018a415c83184b104723f347f4903b0076474c0a8806923e91ace41f876303f113c635380b3028601043599291233613c2359c6a70472173405981c902860104359871b03e617743748d7d018a036c82d84b109ee212c034903f1fa20e1401d81511ddd212e1248fc1200a401c15483850b0214fc1d6910d20111c6e35385cd0166050c42546b382861a9c2e680b30a021434359871b109707e441fd34509e313c4357c6af25ed1c6e2ee85811afa412a359c5cd016601c4121814300821acc385c0dd0dd301c412180290ada212c9e5844b08a60de419c82888d6703748b0858c8d5f4a7c6be46a78b9a02cc03882430286010435986a707ba1c4438586e90d0a1abc2c846b38d6617340598041202a1c6c94881e70ec7466c86f471b81661c44038824300821ba4342859103e617746be871b09f6435c3b990f68e37436c3b991068d67418c2e681430d4e1acc385871181de3612385c04101664a4403883dd03ca17340a185910d0a491435586b10aa91ace2e680710486010437486870d0a16440f986b28dd3099c13496c1292d1ace020814300e217341ee80b303f21abe2ee8d7d0d5b07942aa93770d5649149ff957a8d4f01c408285dd24524bdc94f81ad258607e22e6c24300e203740bd44f1897a13be27790630a0a415a277c51709fe416a26fc2ad055240fa25ed0591f46418426b906d097a14049528dea897b41b482c84a58cce0ab472043b98d3a140c0a0889a874b0e9461386b918390e9635d86bd19c909ae17d82a923d508b602981e51b1254ea0f2c22d03ca3b8c43a8dc104d648541dc8e89073e3bc43b887670749) (ReplayFast.packedGroup 6 0x175420887e78c0635248e4826a8caf158431546539f6a21aa326c46108061272322c49928851566b23832122150da62ad8d951c310c9630d891884d7119442540f7855e0da200ac32504d6005407b85b913fe0cc425c85510aaa186407d943b0ab2251c48f89f1265a180c89b860590d251fa2acc01509720cc42aa811b01f615443028325129a268c9dc932c864b2a9400ac0151195009e2468d210b921f9a00ac015225609aa00ac5b913fe0c9400a802711f63f7c4a685d5152d009e2dc89ff002a0c9419884b90c3a156409488fb1fbe268c00ec5d5246d005632686531176195c322801511821d2419280f7066212e4013801d11a623142ac8619137a06fc46ec48f130d234e47a88d31db2237200ac325002a1d444724015864a16e44ff88bb002a1d2424988c5138e008e20b90e0802b124c135846f0c9a009c00e801500464664a4e90a8918b16e44ff88c50ac254c4434886b113a1f7c4c589578c123862472c7490e9e2392462c5b913fe03dc47a891f135a18246b148bb84d612442dc80f710f711bc3c884a8864b09ac198832512c224b2192c32501ee22ec07b8956864b0c9407b826b08de16e44ff83310ca6193432284b90cae4594460887b118a1d3ca818996918b16e44ff80f7133a23144e1c5611367122c8e1499d8b7227fc07b874909720d444a384890ea21d3caae89c313e2170c74c4325864a2586135846f066219344b0849105ce535c6ee8fbe92c309ac326801d2a0a4662192c32512c2193432b8d750eb12586198826b125a0c9432686530cae191446083310972540c3ac492d892245ba192c0f70b7227fc19886530c9a191432b89610922124c460887b206642147d58325027255a4496496181ee09ac2378331094645bc21488bb12af26741b1895691770d441a4896081ef09ac23780f7096e12ec4d984930946458c74288bb0b1126ce13580f708de3fdc4b283310972154430c89bd031a25324b2c0fb066212e42aa465b81d60c3207bc01d13c2005407b826b08de123c251841d017250e432282691d0a25944d9865b11f60214465465b840e005413594390c8a11bc24784a3083a09a4b02865b0972009c00e8cff1e660ab414a8f411e6a4c54b3680cb0ec526ce0138015030e232c47d80851e8626ca6d1c33109724cca07bc5b913fe271c07b826a964b1754a9149ed9b2a512a4e3cfdf11f61754a9189c693c309aca1d85b913fe278430488fb0baa3f7c31388690b7227fc44e944b2872271a4f0c027002a061c74284b70976163a4c3c417279d249630c85c092131234690489b9b46408a44bd34105520ab414a90c6887f0814246843e90f7180c8488909123e3b644804863ac3a4672422c11b066d09ae25c84b704d6211443180b30bce14da431c4b71d9209ac76f8844909b12e425b86cb016e14e2422c987096e150c067884504d613d42dc89ff066212e4013801d002a12dc01185510aaa1814431812d296a050c08d884d0a6e3cf482690570b8600cc44b818b13c242a48134863866212e425b85410aaa03ec999826b284e21142dc89ff003a005401180f9025611c424888631df625344fb88fb0322170ca8485ed0e9e4712431c33109724ccc13594271e09213625c83310aaa03eca138027003a4ccc0df84b70a82033c27a85b913fe04b4a5a81430ac614e442691f311f6218c4f88947123e37bc3018b2490c713d425c8729129a3fbc82f886303192116387884484d7226c13589ed012e170c2dc89ff0662193400e892510f6180c92f894d01f65a7a44dced704d73a444f685b913fe232c2ae826b11353c5e2ea86269e2711c47fb4f0f8c12544a373c66b0dcd3c0e19387629df73dbc39484a89dc7079417d901499cb116c78145b999ca0cc62dc89ff0662549439292749d830aac14a82ad1e9d37de208828a9bbb107c8b348f188da3772472c4b909762394478861b03721702489d4572c0916e648983310e1e12e425b8ec10a82150c39290f92212447477d86910cca34b480a85b912d523367ac88cd1ebd37d617d87b88b730a4c9d590ad10ee00042dc4d2d8cca00fc15690ac922712dc489854099f303eca2e4919822e33e2489c9191226249474883311a5a22943f6894d11963c7438489a29a5b182419886f9298e1e2c24587091259246643d83310de6244c49287252c52261c465835913b9244e19887230de6244c37c898708d6182430184b9096e24644f685350b86189ca89910b10d6232c24587df1346085408b8a05819e052a48cc55d10f6232a489c60306621c8c39286f9097212dc4a6848d2216170cb0a8f6f13d9233627d8f64917707c42c748ab81061c7470a4897923e11ac30188aa908b194c32284b71a590cc6502864d0ca61c3477186450972211430a95250aa60cc419786f71d162532422c8970c9a194c3868ee3108a170c37c89ff0ac218ac434889d298e253244bc64d0ca61c3442286f9112d22aea9e8214912f3b8c2e18897119a22aca638611114a209c45d85e513fd22ee25b84bb0c56189c45d8ed52121233677184b9096e046c2a985430c32185407689ff0b8637d424694c72216229430188270bce18ac2ad8912912f3b8c2e184b9096e225c08d85530a86186430a80ed13fe37d424689192216180c4664df5920225043c291bf1a79246624695852216180c48c48979156))) (q (ReplayFast.packedGroup 6 0x1d3617d8e1a8e27116c228854d066a19a62a286618bf211440a1866886d71b142c08e510eca3932016c23b0cbe08e471581e5005a1984389874d202a43047218d031c7605041b5474d83ca1ff45f982ad17da0b543a6887910ee468c8f98851000200c49948d128e9b0ab43a68ee91d8a1c7434886ae8e9b0ab439084a50d5e1d346bf8eda8ffb3b9c7838d1d1d9a050433682ab0d67140c35947138cbe1e0c33f86f70e4a44c2330c65f03ca1e0c330867f0a7e1bdc38787250e2640547218d031c7634fc72482b91e191c4e17c8d5b1aa633cc6a781411ba919860f285650df605043308e451e0e3b3c3908dd48cc31bec0a081e505f61c7c7218e3b06d7017c847402d847608e471581e5005a0dac37d86611c860bec78346fb83ca340c17d8d1e8cc338ac11c823b005a0dac70d85650a360ae439081e50cc20bec37d82d51c5e307cb2e872b0a9a35da37dc1e504860bfc3418e4d0eca35fc72845659dc63ba21b5c4d703ca0dac2b290151a2e0ab401886fb10a115961b5802d0cbe33fc390851b0282315453092bb0e550dae01681e51c863b9c7838d1d0e3e19b40a082ab006247ac3fa880f10420dac24d906f0ac90fa60f2871307d23912389c2fb05f2357237dc7f122821c4c732824305fe1a0c37d471380ba32e2016c65f03ca1e0c3c0867f0a7e1bdc387872517860b543fe802d202a345c6a98eed1cca04ec18f88f4805b116c22883350e260a84016471383ca341c7178e732d8a350a016c1e50d26201c3898d031c9234fc28d831f005a38b2389c66705f21c4c679480797da2f9c28d831f1a451ff60f28e431dce34746ad8f0b1cda3b040a082f90ff9197e0f2845b08920c3429f8ce4862f1c94581423b8472385c2a08e2b03ca201c80a8ea90ce60ab418b8eed0476079480a82ad062e3aa463488870a2a345c03981f30cbe35ac6a980410176050c868465f83ca4054339803f2aa90c5e75481e5202a1e0c39283171a2e145445882f1160656ec18c8ef1280a20d48a088370cbd22c628a81e50f72405237dcef10cbf1d9432f43178a86114437d83170c8e54cc8b8854d05e231a43dc48078a8238ac3908e070a1a201c458872513ca150c18bc98b08b617e422884570bfa010437d898f24aa0ccc3588d7d05864d1418b92cf1d1a16ea4c7c0150082115c2fe8143019259d405d46fb8df62c0a4c5c0731d3522c670f895f0d1a14343908d2c900f005471582390a82381c28687830f0217e440388b11316348c392843b2a52349c1978e770aa5262e0f28d03055a199411d48b18a82381c458895f83ca37ea458c1411c5608e4403850d0e421e0c4588a9b12be54a4197814c92bf090c2fc85510aae0bfc07d81190cfa2f647118765031922c615c850d0cca1c9470f823b84764c7a403c1e505aa37fc28686650e42079422d84510542307c392833517ee0c7c7248d23007e0a9a389c51b00620a9a37dc0410f0617e4228870d0d52154c077806d0cd302ecb1992508cbf3bd46bf8e64847708ec43c4239802a38ac3c187810472090c35282c50cba254c32f43e985fa34fa11cce2b0f06116c22889a304721a8c2a68727116108e635185fd0472257c11c81e508b611242fc8451059e262c19a830f07d2348c7808eed1e22265c28c871f12f626ec62a43e983ca1bec1f48e3f1cd234643348efc8df7079480a8e651dd20bec18f87130df50fa60f2871907d2341c6818d1f063e0bec37dcc3512d226ea1f4c29303ca14640a083e91cde391418f869700ba4eec31d43e987d237b432fc6790a810fa60f2897b13260bec18f8e2e8473116c22886c5135a0cd422b845125120fa44de8dff0cbe08e4713465fa512373a11cc2391c3e1a6c0338293077e09e4403831f131e26346f6874b0cbe1b2431e86fb18dd26f622b845107d2079472490151c5e39446e9831f0e320efc4c68c6f13771b246f649ad8d464b344a985408cd30bec33449a39c5626746eb82cf0526382c3c185f90aa24a8c34f86790e1a2aec18c87c71bfd26766eb86d4932f079472482fb1e21262e39486310f21261e18f8c3492cb1d446224961826223d24afd2cd251e16224a6c63f0eb1251e22884570e920f848f6415782ae454c4a0c441225124ee23f84650c063ff410a49258806279a48fc57d0a8524661738a71092a117c6aa808300ea1b8c1ee830e9203005424a82e706e60cb48a4820d2382576c01496652be123ee2298445074d23d615682f92301239600a80dd2d1d230600a80e526d1213600a8faf005203640c344bb89762b1c2028ac48977102c2088c0089730054340959087bb00541ee808c800736840019212896f0044942433186623d0414f902a86630ae41508f34812f11fcb384015802a12dc47240158662005446087490972177404b89ba89730cc446084b909762132472c331002a368c460893b0bba025a426c1ad124916e620d936e8663368c4a68331096f25940c643318e9e27da00ac3310972155407d884d2a0e21341989427002a12042dc89ff11ca12dc45ec5c72d49213625c833111ea1554a1388c1109a00544af835f068e22f408d899691eb23042f38b8e896f16e44ff86031b46230425b84bb1daa2402472cda30e9e2502469c4652bc1232e08b951e802b00544ee48c590525522460c8fb066212e42a88da30c322534ac289f69177) (q (ReplayFast.packedGroup 6 0x525a1cdc0150735165e00a901c8acb005492044e7802a48aa25ec0150cb900a600a802888a3143ca0243e985a21b4a1c5c6930d5d0e263c8878685ff01cc292876109e50a6e09b9212852f013c934423b808a3622068d553280100b6715802d0716159417f83e905361ad40f284490bf2114422b80d1097a223477285af07c21aa42ab907905ae08ec2c183a70b020e245ff8297180a146c3aa8ef4897b0344228845707be1fec25e858109ce3bd42868ebe89cf139c2868d6e89cf160435b44bd81a2114422b83df0ff6365a068c1e508ae11245f986b501a2160422882d309464cf43ca83df1b2e49e43ae43e985fe0e2c35a802d03ca0b4c1f4802d07160bfc14d85f908a2115c6ff8e03227a139c5c988a5091a18443f68227031212f2273c02d07160bfc14d83e90bf211446ff8e03227a251c6ab8b9287d300b41c582ff05361ad40f283e905ae30821f4c02d07160bfc14d85650d6a07943c0844908ae01b4169930f074e300c1c485810e8e19f42a043bb802a165a17fc3bb0b5a01c41dd84e71c5600b41c5856505fe114422b83e905620a4c2d881e51c1637ec70f8e0f1b9e199c0348e4e8b6311442fc807109ce38ac016838b0aca0bfc22e85530b62050c11945b19c561e0c27395290e4a15121f4c2ff0f0617e41f495290e4a154c3b2854487d316c417f83e905261bec347874d0e2e19fc43c895f23461d946ed8d4723a634d497985831a951d96020938c8e9b3c6c3b68e968df71a3c70f87170cfe1bec705467f83ca1abc33f46fb90ee47cc96a8d7287d31ad4948804107d119fe719876d1ca10eee715802d07160eec2b244e79c5600b41c5856505fe139c5f984e70b5b0e2c35a802d03ca0b6ca2a8e2b0aca112422884a30f2a304c2f28ac90822380a273ce2b005a15941c58d7b0e1e0bfc0f2844908a2115c03883bb09461e542d692fb074e179403881e508b61e0422480c101760a0413e80410eb6139c1868e331d3a351c17c89648b5b187c18c81e5025a382c6fd8e0f11ea39c469d81431ae50eee17f8e0b0a02383a084c015267a011c08442ff8df61ac46be807f08ae114477283bb0b5a0f8c8c486b50eca090c17f874d0cfe079422d85fd05b60ce408d92fb0b1d1d9612182ff0cfa1bec3a6c72b1af51bee22b8d7d0b5a11443588ee507c646243848d7a8d1f1a3c3468f1a85633ec41f18288854b00c402d8092820f04e4083429b83ca0a9414d8e32854b079415882a51c5d15961c5802d0ac91a0e3c085fd0e8e1a0c2c546c5a4c2162a2b2ce130eee380a14dc2b10536396214bcd2b03ca340c685845108ae341c1f082972afd0e2e70b802d1c5607943c1845b0f0211241c5874d29321b146bd8729061e1ff43b286fb0aca3d341c4456583ca116c224830f18062fa42b2850f0a06201c17d8e37259a38ea403ceb3259a3b3a3fec0152cf250d237dc76503ca342c68186fb1a36349a3b2c1e50eca342c1548d028ecb079415582b51c651b16715802d0bfa1e043a694992d0200540f287830f021b123a6c01503ca1e0c3c0844908ae5abc362c6c51bda1974352874d05a21b523a6c6c313391b163278e468717385c715802d071519a61fb95d08717114422484a30f261e546eb927927690e260f2838b1c6639341c48da88717480c1c3838b1b61198633a84ee8cbf01c4163930e8c771a9416393ac89df1ca437b44bd87be4f0209ecdcd243a04f21b5c05d0c7508ee11d851b0a1a343a11dcdc91a2d08e61618e8281a331a4697402d847238ac3c187810bf211442fe823b0cbe00b402380d10cfe14fc37b8725097a0dac16180710e1602fc0f986310b1a1d1c8b1879486d717e42fe836b1ab6354c27785171a6e1b142c08d690eca35921b5c45b08a20cd40f285f90bfa198433490151c86145c2808e3f06d64eca334cdff05f20c7c61b46619e163bb428b85011e023b4c3628cfa89df356c6a985011a9d12f611c823b01a214fc71587830cbe19fc37b872507d3257c70f8e171bb634ea068c015047600b402382390ffa0fa406882c32cf602fc25e854487d3011c2fc84512c662b5c05d40d189de08e411d895f0cbe116c22883e906320cd419986f901f61534403856505f63c1c7678e6f0cce1c8406843e9847208ec016895f0b7e1ff427780470cbe1e0c1f4866921a21d3437c86a90cce1c34387866105f63644b2e8e6e8cc3199c5d094c7114a1fb4996965d1bfd0fa627787fd047600b4023865f0bf215442a986f901f619841f48807a8ba2e823fec98b005916fe15682951cd913be01685f923ce38ac11c823b005a16fc3fe82c309de011c0f28d310bf2154c0a1854489df16fc27747fd808e02fc0f984ee8e27249c495833f125116fe0238781089217e42fe85bf26a602fc0f986310ffa1c4c86893a90b7645ac7fb87948ffb17e42fe93450b7635f22dfc95f0cbe116c2288293058616fc7738f071cda0bec38f874d0a9a1cac7858335130d1d367738f070e3e19b417d8e6d1b1e0c74031813906ce203440591a30f8a4b248f545bf85861d3473285171cd21b142c085bf1cf51d364af82c30526011c32f878308b61144389833321a21aa4386870f0e9a1ff418e8d870a2e362c36285811b3a1d946cc47fd802a1e0c3c089690cba1a0c3fe8d871b32145c6c586c50eca36723fecd9b1002203c1b381391be1) (ReplayFast.packedGroup 6 0x269a0f4c12d0caa191c12180130036091c120802103d209341c582510e7a0b5c17583df04420ea441083ad08da03e40f18f711eea02ec19e86f71f020bec1c1433d8d961dcc7bf4221844225bc19e824d071608844b7918b048e24bc946833d86862622175c22104a21cf41c58241091e0bac19e422184a21cf41f395ab025a09040f4838b04a20fa416b824d07ce1cf405b801b004a10fc1d18221037e105221fc5332c19105632782430cb21d641f243a38026008407c82070482367c8ea8ea7042e13242c485fd22ba125c1d143e99ee20e1c7ba43e7825a006c1c58243048e0b5c00980bb145209441f3938f035a0fa424a843e87d3090439e8d9f025a50bc1f4841501fa24dc49e85c523aa250a20ac993132a17148ea899887cf0e2c121824707ce0f7a1f4cf9d070e3e621f3c48f118a276216bc24d071659e2128c38b049a07a4128848f092e125416b43a38dc2250a16bc12d285e110416b96792c1a13d4149812d0caa193c12183a285af04b43278647048609041f383e905ad0f9e12180130036008405d821b01f23dcc4828f6887471b2c295870d074624147d3909d1f3d0e8e7cd8139204d0946128838b049a0a4c0f4812d0486004c123824100420ecc1f083df122203e47b88f731eea0e8c2c285811ed63ddc7b6867310661fc43fc914110764adc2618f7909ea22321d1c1e9025a004c0108251122203e469c82451a760ecc126838b048e090c1f083df08be3dd47b982411ee20a4c7be83a31ed60e140ed88f7035a18b40ff83e71ef24adc3ff8803234620746ef835908290e8e1d1858724de3ddc0f1803f0ce63c94289967d257d244632386591bc109461c581e9025a004c122801b048e09040108f831c424114711901f01f20944410891108be085c7eb8385067b0cf44b74911848640c424b8495285e3ea4482c8b3063a26421c5c24d130a10741c548c5892a0d344cf438b86b2276219ec359134d09361268cf312a109461038cfe849b0d544b141e999f6093412881e9068625520f4c251025a07a4110942f23a107a6128824d03d2090419e82090c3a0e2c20e82f9201d0e2e12680d3019e23141c5890e918b0d64126438b84320874224891e867b0d0c4954251849a034c67d80cf0c9e090c32c8495231609441c5833d11fa081c10e844929da1d843ac962a8717090420e890505f90cf61ac890f043a11241038247251a108447387612b0a272a128c0cf19ca45ec4ad424d83d233ec4a8824d083210744b7897708c209441c5918b12522314121824506790e2e67d8951049a1074b4a897684a304b424a88b2849b07a4096825112d2093424b8929285e03f47ce424d84a225a412181e9204a09048078cfb12a2191c12383b307c20f7c12687f12346450443c92b720722234aa884f50e1e1b2c1c5903e849b00dc12691eb070219c4931904484a309040f4900f0486409467d89510caa191c12383b3063212546aa83e1122a1ffc8d182511222410248ad2b704ea40e4349813b111a40fc2958f3692231bdc12182452c1a1c8c19a49058caa191cb0684ef018510fe1f0864f0cb21d620f4c1e913090e0e46b841112ed07a60f4824105fb0bf417c901a83d307a41c1813b04820be47994383825a19543238013003602ec05c86f707d61b2cb0641e987d653bc0f4824704824644069846d06b2243a0f4ccfb29de339406983eb0486091c51482411216340c05b89110706078c0d681e9122a172c80b83851f9d0e0e23388fd07d604b4121824704824974a17890501fa0b7c7cc8383087d340e67d94ef19ca0facb3c4cff891e11c48ae4cfb86aa33ce121824506be0d241b1897712d22604248948699cb2544069890299730db48ba4c6f892a0b9c19c820708ee117c1bc837b0972037c078802898d302ac12c82d098ab09f48704c45878a2a62602c3392b6a048a21dc37312021e040f28ce508760ea2600d2c1044d189630586030ba618923b5d047207a1dac81f4bff8c2e18d25fbc5c50aba18aa5f9c1910b9259c25f4c11927612f9e24c8117045d2f0e2ae9530971f1be49454ad781763cda562c5c903222aee2469670953721a478b4a978c32570a530c5c90c4d2776238821d13ba44a24ffc61d13ef44f4a34874c93e3172469e49e5890210444f0d481225a09aa4eed651002a364a159c60b05652676201899c938f13847c549bd8902193225cc2e7097126ee173918d09730ccc8ad84b90619048617380df024203324dcc4651d2526b60c489a3a26e44924cec47f2b26089a4cbc4812d49263e287813c815b0c0c184845e814302b4050802893170a7c43049878066143c02e93f2802b0324024801492cb144c9f2495fa27a110410e494785ce34948b7483d80b220f2152c1cb0549249e33982a5243a42aa3eacd9b244e50a21dac6dd0d5212f21b8d0691f5604dc7a2415382a60ed41b887d5033522c626580f30a85221e0cf81a911c921462819424802b005489f4837802a3b820b6c01502d9208600a96a0901b00547ee480b802a569a403c01523f91ff600a95a28ff7005475147e3802a51623c3c01523291db600a920e8ecb005490d4123802a048a34cc0150d311d3600a8d5e8df700544dc443b802a10ea35bc0150fc51a3e00a94ac8cff0054743467d802a54ba0bdc01502f5197600a95348b6300548c745ad802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191e1af88c7048a0904277864708ca2482323c43f04de2522277c4770cb509be1b08243048209bc19e8441092a0fac1fa829d0552550c44b89c10e52426a009c10312ee004c4a8881d068e22bc4b4810312ee254421f96611252090c207833d8caa5522137c243048a0cd419986f919f100860c4836d2491004e46b86470486004c122801b00424124b069679204a244413784f501764a8c821831f12d210fc19a849509dd0086122802112e607a4457833d07531254a50433d804225cc20c896f020625dc1d488d712d211f424e8829226e22746e5897d2a4224a4191cd59265900861918103076610bc010810312ee22cc4b483b30c9e090c32c84ef0eb61d44819831d02323eaa010c3b3020625dc3278013048a006c32c802109de1d6c3a884991c4e422c40683830f290c8e08189770842109c4b983a912de5784414889d067a040c4bb95e11052227489b836d08f6235c462832312d12316121843f11890cf60818977115e22cc110833d0932524449449118c9e196416b88af03d21d6cacc897291af040c4bb83eb07f224444b988d703d20b5c45749118822040c4bb4905848a0904470c0ef0619237e01b91db23d523661b6944c918b162449448c3852a0ab486a43238ea20c8a419c60b056615843d843a389220e8a410c1c707892076b53835f06aa25da19ec12d067907ae0f5843290070e0c4fd43e788de0a4c121892d0922550c1d1875f07cd1de62e28d3c8eb3526c414470d88220fe44704383a4f20e0a370c41918a90cf619e88b28707248437084810cb2193c3ac8243048e1c341f5840507ca0f840c483830882125c3bc892f1352520489a95b28ef3091c12091908e1b1204386471389022782370c92109021b84386c26b10522274a4089f28dc30fe44e246b5914e5202330c5d9248519564149137113a16222fec709128d16fe17c8e528b1f182c8e54589a65a5704a6344ef91ae25cc8d589288987182c301849d051620a40679137045203ec0a4443f8486091424c824c87531184231896e874f18243c5433d84860914a43426facf25834081897b016a1b2c110c221067a22bc1ad88c2844322dc4e9835d12ed06f611089a5136a100c47041038cb2040c247864f0eb613bc21f8491092611e4121801b004a0e9c2118425037a1c4c308826f12aa23543a8818f20060c7418f94be84df090c120875104de23640c78fff052a400a137c243067e09bc46b818f20050e9e0818659091e193c3ad84ef0922090c1d384c3075236f44a844c3848609044aa875107fa432414a90a287530cfc4b143a78482040c220843f048e0e9c1d4873d09de124c23c84c30d6a05f44a486110ea21e2445187ad0ef20ffc47b44ef8206123c4e2443f82062614249848f092210fa250c5d12a4510fe4d78949138a267c23382050c220b7c4124103820600b4a96843f020626bc32386590e8e1124254802d09460fac2fe86550cc2473429f83e70b1e16244b181f10bb6107447b89f32a16271221fd1330206112425184a10206105c21f81030cb2193c3ad86470d9e090c12084ef1cfe0a5472a44ef8caa191c121824504821c9c27783350b7e39247178e51063e1d444c645bf84860a5473d8e6f0ea20bec4b9443f882e10fa250c4c30942040a261c4232c1912861f39439087f256432c864f0eb61d4471343e7848609046f985bf1c85040e081843f07ce2614370846d08e21c3426184a111ed1c3621f83e70dc211c423684c30c9e191c1218659048207cc214874712c6164496591f08dc326140818245048e117c12082fb1bf1130e009802503da061a1f3c9850946090c12282410986225c06186e10e4e0f9a370c2410486225c149864f0c8e1b3a250c241135e128449044c3887e040c2368471135e24844b1960d09861b2c9b289e913f6174430495131ac6231c05888f689871b8c32786470026008436680b50a6203e42a4443f820610fc26144a182c21282261c241130a0bec81144a185f63f0a21fc103048a091c21f845f048237e417d8984887f128421f82410486151a21fc4a12cf2258a126c1170665040e041915d049a040a20ac50d2159040e23681030526193c3238243048a09048f886cf082a25bc21f901b0e460cfc19a8988887f25bc120824323e2004c1228025052a0be419f902d1ee6262439186fa882b090412191f10526193c32382450d9e2614125901b0e460f9e19f8335133d040e081896308e211b420a86550486004c122865904820084b0680c307ce526433080f90286410480d902d20fe0ccc7d28387063a262220ac47108da004c01284a1247e26bc32386590e8e0904844410388e211b432382430026009432c824112c60b4416a8103094248fc3a38415048242244854415893623dc4d786550c8e090c1208f4302c23f147e9805d0dee1c8c38790b71fa90936041915d049a11c40098021025a0fa607c8f7a8207090c1208102849b0fa412643e78caa0f9a1f4c4710026008409680f907d258342508f87027e41aa1f4c4710026008409680f908da195416783e78186198432c82411f02410480d82fd293225bc1c3907e87470914123846f2a865adc22f438b88de1bccaa143838486006c0128247037e561c0e1433d86b20d944c042eb8486091c9ba42d7816259e2128c4692c21088611083f107da239a110c8df07ee) (ReplayFast.packedGroup 6 0x1fdc3ff86390fe21fd43e2880f020e0d9c062870f0e3e4204009867527b20ed48eb80288fff002482e82531e8a14ac35182fb2b0642023fbc00920ba094c7a2852b00e61a8c07d925e8d3b19cc14a82a785f204c406388de84a7094c8298673052a41a40a0898684a70174004905d052a094c83d82a710c2366c842836b8a9a3eaa153c0310ffe468c13ccd6b15fe09de7c2853f2101094e018805d052a094c13c8fab063a20f43db87b52346450457f8277210218dc29f938b1f0909e6004905d0a9a41a41b5908484a7002482e85230d46017414a82531f5615348349085028214644309075100a160c77287bb1fb237a47f6425384a641d428c906884a704d4004905d0a461a8c01882950b063b947ec8fed1bd2072c3db8e79234642149628aff0e46420201bc50f20d1002601b80091e8a140c8344009806e002406bd05309ee41a2004c03709ea0a9c34e806b052a011c4aa812d20d213fc83a85810b06421c7ec803b04a61fc43fa91410f86222413c8fab028601b47c282f901ae00243fb81c9017e0b3c1ff904692ab0a9c01b84f5008e0a5483484ff20ea4e3c1d885810b063fb482390871fb200ec0a881cd0fed00de4aa80371e8925568348031128f05040c542a7a0f6199c4a389551e8a00c4153906892ab251c01bc03720d1251e83d850120d120d6a029052806f0a5401b8dbb20f5093e5898e40806f0a549be8fab00da00dc7c28a3d02861fc441a940520a614fc8589081059e19b457f82fb208e00ec1278fd9070e250e2c39086806f0a5484e90851cae414c29892e1006e1a7c57f93e12102421c39193d890771fe441d9404927b0a544a1894700de02f405d82cf03c624f48234947a0ba0a544a382cf076241d44a8c5bd09e2306a4a3cfed052a35824a1c29504da01cc85a80bb059e411c4a18fed07ca0edc5438947210a153483481391f55251e8348295213a41741b58f4500e61c6434b812d027e3e14020888120a642bc83d852b216a02ec167904712863fb49b992f30ffd250e0f1893da6063f62440c073049209b47128e270f82149483d80bd0176199c44c82d303ce019c7f6436b82820dac43fd22710391c5638b868d0486050428d92d310fe1afc82e805b10fa3fb43dd8015012a3f640e481d9202616bc83a44158d1a1c54149850d275621e48c18665082a5014000803320423d1415f889920651b963b990468db31c542868665097e1b6441c88810dc904f63bb904681ef04f407b8f85002a3f6249bc52d0a66414c7a2866b0066017c497c14127e524ae20f875c800f00cc00392f30f6e024a48ac045272919de10585ad238110ee24a953305ce0ccc142891518de463448286f914e203bc8e0845f08de10eca248d332a3e19dc5678c1913ca309233bcb3f168612040de867722152496908917f13e110ee1738a71124a2e5c24a953305ce0ccc1428905231a10ec5388c0b2baa585a494d2150a91249624a953305ce0ccc1428905122a03bc8e0845f08de29c460c49159dde1e0c24a918d05ce0ccc3c086f509cd24464058236920b1254221837906f616b44dd443b88e610ea0e7c465105220ac89b87df224a073c10949039fc2072c7a848fd8c1a4d6a32dc4950cb5235e6a291ac815b079405648d588c22492467c609294d0a5e0f2829687e30fc4a8548c583ca54ea459c1e527c522be0f28e3c90e30794934481d80ba262a406c7232c691ff60218cf08f8f11bc7cb4023891e008a32fc5330cbd1c2e161870a8f7314046f5445b889a116a3adc1e5269d08ee33d823a8e1b51a47fc469984124c5232dd5b50ff919661368c0e82db11d40b6465583ca52ca327c2af10e115fe33a857e8c8f0794775445b88b61a622fec7611636083410584ed11ca00a42d9c4d50a85130e2b485db138d0f9e103876087471864ae4438b8ac20cd6a30826f90d22274a5841bd8c062d1c1378a57037a2b3c0bb94d118b630641ac8bf0837b06f45cb83352b0a309219ac1bd172e180c5a3820705d75404123426f837a2e5c2f58603168e52d460c847f01da2e7460594f3159e19344148461124a30942b4889d080630040c482070a9e1d2499b85db048f00b43b041bd8c062d1c1038963037a295ca6f965f030205bc2208449262906f63018b47037a30ac895835d17e106f63018b47037a30643018b47069a0d645fe8bf1048b0b9c76841bd88e2258c24989fe804b3aec313401b81de4ad2009c013003606f44cf80250716231c1a88a00837b006c0098241037a0c444ec899f069a03bc46341bd8036004c4ec86f3133e0d3c500402588de241200dc01b0026276418c8243048a090449683a308de20fc777802d061a13d429f854d07ce090c12080250f8e38bc3dc8e5c804b38ec3dc8ea48037004c261801b004a1104aa186f30c9d009600d8243048a0cd4384864e8037091412084ef1242090c232801b067a10fc4a4401b887e006c2fe826f081a233a00dc3eb048a10fc24d8243003600941239679016a00b432381bd14e20bac92e812f037e15a42d986008c8f0fac123847312321c322fec41111a9130e00986470bfa10fc32a848109860fac16b896289871194120824509de130a32ac241048a13bc21f8243120623f416b842707d6242c230833c8987258c0588803098625222fec5fd0c9f231c1b28a008bfb090c12086f30bf9)) (q (ReplayFast.packedGroup 6 0x41ec0c5908520320af48238773045b422c44790868317015c83d806b85723f64017803b20423894346871700d61eec43e90690a36050496986bf20ba198c4629087057a411c3bb858120e901ae02b907b007640847ec9069057200bc28d814125a637a404a905d1fda075c9f590468077000c7d5805720f63f6401d806b049242040c58879234635ac29f8f84831741ec11d8f4520f60ab4116854d031509267a28009206641ec156803b04921c7457f87f923461eec43c822d0d5e0a943468fed210a4064aaf941c845b146c834406ba0f601ac8d18879045908ee82e84a520d108b60049033055a199c7128e2720d2390482e86b105fd01ae15682788007015c83d80032042199c156806b045a3d14292905d20d21ee49528e40845b01ac27a80032042015c83d8059026a396c11682768317421434687170d5d01ae0019021001240cc02b907b055a3f6401d806b06320c84842818b21021c7457f91a310f208ec7a28135045908ee02b907b1c4a389c910904704764174980857b04a508ee34886af0a0a0a52116c05720f6000c81082ad1fb200ec57f87f90f761c740049033107a37a46ea851d1fda41746d390748317000c810805720f60ab4333853f054e3e12035c06b1e8a04d40c590810a7e3e144b081d98e4241a20c5c2ad0e3a2bfc17d917880d7002481982ad1c4a389c023818b1f0a14fc035908120ba1c7457f82fb26021fd42bd880f210e0d9c096967b0dc9062e1568667054d01ae156853f21022bfc3f891f30315000e07d805720f63f640018001006a00bc7c28f4500d61a1c02980fb1c4a0afc038822d12d63adc82e90810d56421437f823b111613d46e340038d0e014c07d805720f638940018f4503b20afc038822d1d6e41743558065210a08ec27a93291c96210c7c2931312d61bfc840423b857e596c388814a83b3000c7a280fb00ae41ec035d033063a366c402884703b2015c83d903305421a1c0298e251c4e0bfc29286a9210a0cdc38b851700e60b249a9826704d259cc5fd96c10aca0e5ca32400380ae41ec7ec8135057201ac0eb81cb208e3fb400190331b3620143dd86e920d1000e1e982bd27d601ec14492cf20ba0c643458509000501ae15c8e250faa40cc035823b20ba231429082bd053704f483a423b80d613d415c94290f6a47cc02c932880d70ae4a1487b523e61f548198e251c4e01ac0ecd05d03171ee4834406b8ec235f202bcfd91c4a389c02b8fab00d641743e08f45005e04d40c5903300120a7c810805309fe01f47f681cb02a239d46f490470f6e0b2c3e7932f2bd1062e7138e250f5501ae83480571f56019433c8fd902720a6c34f852d00d6062c81980091d5a40820c5c679047501ae7ec80571f56019409c852d05361a7c7a2814d005e140c0c5903303b2146482382b50d2e36ac0358a150f6e18dc0fa91a30771146616293c4877338941dc41d980ae05347a28fab02723f64712907503b2146450a902103ee014c457452d89ae389427a85310a5a3d1483a802f03160764819808f0f6e1ed48d191f309b6136431b84f1077301ec8de88b3208e408415493808537015c448423b858e4e82035c5030535015e7ec806b00ea01b403c80771fda3d1482e90330012408401781510396015c006829f1d3e41d411d904705964f14af4869f070242140b293c710c108ee1dc906880d719e47ec8e250c5a40844599033047641d4296806b059a0b2c7a29047005e1a5c83481411cf24214951908a80d718b48108053047641d429685751c4a22cc71384ff20ba4ce4af486b320d240cc336908505e238947138c6d00d519b614e829f0cd901ae38c806b213a3bfc2ae83c48d671a7c9e2466d9e8a148e74190468477389c71284ff0476417227fc5230e6508ee316902104763d1471288b320660a7c7ec81d9005e017428392b084773894459903300a6389c1668d810f8214c411d922520ba11cc83484ff0cda4d4cb6086d50aca5192336ce271c4a1f0482e9047053a42749db90848c5b41a400490330cda18b483a92e51e8a0504abe82c5208e1a5c2c08fd9208e0e147a28249210e0eb47408a1100be07d4944905c8c5b3f6400490330cda18b428c8f45058e011c05e45198b86020415581410a3207645278a15058a07fa316c5c31fb219b401d84f50a62148c7a2905d055605040ec805f10a24b4c3f987b7210a42048d19019065e1c8c162862d208e283c50d83451bbd19b60968e2725ca3d140a782ab009a14fc708908120ba19b417d86b28d2f07740eb90750b063f6228bd0470eee0a5683a858104a71dcc84340638aea49fa004ce251c4e002482e82531e8a1f0483d90690e420a547d5854d210a0c7c031812d028623d47c2406380c6414c1298f450012417414a8fab0a9a42148348e271c4a1f0483d80470a4a01cc124826d1a62220428b9074852b094c7a28e2700124174712806320a61f0483d90690e420a5418e8d9b12c204e44008f85101e14fc1b382fb2101018e83480631f56002482e863900c63eac1298f450012417414a86970e321fdc72b8f850082050c857907b0a5624f23fbc0631f56002482e82531e8a3894713850d0a1641ec83a93b50b5249fa34ec54d20b918e62a6908480c7018c09c906880c7094c7a2869d1f0a0104031831d00124174039829520d238d483d86a30a56) (q (ReplayFast.packedGroup 6 0x17e09a8faa80af0014129403ba30600ea029d23320b900ee00188348063015c002c00320a600141638f45006e000c829800505824084018803b1fb2000c8298005058e3d1401982c5208e0b048108293048620f43568fab1fda005472b8f848077000c8298005058e3d1416290470582408483480650a1e193a003c4fd1b55001602980051e8a000c82980071fb200f471290690a1e019402f90470c9e408415a806900ee40649e88871210a00ec02592d3029e4174505852703fd01a6834800500ca017c8238f45056a001c7ec800320a6143c32790210cf6014c7128fab029a01645278a0b03fe07d429388af20ba30ec025870f1cfa3e12032d06902823d1202fc0051e8a46f47f6805b0006414c2878053000e3f6401e808f0f6e460c00184c120a5014e0028f45000e3f640eb81cb208e46f47f640058006414c0038fd9007a38943ad902100a600147d58f8520d204cc0019053018e19cc17c95730296237c3e182a91072411c6e683b10a1641d2002c0531f0a38943ad902100e2556435293ad2032421483482f90006414c09f8719000a41749da852b253e4c1a029c00320a638943ad90210ce601c4aac86a5275a12541d980071fb201040299019064e050c37d90b5274602e482e84f50a66067c83a8fed00d20192029cfab008201c4aac86a5275a1254003906900be014c82e852b27320e6a029cfed00c2000c8298e250eb6408433986a5275a0ecc03880071fb2135c27b806520ea14cc11c8053017d01962788eb880a738943ad9021000e3f64352904703f2014c299928f210d017e020800320a638943ad90210d4a4eb403880071fb246f4823942b20ba13dc154930280a7000c82984f705521152003c6a50486000c7128e27000e164c0298f450cbe01c49d68043276a41d4aac849509e205540f187fd1b660f640148597227a0bb42fb845f019a4e0c4264053a0d2000c8298e25010200cc28780531fda016c02f902127ba0a5c9fd904700ee421c0e883710cde4e9c047405f855641a40298fed00be411c02d800320a6143c01986a51c4a389c4c78f85009201947d5901927a20ebc19390850ec605049698217266241741788dd124c9019600190530a1e00cc09b80910f6e460c228405f8006414c28781d1055e249a029d0690d4a090c00190531c4a05548de807b0d8e411c14b8319056a4084029905d251241d40ee805f1f5600541158f8480bf000c829850f0066016409b898f01263e143da80490f8a4c2401440539c4a01ec14b9021237a411c15a800320a641a428780330102090c02f80f706e22212018d2f30f6d001e0019053000e4f748108673007e46f47f680311e8a1c2c27a852b20ba01a485f84d8806341a40019053000e4f748108673007e46f47f6805b0a1e0aac49740078006414c82380311e8a001c029906906e2143c15a814d149d014e00380311e8a411c9e882b520d200ee00190530a1e0504684400780623d1482382430006414c71284f500764174293807f25ee41d4834829707660ad40ee902100a6395c0a08f8512ca00543da8fed0fa6016c003819a80a7000c82986731e8a07747d58059282100ee0188f4500be13d400190531c4a00ec03b9019052e4214810869509ba4bcc420403ba08e00c47a282b509ea3d1402f800320a600cc1b892ff012100c612180710086556418c803125ea05543fe84f50a5600a4096810d20ba03147d5806525d61362018c0712ab20c6435293ad092a38943ad90210086411c121800320a63fb49b783e306f200a4062803109ea14ac834905d00d200ec7d580c91f0a0aa472b403b89b2210c3e481068063010c12180710d4a4eb41bc80292ab238943ad90210cbe41d40019053274602fc08689050062417494f93b48063135c27c85bd1836328c1258c50800700c47a2803b20f6000c97290328007014c001803b20f6160c83a80311e8a14c411d92f509e216f47f6800920424f74823829d0cb108ee01d907b00623d14035c2cd00c70024810405380623d147128e270f8200ec83d4031800600ec83d8583006240849ee9075208e161c028c775210d00c60018051007641ec713803120ba384402b40318556000c2c190750a0e017c26b803100a63fb427881d3078d014e0049033000600ec83d858320ea46f482380531285015e004903280a719c40188e63070e0abca03403b8006161c843803b0ee241d201dc5830007018c82e805720f641a4390850100ae41ec01d902100a601ac0018fab00da092429782670b02421c331806320ba1a4411d86be84cf0a4c15b8522847700ec810868700d6092429780031f5601b40298fd910f221dc3e7823b04d202fc05e933d070207240a18fed1f0a054401a8164847701ac01d902100c608ec82e424980ae41ec03590750076408412484ab0315094e919903284930a6c83d423b857e28f4819406380063eac02b907b1c4a389c03190750a9615ec0c5c771210d018e7138e2500c501ae0018fab00ae41ec7ec8e251c4e3d14017806b0316417411d851d00c641d211dcf452066017483d82b920d2050404887b5228239ac31c418b9e8a01ac819805720f63f640178509128e41a2035c05720f6062c03590848317062c840805720f600ec81080031f563f6480c82bd208e1a7415c85090d223e246d5418b807640840018fab00ae) (ReplayFast.packedGroup 6 0x2061c189d880ff2764031896300fe0b5c034c069118d01fe1f5842700fe023c48d890b08c20202047c80308ca01fc1f580818eb2127203fc421138901ae3a9800280c7018c03584810206121c4da406b820607a424088b7091a122c498843f132101a61ac801280cb040c031c2f10025017e076861d0232257a02ec0ed0a89016644e8956809f227489b8611009e089a02bc7510005014e2ae94ca80a31d3c001404fa926355a01ec5690bb216ea01dcd8523bd00de0bd919680673d1c14f903480631d3ca4085cf28a500261ed83d908bd001e0a880610f39001603080c71fe5000e002907b0006414c003850d20d1001e02980091e8a000c8298033006e21f43dd883d1f5621e48c180312066090c003800520f619948348539028224d42a68091012a3e14842805b0e2a3fb48238015007500de002907b03b200da01cc0cf028900de029800520f6000c829931f210a00247a280330cca1afc348905d20d205049fa805906d50026834803d210200e4819800920420114120800520f61a4c029800320a61c8471c80371c6a3e1482e8fab02860324456830b00e605b4932403d800a41ec01c90330d26014c00190530cca1c7435f965d10f221dc7d59183147a417483491dd0002226431c403980a6001c002907b0006414c712807100721a2c348905d0a5241d4027803d210237d481082bf1d6e1a140c5403d800a41ec00380390d22417429490750d1a4214002907b0ee208b201cc00520f60764001905300a6001483d8ff5000a41ec0019053007200f401f8f851fb2408415f93fb12d6421c84080510dc9014e02b80531e89015e00282b920f5014e002907b00a6015c840805f206601c402e90850526001483d8e251c4e25ac3408045285a3e141348eb70f960c0c15b86b1208e417432a87631c963be41958faa80bf0014150907a80bb0a4c002907b1c4a389c15c82a1055a0adc7a290332042411c02287cb051d015e149800520f6000c82982b905420ab415b8f452066408482380511f0a2f543738fab20324212028ce251c4e0c1c147908520d2001483d80030db2414a01dc1d71fb1001e0038f450006414c002907b196221e43db800320a6001c7a28033000a41ec33282b9263e20f48428fab0a9a015c82e40078006414c002907b0cca00ec82e8051000e21e402bce4120d1001e001905300ae00c48198071000e4c3c7ec803d000a350483d400780ae00c4819800520f60afc81082c3208e1dcc84380070b0a3f6202bc00520f600c4819907500ae0b0c09e4057a0ea013c028800520f600ec4a8935302790146002907b00a2014e156902080a300c48198071000a41ec0018045056e099c82384ab0e16164201dc031206601c4002907b00a200ec1568267008a408201dc031206635f402885af00e200ec97b929700a64084022965b122a08e408d843b0b72098a029c051006240cc038803b261e3f6494b92f71afa16bc0298f85008208e4823936f27ad00ee0189033000a41ec15f902120d21c8402b90850a9a3eac09c803b109e158a02bc00520f6000c20a905280a7000c72b905280a341d4028803120660b0c82380050eee41ea028d075009e00c48198d7d00e24bdc94f80be809f001483d800320a601040228f850b7e4082018c00520f60a84018905d20d200de002907b0006414c332824e806300dc0188faa806f000c829800520f638d48344031800a41ec349800320a619942a6908511321c5c00090ac800f001483d800320a620ec8e94005800a40cc0318031006e001c7a2800320a619ec022936720ba013c83a853300a63f6402881f3095602fc369908700da1a7c94c8fab142e4212028c0071e8a013c83a937f1fda14cc0188037000a01448194053800e3d14027907526fe3fb42998031006e001481993dd00a3411c1f283b7053a3032027c0511fb24f740274051800e3d1401b936720ba00c400290330006414c91988412306425a027d047006e4fec0284031806200de0038f45000a01ac819403189ea00c4810867b006e4d7c82e40378006035a003c0052066000c8298007208e00dc27e851320ba41d400490210cf64f0a01bc00520660a7c00390470006414c0029033006e015c7ec805f20420b2c027805d01a219ac029405f80ba19cc14c80d080af001c823800520664f7403140538ebe4202027c00520660a7c8428037000e411c002903300ba00c481093dd1fb221fc9924037800a40cc03180371fda001c823800520660174001905300664f741658fd903960a7c04987b70f6a460c8a09299103a421c84293710ebe3e142ca9080806f001c8239075000a40cc944905d006e00c4810867b05960a7c40e90850d3e1d7c3699081126e41a201bd0752512417400292e92065001e002903300ba000c8298033054600dc00388050f76211c733809320ea07447f6928900a500de001803720a5001e00290330006414c01980571f56001c73a8fec800f0014819805d0546000c829803300ae0204003905d06e202443da87c520d23eac0189021251201f483a804f1fb2034431b886e809f09040029033009e055401480c5063a041a02bc00720ba0014819854d103a4212003c0312042090400290330546017400190530066217c6df92b71fda0c641d9805710921ef4003809301223f640e4812d009e055402f87652021)))) (q (q (ReplayFast.packedGroup 6 0xeec30481810c0612d4259952b10d618a410188a1136e22e424383070aba27341dc89c8843b0eec3048181096a12cca9588a10c3a046464884790f161be42ab421783020eec3018203096a12cc30485f483bb187408c855683a715a46b641a78bba0e0a0c0c1a703ba24740c088f3042e27448c994f312fe0d6445f4181834e07740c085d713c6074c2578f0883a7069c0ee8795042e247423881dd034e24740c088f30962087489481d303ba069c0c088f30bae278c2e78a9713dd085e0d381dd29a224720f1c0ab1032027c01441d3842e005407b807900da3f9c0e98f3a834f0b5c49140138ad23e2c0d581ad034e18642db81e300264acc8b4820d04e615f21f2c569152e56f400a91cc87b70384079802887b313b47c542d78302062c2e885d513d623e40bb915e8317171c4fa4173896a12cc1028811091a0b5a088c18b2a3a05cc0b38110878f22841dcc78b0df2509a123c8a10fd20ee4a63418b9282546a0c0c18b13ea248c0c083bb040e0ec4175894a83030f1c1dd892313b623e42408207048e05740c1816f030226c43268403105220b4417889d0fb6209c2a781df0c561d240c482eb12960f648dd855d0bb627aa1ecc8c91296186c0888230848f081c8af8246878f0f1c4918177274a276a1e3c49b031627d40ee85dd1f410eee0ee89fc87731be499683b781f642ea1dac7610f0200b4a96808f0bb61324a8741b9837206b446843b18c3607a217fc11b0459062e0c589228353067c0d481d08223044408580288317062ca6882ff13b504d610d9473088204d21cbc49302690e1e24c8103045d062e0c588f8809f0a5c24b822f035e074402782b6852f0444a8c418b852e06440c588ff0326243424b939283170a5c0c9819103160bfc0c48933136e0d9e24b90b285f70e1c300418b88e244a40c4819103164d844a5418b831601e425784b12096160c82c4297852e248c17d836712960b944ed43878ada041a1b3c2970c0e12c425a859f22fa21b4528862685f712c425a86070b3e21743f795b2852f077414b891c856f020410c42978c1a077425882fb128a08140c882b7052d0c8624b824085f7077476389ab07e226fc24b82fb117e537c0c0816f064208bca8c804f02d90c86088832085f7077417289d122560d644bf42e588e2124c12041e988e2124c0f441dda4f207744fa42b5883a360a0eec1dd19ea27ac4a5848d05f507761b382b5070e49e4b2881dd0312245c172917d1146462c9ce8906856b0ad44ed4387a4f21834308891703ba24fa1b3c2b513b60d9c1cb820319ea12c44f5894b0b960adc1c34367872e183467a965103120b9442c917d1046228c92185c30bca27ac47c83b111920d9c2af8d0114050ec6a24939d13410e5e93c89f4870f12d425884b30c1a1d3c42b436b81f64e6a01ec74900790a5e25a84b1052d0ad615a848106d50c86085808129bd0ad667a82b51272185c31885c305fe0c8215accf523aa0ad42f288ea807b184c01e43838ec215a4106820b070606ac27694768707024401484d50b150b5e16b83718b32355a1b5d27913ea0bee2e582fa86cf12bc25880870a3d0cae1d9806a864f1d740014323808e01cc05d42b58b8633d415a83218bb2277a15ac60f056a12b41bb415582ce0552183c4b5096618344088d5085ff120417d406b8eba01aa17dc4b509621d3ca40860d2b2d0bd62708f8b28364d8c2b785710e4e58b409e84d1020d0a5e14b88550b3d0b9625a84b10e9e169a16bc205096a12cc2fa87ef044d0b0607080f300e600a215fd1370fda20a445295490ede52920a3c0b3028d0ade144917d114652c215ac4b5096206442cf42af88da48ba156c73d0efd0aa61e28aa6826f5b0409b42a785ce110c1bc830f22b6012c01442a5854a440c27e910e854b145428490f0853744dc44e8322853337949688cb8852f12cc25a8808852b08f417a82e4851f1254a7142898bda17ac3a7859c84f311840b091590421028626485e71daa54b42a1856d0ad6023c07080a10d8214f213bc3f907fe0fcc579426780f247ea027c1d11f66033201fc03f009d055e10381570c01094e6228ca4849f045c19b42498c2a1542121c5612a2100de0a1945a8027004c01b4241802627fa11dc0130ced08e60098910845b004c2fe401580260052050c013014108ae00988868443004c1da41e9802627da0eec01313b90426009810883b3004c48041d1802623020e5c01311c9062e00983ba82f7004c41b416d8026202a0aac013100d04f600987fa826f004c3f1413580261e1a099c0130d31048e009876c820f004c3b241038026048a07bc0130e99035e009868e81a3004c33f40c5802638c2049c0130cf90246009817a811f004c32e4081802616c203fc0130b5901a600986b680cb004c4334063802612f2014c0130051013ea02867325f9004e032804f00260d4c4ec404f809e01fc0348063087e004c4ec8341133d01a6027807f00c6090c00982f1044201a445b83432a1a264203fc04f1d8e013c031824313b225244d78461080a585c308833d105256844cf91370df240bc9964063a256040a027c0651242013c031807f01021e54120902300260be440188f70c0637da027c96300c601fc4878081139e180c47382430baa1824b5295231ac6189c3a789b5134e21a44e584192a42013c498407f80fe) (q (ReplayFast.packedGroup 6 0x1362b48587093e107421480c9009a18dc54b40c98b0e0324895849f0a4215a42c3841d08521bccb0485450126494480883d88a4315a424f842308523cac3799609017600640378073247e16f40bdc6c50b1903262b48587093e107421480c9009a18dc270927b254e1552064c02d019215a42c3841d08521864b01901127f23e2c7bd854d116903262b485870852473c79580f5017601bc0398f8a812718648e381b1020d0136237861b1846471c0d8809318463dec064817b009a4aca049c0af0592148404980c9061918de80889c68c6757ac189462d8f0214b4777461385ce11bca3e9176838b07147968f3703b63cfa2fec48d0a9517de8c494cf2912540a2facf2905423c9a2f0c2350a5916fea13802c8b7717844e3439186da05841c8431588e60c522dcc4e1038e453408f417182e256f203ec5690b6e01f48dc45b186ca0d341af8bfa8b5f0fe45b845ad8ba22dfa278c4f10f7d169e3018b7a8b3f135407a85488b3b18244cd45878b0e0f962ed856907ca271a2cbc86903a717740e945958f2a38a22c3c61f005a1e54afa4585805a580a17ac4050fcd047e270861905ea024c08f85528af7429cafd43838bba186401683828af300b4afa45718ae215e427d8dd88af3416c28a8f3a8ae3412c82885091e711596105925a8ac7109c74a454b8c1623a229fc34d06ca2bb20ddc1bb0a7d09de2708550837709dc2a541b3837606cc014454b88221014578453f84ee2bf42058c8e86ff0dfc32592ce8a7b11dc07b452d8dea1bb403142a5854a2332295c1ad0b710cee2138257013e0cea293c46116690686418934c81e306ac0d040df81be03c2291d523196d08c605d938f00da08c2290c44d28d215920d0c1a10051147ea25875107e61dea28ec1a102ce07e228bd27710d103c607880288337066c3eb800a837315b40dc42239546088c28b851f18b20d741aa8ced184a10a428e8343190e12441aa8c250852360c5c1835d19da180ca8a926b17c212347fe451f8446145c2378ff7082914769b28cea8a2f088c5518cd706b20d341af8c59190e309428b841528c6125413e8e8b17c11466aeb88d28a2f33ac66b8aa3069a321c1ac8c5923162f848958b830263180c098450b8ea232ca283c495296d14163a88cc282ab11a410a406988de459200bc4b308ee01a4894801702a9078e36481e32a7112ce23b91a0893b1574a8844558ea231aa1ffc60b0f620aca111caa304822c7422a8ced0446321c1ff8cd706b231641228b8308ca49ac24e8be087ff2c7422a8ced044612cc643422388aa33b41a683430692335c62c8c250f1e340423786f32ace2f843988cc5091203f4365818f19c6088c1ff94b888ab0d941b1835d06a2335c6128c59190e459c20e8414852b015c58042358f02446a0adc15b0051055e30b8209005a11540ab912904320f6c092823482e705cc14a400782e6001a002c173000913fe0b9873e89f305cc3d4400b82e6002a278c1730f3913660b9863c89671e3c26c84b289bb35f419b44d98e1218cc12485270e5d13469a581be8967185425944c1a41a150225ed6c1005112e6936802c896b1b8c041867508de1f1c173924b125a1bac16286a5075e018c3c0876289671c24ae4872f04ce0922258c49904121bcc23982e70de24db47c68eef01ea03448a48c04895f4e941038cf5094b00b422ac6150af247521dec6f92b4109061208aa3077a335c22a8aa3069a49ac6434241848233aa1c3d17b1b1a493c070816d070d09063048b1d077a124c2528cab1ac62e0c2388240894b50e420ac05719890f1e3018b82877b2f841de8aa3082a0f1a22ac36519d9105666b8b1d08aa316420a849d8cd23314b0f835f184911561ac8cd6882b11942308b831d8e32aa1e3c3c7154504c649d8131027e595a1e3ccd7069a321a1decceb154610545f083bd078e11c477b43c7ac32182c5518b8319da090c62c43bd963a0ef412283c6877b12441de82e70c162e0c301961d15350ef65c18c592a2a1f7489b9387198a57941de441595461054643912b0686316220acb1d17c22e0c64386031e3a1fa43ef8de5195650e420a4451a2b60c3425c837b015910fe37c892c8877530443443c797c20f1c20ad1ab19890f1eaf28c59077b0d5461243bb8ea22f121dbc89d264d0a9e06b82a6856b123c15a4307957e472a139c411004908762468205226e22741de881e8077098ca1e803a842f0dcc20c928c837305bcade40578eba015a0c5c74911b90606058814882e706e40b983bb0c12060430184b50966080c7f18217129635d40c54217877618240c08603096a12cca9582031fc61fa445094c7265a1be407d90bb031506e610b81810776180c25a84b32a5621ac450947f289623bc471821d091a122c46881b9046e236a10ec21703020eec30184b50966080c3048fe30ba223aca95886b28fe0f1c4774217877618240c08603096a12cc10185d51fc505ce10b8273077618240c08603096a12cca9582031fc61fa44508933298e05cc99686f9076e273210bc21d2c6e0eec30481810c0612d4259952b10d618a410b87e504e622e42b0855d2a2a27544e4897905af1bcca964273877618240c08603096a12cca9582031fc620ac45082d6843b08741dd86090302180c25a84b32a56080c7f1882b114209cc16bc4650902153c3b7849c84e7) (ReplayFast.packedGroup 6 0x9fe089827f066d114624a820708ee0b9c0758451231900de0f2803683ab0d6c5a640bd88ca151c05e95490fba07544d14547a24e119405e81db2a9114965a5835b16cd1486219964f209113be2318b26896b046c384814d029612d4a7d94f9099b010405f44bb886a412425d840724e10dfe173837e896b046c94e40b981d602e2253c11b0e125332227cd63177d0f263058d62873b046c38494fb0cb90e4620b95ca870704f4396437f88e203ac27793112ca90cae0658ba8863b0c747d143238baa174457342d98c3246c20e6c1cd0ca50046006801084f31ca425a41cf880609e205ec603039d024e05e812d01250116328804481bf11dc06f42d388d20e42157c48f055d0a9e2c9832a8523004c11142778a4a0c8a139c2e714e1098624a86e08173459c1738491238211bc05c422188fe30020ecc47303b1080637e813a836f175413941b18c061194012417b891a138430c9137113a08a411380fb03124a749bb86f90f1a170209dc5d52215002e3e8800a826f0d0456e411f80fe455a065c60913d902f605e8c7906ba30b205ec35106863132049c3651c0a0d6461a404d82763cda022d2570441007616982d9008a02ea009c58700260074a3c403785ce0a9a00ec5870c7a004e2c38013089e5812009c6190b0e00742ee804d0126004c21281c70a42098405e8277152d004e00e80370bba1384009817a8127161c00e9505003a17742b48587009a024c01b80b70d960dfa049c61900cb46240d88f8a806f0e0c00ec58700ca007401b88f10521019601b96070b0d00de01b801d0ad2161c0268619038e024c2ed84c309c249ec29085510e4a1c9c3828701099a14d403180650eae465c2c64093a7f2030412b8423019602ec27680712cda0b4a01bc01d0b0e01340e380930bb600da049c4930182095c21180cb026e06dc05d40378ad2071caba811e803b00dc0268093073a08042ed856924f654043a48a33003a28221ced3852121080601b85872d7e024c1ce848f0c1215a4237862710d2227410086f914861234aae8a77094640bc20e83c8873b024c148c037148628748d58a8c8127161c23786590b0e186cab284930b0a176c04980af099e4aca130c0450195080688594c7091628ca065c04311f64f52026c587040211bc2888f31009a17749ae80cb0af240d413082a120f9032e2c382011aea013401b8a2f2a02032c895909084c301343209426840301342c3846f0a2215a410085f707923fc2100c5690a22013401b858708de164c10090350af213d427085db098649ec82f90771106210442491830f7a151c13084a70522124c247928684c30f5c218825f04c20e748c392c71fb63d1c6f1907c8a8f13d4811889b118650142989054879317dc30c9297266a0f4c2e04291aa82151c3509412840329545238a0b09161bf42ea912b2122442a083c6fd1b49032e5278a55148e156c4d9404d809a161ca2381070b0e11bc02695670402130c0654201879240420d8d1892d35041e02680cb09c2186427a82930ad2176c26185b705223eb482f937d2069032e2bc804d8b0e11bc4ae82010196161c30f804d08de128c24985b90c7246ca026c5870196080424f8429009a186c8e381b1020e03d48e642018b0e08042a5c46f12b9080601680cb0b0e11bc30f820100da152c25184930b7250c22a5c5870852580c9fc42bd8ab6152a100c0cb0b0e11bc30f820100ee16e4b04865528610806016858708de197c065802d0b0e00dc17884290ad218643b08209010633f46fe82012022227c2e092a71c39032e54b8663019600b42c3846f0c3e0af42dc830f08b21d82335caa92992290a065c0cb0cc700b42c3846f0cbf204c25140cb805a161c01b846f0ec211640418dfd1ae21b8c18e830f14ea0b2c45540378b0e00dca3c80ca8c5b0b9c143862d0ec5032e32f80370b0e11bc33196070cd601b4a0b80cb286236dcaf3466b952e197c33183830181198e01b93d28cbf161c32f8037288d197e331858708de00dcab382930cbe13d4a1384e1283a581c808866b0de61b2c398466b8ca245ac00190351fde219482f4663952e197e01b85788cbb1cbc39685550cea138427586d28b7703c42dd44c58dba1a7c26246558926024a065c0cb24a20c32327c46f12250dfe21482d8854f0a1415383dd08bd0046008825906fd00de2c380370c7b187c2dc8eef0ec216e48bb80f505ce124410594e50df516e63798790854f0dec14382a686230a1441f417b8ad205ec93d40b98c8e0c32026d011098500de31e804d0b0e11bc32785110caa01b413b8037017258c4b3f83110cb21ca42ed85b88cab161c288804d0c9e18f4237861f10423dec32c86388c9f2a5c31e42778c3211bc6ba82770e4a50c231ec6190b0e013432a863d08de187c3c888210c9e3dec32c92512cfe01dc32e855d1841197619887290e4e57a445a83108c9f187c2c3804d0caa18f43c8882108de3dec79e86590c9e494414f8077204d19662498d752a4210c42514655809a3cac30c91cf0082479405e464f837a2ff41ff8b968c7b50246ba80c081bf493c06f4639a4a201d4261404d8b0e01342378bae8c6f23ec8ab454d8ad255d405d852180de01cca3b41a78c32069a064c6030b59013602685870bb600b42b484290c32580c06493f90e6e1802064c429239e3cac02091e50175))) (q (ReplayFast.packedGroup 6 0x2dea09dc1b50276158c5528e8916f5158e09d81b50ac63b1c5bd473f8926360a2b1c6e70f52158c11185c90c12124c104874f273a1874451917d238e06242d284d30e7d1ec6104874f273a48dc45185ed22fa590426b861d0f5f134c2a847a98412187c3c896290c3e1ea43ba82408f571e8c31547a98b924e7445288270c561e9651687a38ac22e1a32cc61d0e5504ee32c81b502762a94588413b8cb2122c30181dd0df204ea382c2090c3a134c0ee46598e0a1e7430182230cb2088c30185c91646270c50e479d84121dd63b0874b87ca00b239fc4d70aa11c162b187048e57134ca9685570aa2099c39547058446171c30186588ac71874104847d8ec2134c2df41b58ac6051c23e81b50ac61c1402f8b588e0b11942b1847d036a2b840edc48103b61be40ee447d8ac6051c23e45d38ba206c223ec1b50ac611f42e946d98b8e1962354c0cf2399174e02f8b6888fb158c30e81190aa6155c35484650412134c39f847c836b158c0da81470ba511563ae84550005174e74485d316c11b162ea85c715d1174e45d8aee89a71c14900813d011e134c2a041b5836a158a282c5d50b8e2ad214bc25700350a362e38b1c8217125c1b9951f083606941468297021506d60a381b486eb1d3c28241b586ea174c0da94668ba73a24b3b847d0ce50dd624d861f0f2a174c1ba461b963a1b142e392368ba703bc37987a50a924bb4398869f259634421bace890ba60dd41a08b5686eb180c1a0837511761b6491b45d38c36082408c8a97005a46921fdc5d307f519ce1a0867283470d041a78c5e833b082408c861d0e95051eb1d81190c3a2fa40ce81a30aa6072c2ab8147275111f630e811908fa126c2ab86f903b604da1d3c02d0459076e3018609221656841d381db0f5d158e2b18c650eea158c53b47758ac61dd23c6c8fb04ae2ff23bac78d05221dd475e8b608eeb171c3ba8d3c8f1b0d6461b47878eea51fa2b1c563069a2a0a3bdc60316d11dde97796868eeb21a444e88ce8ee7171c1114771808249922b1cec70ac51a063ca90e88ac70d3430e847d041228b43b887730522181c2e381b10d020fac2b147738682299a3b8ca2d08ca424424d861f143a06dc99f8607234a088a3b7d47f04451db630f8dc50bd241da2b1d091052211f43b696a50b8a2a742b18b908edb1d243aa8eb115191d962ad8d0c8ec703bc379892900351d7e7d7926e8eb703b40a54759845619740e545f58bea0a7c15c8f8e8eaf177467b415b814a07b40ad474d8f222a7a3a5c5530aae1aa439fd467240214b2054c19f2c150276054809d00510ac615883de8deb1cfc37a8c89068e309a39fcc7719b20d2c60a4737801a061a359c47f0d661932399c44d08a610841ef45c18c3203c42e0472d8166053a38ec00727211c56454814a8e2356043ee470183ea02c4ae646eb8e122112331c10d2a4d19761bc816b255509aeaeb826a89970d4c1a08bf883bf05840ef84cb01ed13fe93990bd0289008e20b83732d5e1b3c61d86a1004513e605a814c8997198c3ec4307829e1b940e54237a3960c1cac487e90ece08da11cc36f1bcd08de40a82d2836b046430e8557008a154a08bc1171a66187411b8557036a06bc2a981cb275247842a184cb047108be24b81190c3a08bc2ab81b5035e154c0e580450a89136608781150052072c2d944b3880a1baa1c7c1cb0a890dbe30c80ed040e247a19dc75d1982000a085c10b01620cec0fa4153840a227440f8d570e96054a075c2e701d6235a0b3c4f909b213fc1b7838e80ff0b9c03f40eb88ee12cc075821f0302059c2a345f7822a00a224cc37323210ede1db85f6823f120c08f407f97ce232c24c8117033a068c32e807f030109ce13e881904e61084380470b813200a2383c37325b51c06089810d18d200a208fc2e7023d0cee0b481790051047e19d811e8dff1084ac7463784ae109c31b46f586c20d3c5fc42e985d25252376d48b08720882375c40f180d1ba60058164847f08f411f881e826f1ba409b8b0e8dd30d3c1a28ad48dcf3b1c55b46e5822a53d2370cb1701122b3a36ec41d26c91b663a78ad88d8b1d3c58e46c1955a100455843f5959e0fd458346b785361f720cdd39d03351ace14d88288d635884b0b46ad914e5292355c46910491a761ad83651419066ead9932d1aae05440808751033500f60c4803d044514663a885188d3310d42db84328d2f1ae45644695a0fa1c84835468f95fa0ff4563468d8d1a14fe572853f141d1a361a7835114251a2e58e8687a77e2c1a07bc0f71bc9198e2f687b282db172430484870eaa05b42f696a4832712143a987a282db35440c9866281ef05843f0404f852e013c08580f7056e020422180e503a205b495546858e12196a340c34f069a2aa233fc60714c119f604993f68cef2ec41ad8b988ce70d3c5aa467188e63b2a337c0852ac519b617685b68757114c22283aa864311dc19046638eaa527a32fd45f10d1197608b94af17cd093e5f38645049e11141e9923a80a31d7402846598e9e48da32ac48917e50fee2ad862a839b1d64af040bd88ca180c305847f017a189c01281cd2ce1078604283fb03c1194e3ef82468ca3118c2308a5a8c8302d40a7463d8c3e586231cc7072b5917de44e91372b6616240c492928b6f12549174585888a58722bcc11b2999151e08681130051) (q (ReplayFast.packedGroup 6 0x1c6c05a85330a5214bc83e905f20aa1c843488d2d204650b42a0471b8702006c95e803e8e071b3c33a952c819b0bb408680dd0199027604e814d029e044c0e5427f8cc609fc0c2c1cb005213540c280a72d2d0ce65c18ec316e10aae623951715bd096e08d8a96807f1444afd876d0992415427a8ec70702006c1558293007e408c12d86e7092a4734a96926506710aae1c085112bf61db4264905509ea3b1c8e6952d2b3a25ac7a39023055600fa373c2ef04450eb66c2858307591a26aee886a8ac701ec8da44e7956a1f9c58543398e3656ba177c59300a10976236863905de023c22d833306721c0c273874504ba1a2222dc4530ac6116a177c46d0e4e513c19b845305de1a94b5780628d8b11ac30182128cff2e1c1ae8b568caf0b9c239958c84af0e048c5801b803650e412b46218c062ada12bc257031604d43438ac283273b0c0cc913710d25184a3f85ed0c42064a12bc18b060604d412b461b82da2f2212bd58504ad11f666485611519095e7638137827a1b6200dc3030316006c2c9861b0c061b9a00dc13703160c0c09a847d0cae195405e8341068e06f476386c504ae006c1a68a2c8caf11f4763813d0cfe21ac3ef83470cae1bcc5cb87771671195e23e8341174d11f65e986551d8e169a14bc8a5273904de0c58303026a04dc14b8b1106ef0d3c59142978b920a5c895847d0caa02f41bb9137170e21a468686570ab628b483887bd81de473223ec34f17c90a5e89585a70caa2f4a09bc18b060604d409b8ec7052d1056668855b19b90a5e14b81a30b4d0a5e32a8454831711f414b818b27e210520c5c303026a0a5c23e8ec717c212241e387b12ce2062458e95172d4a062c66247bb86060a5c23e861f0f761094a7447bb99da1edc1e387b1020d1edea5a82228f63175458e41d1829a052c04c81ca81cb120c0ba94c501b203940e880f1013207d236dca2d10662e1a23ec47d038e1b6a23ec47d0db51e3604785448e17029438544a1979212845ed4015802a07f20e3c7752bf611740e3812f04591bbea1c8bc888fb1864009847d0dd35adc7dc46db8c3e1e44afd45878ba22dca14bc587052e0c0c36d82231d120f1c2448b8308ca156435b96910d52085236dc58719ad1b1656f80bd16ad16ee30c847d08ba069a2bdc17d0bba4b6229fc5d119a10a5e29f8303026a161c1118bcd068e0d045ca8297174508e60588306827b180c59c405d847201743c085bf0dde04f211cc475047114fe2bd8ced060615ec1a78cd689e3457c67444e18ad2186427080b30a6e133c2dd810f0aa5126630c94d488ab11541a78341174911565e88345173d10de3ba822287a303bc39643238c06054a181c00918c906a61b9847502ea53140d48700853b13c4ab9415384de51fa004c009026a054c2128bb327e231c422a875124fa06249f7428b84ae12620a9c13502a62ecc2e385d1190e540464141958c1644dc6a6912504520a2c4dc81950539054e004813502a62ecc63d8c8708fe1ea4301885316c105ce01a86e882a700240e481350b262ecc3058c7b08fe214c5b0860308ca06c431396472ce221a443580610fbe449cb438151006a031c885817302a50c060cc819282e71b6c0b940098012319214ec0350009002609a800915de2ecc8d5943918e109061038774801304d40048c7b15de3a241208e8911762ca2120c0bd16c106d65a4835b16bd002609a8009036a1bcc00987ba836b09042e18323036a088c12ac4c92b56543c3a1808f0a81090630f8ec70f2a41dc71487752c7a2fac11186090bd21edcacd8191171d08be2cd80028013187c09a933f0cfa0a44239801305e21e6c3b68e290a7e132482a82552046095c5c581911fde07041b9822f0012117c81a847907a22fcc824829d037908be18183010a9106d62c986c4826b04d40da822f048210dc630466f8fbe21aca3f44379aea0abeaa584548483551463d422f836a04d412082af045e2a94630422f954a2b947448b5b0c062c941178c66855f04d463282af048204d453b861f0f223984646836317f909061208aa5055f04d40da8c7a848304d43d88c650412187c3ce82410c0e29dc57785c902da31c420b8ec716c2180c4f895130f5221ac4368c37086e1f7c3ed86f3042a084c77780cf02ba0abc86992ed0f1a17a4060866f0826240a3dbca0f155e544c56847b1826a06d45368c6115ca1edc3d88c2d0de61eee30f87952a5a1db23d8c5d50c121ec23dbc5d50c1229b40098c2d0f63544c7638b5a8277192caef4135826a2a9409d81b519411d8e3b1801b0592523a09ac13505221ec40098397aa96014209ac13502762a0a09ac7b1026a0e5caa5800d0f6e10a40558f7b009655ba3dbc13b0f6e302a09ac7b1027606d461c86090f86327c30e8209026a1ef42e387ba8f8718242b09511026a2d8a3decc392a262d8a3d8c13b0f7a44ac14887b121221b623d8d12b05221ec424587c30ac2255c4e188a50c06209ca988ab08f871ecc5b347b185222bec2e487b08403122c10047bd82761ef45418afb0baa18243e0cb692a2631023dec1b502760b9465047bb88fa326a3dbc33f0692296a17dc20905f5158e12e9688827706d409d8563154a1eda3dcc5c72d251ede085963b0a171d74001874f0a15158e09d81b50916158c3ce87b584461ece30187a98e9e22f22b1d54510a6) (ReplayFast.packedGroup 6 0xfcb13847f0936109c305817d0c3e44941308229031203ec0fc81f50c72177404f84f304461e543ae822f20bd074e0e98223005e07ac3018217277e2dc20f5c1d304460a04a3f41d38502182c0e985a703d6189a0e9c03f005e06dc2b485dd02ea109c0be846d09223e5c0e986030b1a2dc43a88743031a03ec12e41d385020bb43058627007e00bc0db84830bba109c305817d03a61f74246827b0fda22942e8944b077232fa13dd5b3265a062407d81fb015602dc04f85ad005209ec9ab41d383a600fa140c02f0c1600fc43491370602088c76182610502171cb374281805e00fc213817d050109862138260860321a489b802f007e1774213817d03f20624ad94281892211b444e91372c3a1624140830085db0a340c1876f05d705d42dd803e830721a444e8183055752c4111426186e6125413e8819283e0f7ca9f802903120bb4afb82248307165c01f4175805e182c01f817d030605fc0ba826105d6118c1558223061a06641fc8220861b11f4a3042eb805e060c01f817d02fe0aac11182bb8326311a130c03f29a20aac111821f8b8e0a8c65b4175807e05f4017818302fe21a489b8261043e44941ad835902ea2a8210fc03f005e060ca6882ab043e088a155c175007d098644e9137007e05f4017818302fe09840ba82231d8633241b28a5c82eb109c2ee817484c300fc0be802f03060aac0bfc475084e05fc0f28fbc830700fc01784270c16187c0c182bb09364cfc0d3822305d60dcc24a827d04c20f7c3a48189224a1fac2e3947f22fa168215dc1830c160aea175d47f0c06064c5b842bb805e00fc30f82eb0b4e4cfcb138627034e1ee20c1c02f042e21a489b803f005e109c305817d0306121476182bb044d060e0c18b708603116c3a183aa85570bac155425586b20d6c520417f884e11d41b9881904aa507c0bf8028847b07fc0fa85c32d31087e43491371d86085c65b4175890605d423a91b7043e03841ed80f1047906a620d81a8847b027c0fd421d82a631220cac603026211fc0ca823d043906de24a827d15c5016ead98005265900be01f817d00b600bc0f5846d084a573422b81b6851b180c5ab405b851a016c1758a94851b3b1c02d918b051a0baea61803e8577088c0c493e8851b0aec305828c85772e7c7878b2e85575244621428d96f6544c627405b9d8e016a13dc0cf2b6d016e02d849b03d7187c99f803f036f069c3b9405b83d642440db805b081e295a0f8c1a7044507ae0db813106be0d6459d41b78936462c5c4402f807e06dc212802f0c3e4cfc0d3405b851a0e52017c381007e06dc212822308360c6430f87950eba3d1c00185c7039241dc0f581f11fde3f6c0a8805b0b3600bc82f92f7206a0efc34d93c904f50a8e2428199060217b4b38428d8c1611fc012835f2c85095e97b92cf0d4a14ea0dbc03f228e170c8c595cb036e00fc30f87951e8e4124b27825703ea062414682a3057640d42b1907c851b06f455d425782fa00fa0dbd5cb036d0956106866c836f00fc3838373092a170c8c5861f0f2a3d1c824817d0bba179c12a81f50c121e8482a818920be13f4838862710d244dc0db82a3057640d483e82872b8a1b4a12ac581075906de5c991251825060e546847d2a22311a01fc03f0702006c30f818307221e541c8933f1de5060e0b8803f0702006c0c182e708e651920c1c1830c3e1e6c01f8381003605c405e82e701de455c219904907ea1a3a0c1c03f0702006c0b8847305ce519401f83810c7a006a0b8c03f0702006c30f8171267e060c2ca832c830700fc177829082e300fc148838100360e4417740bd807e11cc1c0801b05ce187c05e94650de60a44009831522b644bc77781830f2a05c20c1c6f105ce1244ae583912292191c1cf83930eba1bec2ff873b01a102f601f84730702006c173861f0f2251e405e8291267e05c61778e290b6d02f605e861f0702006c01f879128f211cc17380ef2382455c18681e50b6e1a647639049082217542d39517196d02f630f83810036095c01f879128f211cc17380bd05224cfc71485b70c3502f61c0801b04ae00fca3c847305ce03bc8e09157061a07942db8520807f05c405e828d007e05c42e18255017a174458b417182e2187c05e81b70f2a4cfc1c08ec70c1618843138869113a38a400d8183092a0dcca58927707d61d8427341b782e202f415581b70d150aae1c0801b06e6105c15586212bca56c2155c4170702006c305827f8876189a0dbc183048218820c1d523160d05c612b8ac3017b060cac2827f1d8e060c05e958502e2187c3ca81b7170509fe0c181710c3e1e5466b81b79c520baa0c1cec702e2095c5e9813d090218240db88bb09dd05c60b88183040e0786ac281c78eea1eda0c1d43902e200fc2c7860303c2071c0c185c90f61060e12b81c703825b041c0801b0b1e180c24881830e1209fc2bc41e18baa0aaa0e3c1c703c1163e8d58b7083c30e0400d932b0baa060c3019091037a07845b841838c16545c5b89513151905c612b858f296a290ca1c81711792512c4528183104e457c5e18bda8b1f095c09e85d52a461bba0f0c18f0b1e56fc0f0471b8ac2156c54e42958ab62c5a0b8c61b17c102761778294807f0e0400d8511013a1db471582ff007d027601f83810036033404e871b0b8615b40b8471b8a2200fc83584f520ee))))) (q (q (q (ReplayFast.packedGroup 6 0x7d48939687069e058c0af80c712ce0a720d8c147043e001e0ea80070362180c5c341b1800e180c0d8835b03a618ac2ad8b510bce13846e58b5283a721a4439913710624494293836103a509fe2f395bd09ca02420f5c53709ca1d620d8c02f0a49001e23f860b0c4e21cc4188007269a05960178b67036230fa003c60b0c4e21cc418886b0fbe11fcb3881892c8e07241ad800b03ea149c1b091272d0e058c06395730f7e001c4b886ff129d002e030802f0a4a25b48939687006a05440b280c7001507560a3802f03aa07ac3018b2b1662179c2708dcb166507ae0a3802f03d62ef417a8b3683d707ac38c873483d7051c0f5862b10d61f7c0ea814705022cdc13f8bd8850318ac43587df03aa051c1ad8b27174209fe354968683ab051c01784f5005a07542ad8bbd05fe07ee6e58bde83ab051c0ea81eb8c0607ec59b41d58c5621cc418886b0fbe051c01781d503d611848939687019e150c6bc9015070a212a0bdcc9902f6326a13dd137113a09861b895b284bb0d040cac4650a4e0654414422fa51a114c53841d38312074a10fc4550ced084e059814c83f7051c1ad8b268363182c301847f2ce206240d8835b06820d4c1818c090dfe0fe464a41f588fe182c2309671004a06241f6840103a507ae593835b166d07560178bbd06b62e6a0e9c18503a61bfc0ea8cc883a707ac59d41b5819e055202ac4cf0b2250f402a4147836a051c1048436839b233c61c41bda4d604d20cbc1971b962a120dbca251b96289a0dac593072d065e301865f28fd064e6a8912d0a4d061633981b4830721a444e8d51160d05ce3c89446822703340e881130203072ca55802881934efc65b402f82020e040178135019204f40c586d9001103261c0802f0316171c064410190a600fa064c03f10a604040648381005e00242d383410519040601f8853070200bc0c586070c4e21ac3ef8009091259c40cb955d020203fc064803f0392060c1a08b7b185e4d5c4eb817283070e0401f81c916ae478c1098215130605ca064c381005e062c2e38381007e5344017818b0b26032430193f102e903261c0803f084a11b40178009091205f4b38818901921c0422584a281930e04017818b00121224b388189007e11b42c980c928da23747dd8dac81931224b38819914962a3204fc7ed052d00e624487b2805f00bc01f918b10a62ce401f80c9030607d404f8039005e462c1a98b96830700e4232802f231607345e4417f839a2f12064c09f007200bc8c583591485027e017918b174d00e6017803f2316530c5e9402f805e032401c809f02fe00fc0fa885306a62d1a0bfc03f10a6032401c809f08c607345b8417596e2064c5c1409f807e214c5ab8039807e00bc0ba81f506e6106ca0f8495030605fc064809f02fa061486287450e860344331803906a6591201cc60308fe00fcb3880390312029425e4185807e05d420d86030c16170c13f4175830605fc064802f02ea00fc0db81bd105226b4b604175807e02c430180390b8605d40c491250fd244dc3ef88692d0e033c8e6947f2d2100e6301860b0c4e591c43580fb0fbe00e4b43418382fe032401f802f10a606140fa8182830b05fc15d8c5882ff0324017803f090615ec0bf8185037b180c23f860b036e20a441591370fbe08a4b4380fb019e05240528099019a00a20dbc35311a630420c2c03f0906177430180b102ea06240d591250fd21f7cb4380cf029204340c2417f813e00bc01f85dd0192214c0e991250312129c0bac0b12a6d032601f80c90af600fc42994c30b4e106c21d81b68193032401784a7013d032601f802f10a6530c0be8427016207d40648b6b02ea12142ee81fb0b4e0624b38915f0b0d032601f802f298607d4064821f19ad032601f802f2986109c05881f502fa17740fd81890c0632dc242967122be14fa04fc03f013e214c0bf80c9030606f40f5c35b06a62d120dec03f10a605fc064809f0306180c1ad81bd28fe33b20dec87310625a742078c2a83070a340c1947f18b1060e43988312d3a103c5f8409f819200fc42994c30b4e06dc01f809f06e6106c24a8516813f032401f88532986027a0bacb6b03262dd2064c17f007e214c0be857b02ea060c2b485dd03d620b441787ad104e08bc30181bd0b1a2e1c207915f0d761cf4064877e845f182c313835b0ba213c20c1cc5f06c22fc20bac03f005e214ca61817f0c1605f42d385690bba337465b817518321aec31483fd10da457c2c687ad0a7e0ab20bfc03f005e214ca61817d084e02c40bf81f5013e060c117860b03d620a489b9125067206243018af503f508be439883103d5060e305828d03a644940c481fb0b86189c4398831030507d6213837304fa2064a0f953f00520434757409f8b4e027c0dbd47f19ad027e04f8cd7033232da0bfc03f005e02c4213885302fa17740db81fb031205fc89291371052074c0f5c35b170e234c66441d3a26e20a40c1cb5711a6311a0bfc03f005e530c429809f0c16169c31481758bba138420a409f8c1621a489b9125044e121465b402f807e05f40178175013e05fc1758223030651842e382a3151a02842ae8cbe813f05d401781d3013e44dc0f582230c0a0a341ac909083d7074c0178175013e44dc414969d007e06dc0f586030b5d07ae017817503a6027c89b88690c16189cb3b82be813f) (q (ReplayFast.packedGroup 6 0x182c344862682cb2d1c5bf8d5708121af4a2940d9aa46325a055c11b289d0286233824b015501660bb8e0100b2086426780d901e101660bb85dd0ad2086c10c81f903ee110c06c809902b50096304802480a72efc1258b96800f001c1038775028e001c02c805302ca2a540bf822317ee0284668417f90d222745e98241055505960298cdd00b205fc0b28007040e158419a843682ff051c0298bd282cb014c02c8a94819344dc44e82610445014e0b2800702fe01641038181019202840298c56819300bc0648365187d06060bf8059000e081c0a3802f10d221cc41881810eea088c23f889d005e4d340e64181ac2e2e6a0bfc35902cb001c103877500b2088c0178dcb150503263ba80fe804b120401240ab87de586a02cd4f3000f05fc0a3800700b202ac0648bd30b76180c07d816503021fa499641818fbe53fc54a40c982fe016400381810b7613640c280c919ad0606003811b02fe01640a3818082ff016466e80ab0c06016400380fb032a067c0bf835d1529067e0ca800700b202ac30180fb02a2123415e8cd0832b051c02c8bd282ff297c2b085fc82a3043c08a84d9012213242f3856d0b15044e40c81128247179c0fe40ab96f60166055805902fe182c00380fb08fe08a489b882902620544017934d14b502ae0bf815100b2180c305800701f611fc11491371052224c1f587e90fbe449c0ae823d026200bc1a083531506295c29380ab151a29dc0c2812282ff051c5d3815100b2180c0a3817f105620bc3ef88272d0e53fc06791cd005a28ec0d38779044505fe0a38151005e585c1ac8a3482a3016400381510c1603ec23f82290c06591c232860b057d05460a3848102a2016423280070b7613643d9817f030b067c32e4151800e051c08d821e80c32ef44ab830280b3001c07d802f00b20184305847f045244dc414815108c60d64aa48405144901860a3802f1656016430f818480b3001c02c860b01f611fc1149137105200bc08d806102a34d345a540618682585c1814059800e046c0a84007832a01840a38059000e2e7c2dd81658c060872003c147000e01840ca805902ca0c8c0d041658c1228e4a8995110aba06c45e54059832a180c0308147000e00bc02c8b9f14be30e4626860b08d21584314886b0fbe085406791cd005a069c0a3821d173d01660ca8061000e059430580592a26090ca88855d199e06c654b877280b32a4c305848d036221a402c80d48363180c314855b151e2a5c0cbc7a9154505960308164832b2dec030c061032a04c40a38007032e59645c491cf1e561c2431c963f016e497a0cbc131028e0d641b28ba4832b06c40308007032a299c23f8603005e07d41a0825d032e2fac535842103d6449cb43815d05f208f43ab80ab2aee04120f5c60b0fba1f7c89b889d10d6091c892854f03d6189a0cbc02f03ea57243848555066e4c041d18aa30732065c13f84952a4d07d61a9834114920c0c38483a329f62a8c9df8a7883d71664551419583620184003802f03d6296c532834f032a296452e836103ea29120f5c02f03d6097433e835306b6295454581f5884208ba0f5c35b150106c60038147146200bc51a82551b9606862dd822280c30184003802f036206845a5834d16920e8c07f41b180c206841b28b54830b4cfc0c241a186b201820c2c1a701ff372c1114061828e001c50f860b005e194451281b7044610141de90ba800f051c030800701fe06040c286030b76335c63d84890f5106160a3800700c203fc0c08b5b091216ec5ba85a70f5106065978bab0c06122c3d485bb1799018600380ff030a01840c080b30992179c8e6952d2a8e14dc06e808f0ad609fa0c0c5bb0c0612040d086b70ab25a1c0678181036207561a08c588363182c2e281b103aa0d042008bec83ab00bc65341a18b76182c24083030f6631f420285d280c3001c07f85bb00c22e0c01783411b962d2a030c061060506160a380ff0902001c0a885bb0f662eb41a08ba282a3051c5938341165103fe0039639029a052c04c8759094d001e0a881850342182c003812d03aa180c313886b0fbe03fc9ab81eb019e473401681a719aa182c137862681ff182c301862710d61f7c0178975187230b40aa9475091200d4aae967101fe1c720f5c12d0342075430586030c4e041c06a4045873201149bb418583d605460d080070b86187c3cb95fb19ae17140648cd1016613240c240d590d244dcad9886b0fbe180c23586c526ae03540a841eb800e06840ea86030c16189c43587df10d20c64096802f03d607d461c41eb90d61f7c43491370c060c64096846b0d8a4d5c01a95b302a305440f541f588d20554a3a816302be07ae89b820500b7123411f805a83ab001c5bd41a1800e05960a38bd2812f041c5d54007812e05940d081d5000e30d430186b7140a5a1a003c00702ca06842e185c703d613842e383a703d70d0464241d596be0d045aa41b188ca06c20b2c1a1000e03342e185c703aa059467641d58ba233a20e9c5c70ba2069c67041b18442166413541a1800e187c1ad87972bf6171c62c418583d647320b2c0b30992457c29b84e90121025e0a38be506b6051c5d3400b8bba1382003c007012e001c0d8800b08fe182c313887303420592005c00b012f180c0c240619b962d72005c60b0392591c04b862700c221ac3ef835b0016) (ReplayFast.packedGroup 6 0x45dc8e085e083470a4400341a1924a07a4516419f8b92071a0cdc5c7149505c60b88a10832b1f7c0aa417580de06fa0aed273286e086208fc11b0745041e38486eb02363a3a06cc191191a337406c815d18b6068a06cccdd133a32ba065c6eb02361c242aa82131af900ee1c08aa5018e164c002803a818f031c06580d9017a56145df40d9837a032e0638925019652d4ac28aa51671032e1c080c70b26187c06580ed0f2a0362073cdcb2b0a2f4a06cc0050eda190425d40cb818e249438295851b962cba063c0cb000a031ca5a86210b8e1ea4a3f9523091a21a45838ac3113a57bc12740cb800a031ca5a86210db22bba063c005007e2bec04bc0051b962c4203fd63705dd0196076875b00da053a030c0ef0de61d8c8d9403b8c3e58dc3cc842f03761d3c874403583f207f404c8090800b00143de8006800b001c30f819b006a58640cd8005000e00d403f802d02ea180c5ed848d0f5200ec65f851905fe332a01dc00702ea01fc5ed82e7005a1254139919f1d1601844148287050a08ec9fe8ca7091a4d3420a4035806a066c30f803b0f22511c36a86948077001c01a9505000a066c0ba8603190232f4245944b0ea222943f6803b17b21ea4a918003265a33842e192a70c3215a4032902e8077001ca828cbd0c1211bc01d9165212a307a01ac005033633a4668834f1905001600380050336187cb0c803480c318243018862806b1824003800500fe066c0ba86030ba200d42ad80cb0c4621a4439889d10620654030919f2962355c06c8cc50e92039c08f8483076e0b642d48053033e00a2030c603034100d62e88609000e01fc0ba86032a46189c4348be5233e3322002c0350336001ca8281750c06072409685d1154a00140d88be4800b1824301848d2ce25574a9186270f5221a443580550fbe00141818107192900d60cd860902ea180c00385d10c4e21a401a803b06060a6c03040358ba2180c304862710e620c4b0b8cdd06d231ea002c89d226e180c101846902aa51d411f80c7006a057c00240618c12189c439883110d2227404b9617119e1eec0304097812e2f420cdd64d000d00160cd800483432f4c467859d17c21d245df852b094106562e8800700fe05d43019617032a467c5e94195ac2e148a0bac0072c9a05d20c5c41b03b1060602985f682eb001c0ba861f08de1e44a2380c3095203bc212844d029e57cc1894175800e464c5bd8b8702ea0d3c5b04175800e03bc9a44173892a5382011c46d00450596387868c82a3187417d40b981720dfa008c25f002104f63918278821735140d440e781ce195a074c1150931036e465810a81ab0c0c63140bd839202f200dc381003501561c0818a80130e04004405381b60ba201dc07f0269001e029800704461d2c0d34007828e01540038603007600bca3f886910d622743ef94b117362e84064c6a902a9015602984f5005a01540f84053800e180c01d8053019200b40d380d502a6314206ac0c9005a069c01d8c5900ab014c003826f0ef1014e0a3803b174d001e01d800729a22d5a01dc0d500a6180c01d83e5239a088c067866f26ad014e06a80550076014c003802f2a5a53445b48a2d0bce16ec8e6822302ea22b42e3841f068606845b08edd168d035601d80c982a2084a02ac00729a2187c5c3879129a2511c1ab8b468077014c305802d00aa00ec06a82432a2a544c3ee80c903a50356301802d091a1ea406a40c98b76032206ac1a7154500ee00394d116fe0154029800729a200ec51685ad0aba18ac4349137113a0acc5b0944b2bca2dc203bc355168d0156029860b000e015430180d5085202c4a7880772c71035606a805300aa11ac003860b040a00bc65380e9027a4e5c81182f304962094606413d9842092c204833f201e320c20f849f291a32fa074c02f2975035602a80530c06182c2e8862710d221ac89b87df26ae033c38a405580aa001c01d8429005e03a201dc0d500a6001ca68802f168e16b40b287510e9e2dc45c1841f0bba00ec0d040d5800e53440178b6880ef033c07d93570fba1f7c89b886b044a189c0c4900080ab001c30f8173025a014c02a8077184230ac301860b0ab603543144077805e187c03b8ca704961e44a5d902280ef187c36a87910d7a41f202ac00729a22dfc5a3802f0c3e01546bc82631e96099485e803b001a18fc2ee84f30f220a9202ac02f000e534403b86d500a901de5b3835716790156a68824b08120d5c5be86bd214201542e885dd217101565c0874f1256430a029c1eb00a601540a38a430c1216ec3b9951280ab001c0a3813d0166179c109814f030210a45cb802f027a179c05980070426053c0c0842900aa107c03b8147032a2efa09ec14717b6001ca6881471672001ca688147027a1744304862710d61f7c9ab80cf2a46052c5e4818509b103a6a7880e92c7202c418386e5023655dc0c282d12d620b6a029c14717ca051c02981eb0c12090c52141eb800e53440a38b3880a7051c5f28053000e1444a234053828e00bc30f81eb0166179c3c8805500a6408a02ac26324e650dc02a41eb828e187c36a87911d6a2e5a0e6c4d903a106c6304855b06d20caa0d0c24b0812427a0b3c27102cd02ae055923a833f13b42e04015802a07fa0cac24b1e660a7c8064181816600546da40d593660352055c445015501de03b825682ff))) (q (ReplayFast.packedGroup 6 0x249402a8b5f06ca2d6a00dcc7516ba120400d4055826a249403f8a228043005c00481350412017c17280210eea088c1f88093001200e41908c708043002402f803914ed005e01c8aef0012015455280390c12005c01080d900260aba06cc14715a22bb41218aae8043002455284930c3a00e409a8a0f01b2001c034954b148e471c53583ef0041015602a8009025a08243ba8223026a372c01c8c7a80ab00e402a8a7681b300e40d18a0e802f00e4004801715da0b94004801700be059201cc0d9025a00e40048135041218740a882e502a61dd426982230aae249406386f306862d5a0a9c0d9025a00e400482090eea054c2e4822282a703640a9800902a20b9430486270c56180c3d1415380720024104877502a20b9409a886910d622743ef895724224e745c041518012187406c812d007204d410481510eea088c49285c902a6134c2ab80c70de62d3a0a9c7ab10d221ac439889d0fbe20c44ab9211137a2de20a8c0090c3a0824900815109a603ca0a8c0090072054406c812d04121dd411185c90c56158409a8dcb19b9054600480d910d222740a940f38aae1544063808f09c600b40a880f30b65031e2a0952d09aa031a0a9c12d04121dd49ce8222823315442df856509d618041ed856f0f190366004820901b22a9410a800900720364552861d034204d206cc0d900121c1408c8039001204de09a8209086e249451641198012082402f84370012017c09a8dcb1529036601c8609001204d46b18039001203641728aa52122080451540d9801208243ba80d917060364004861d0072122c09a83810b924e740db87a9114604648be855309ae0a2206cc039001208243ba813500be088c1f8867d0012017c1908a8c80fb2b7c24e8b16807301f406c812d0072122c00482090eea1ed455b407d801201f4003954b01b204b41488d7500a1036603e8039091600241048aa521221dd40cb407d80fa0d34588807d025a001c1488009026a372c00380090c3a082406c800703a6270c66e407d807201f43048009026a2c442308a1d03ba1be420295a081b31bcc269952d0b3e5584063c02d02a101f6245800500fa001a01cc00905ca002401c812d041210dc00481351b96005c58840398012017c0a38a1c8037180c128400980722ecc01c8009000a006c5df80c701b200e400480fd167224945f040c780720024002801b296a04dc5db834f177a031c07e8bb8826f00e400480fd026e031c5f04137826e0d3c07e81fa826f52d45e940d9807200240028ac2813f03f455e403980720c0c305809f1ac6002401c809f01fa0364ac28b5c81b3002407e809f007252d407691cd190e0c0c06388d5004e31e42ad8c72813f00e40048055800a2bba01cc009000a006c02a803901b2031c1e4809f195503660638005163a027ea808775005a082c06c4039813e00e43018005003604dc6f28cab195e54044d9855b194d04de3ee87df113a091ca648cec813f00e43018005163a2c8ca8082951365015602a8009013e04ae5c180fd8eea082c22e80d989b208b204fc0d9013e51ea06cc005156d01560048055040e52d406380c9270a1dd40ea40c9876a335a02ac00900aa036406482070eea0d3c67640d9800a0dda02ac20700aa1dd4a5a8cd680ab0154064d4b50c16001400d81910b924a2c37e80d880ab52d40028b10801301540048bb280ab032400d80550012182459c844f15850326003829100aa002409b407d843a0a4202ac00900aa44ac1a18ba680ab290c004c15300aa0024181860b16c2358c577400980fa182c004848905661fb4452878b0df2032411183b52176506c10680790255032607e807d80aa054c30580c902a6015400d9091143a28b454186552422194c111405582a6001c1488055091a1ecc5b0405580fa29dc0a9909100a9054e103815303d610dcac28aee82a7081c21b912b000e03f4ac28a1c81930c0c5118d63141d01f615987ed114a032202ac48900f90026004805517c901f600387a90521015602a800906a22eca02aca43001301f400480550912054c15987ed114a52020a9caa900fa002402a81f50012122402a802f1d7a087203ec07d191a07bc148815300fa08943018229045d08960f7829102a6158403e860b0c5221ac3ef8229045e001c1128302845f0d745a4422983de084a112d21104862b420f7c38b02a501f60a98ed900fa180c0f7822304822e1a0f7c15301fb0acc3f688a509125202064c007273a0a4203ec15305661fb445294c70df203f40c687491db21fa452583ff0aba03242e181ef0c321dd485d807d043f0834095419b87ce088a064c00703d60a440cd87df19d2032436d4213840e10da0a9c21314ea054c1488007141e2a8c18187752a02081c5378a230ab618920a9c153212207acac28a0e8427182c24482131502386437e88a525161fb4413822901f6087c5518291152e001c53e83fb1421087e0c88a11000e464c10ed0910f51084e1098aa90c16122470c88a50fda08a407d8291154642ec3ba8b031f7108563ba8aa284272aa433586fd11424a2c3ef8191143a001c8c99091145a26cc0aa86a90e3507fe1ac8c408337066c54041f58566158489b886928c107c61b794de802f005c00341eba256001a0ecc69d14360d6456e41d3a326169a0ddc007005e2bea0d8cadf06ae2b3a0d4c2e708de) (q (ReplayFast.packedGroup 6 0x6d2012c0210b8e005a010c0250c061824313886b0fbe05549088869113a11a4101803900ee008400280090076121c1b6910b103e1be416e8645013d00ee55c83250139009601080770072006c004803b00b605b402b83250049015e02b805b965a0c940288b6c8073008409680390c16081400483190c0611a40bf862702c6057c434886b00b6065203bc02100120c64096860900ee080c30184690c4e21a443587df02aa51d40b1815f00b6484444e8117013f033c002809f0b261e1437c811b0aaa473426e405ba26e016a03bc021007201da01dc00500360024555803b064a2ad203bc009022e006c59c4039804200e400d812a8073001400d9585156d009600d80fd1665008601080250c1200e4301862710d61f7c90886090c06189c434889d143a2c1ca898d5105222b7a01cc021004a006c55b8a2d16e205b4111944b0a3e229439e88272b562f0c5bf40258012187c0038017004a180c69e886b0fbe05540678077007245da03bc017004a34f4434889d1aa221cc4189617196d00e62dc9478804b005c00d82a716e1008601280210072180c00484950c12189c434886b113a1f7c9088155143a033c0698adf052206a43c28287087d00e600d8021004a002401c80bd044601dc2f9800880ef2d5c5168b392bca01da05ec01b156e28b433f801b2b0a2ce493580088073002424a82910072082405e8129107d02f6237862d22cd0086010802480730024173801b145a2ce4b0e88690c562fdc3d282d716fd0096004860901920094301862710d61f7c908803909021f9c4cb910b07d610043a486f9051e2b3a01cc6030c12189c43587df24222c42012c0c90036002401c80bd004a0d943108b87137a20bc4138bc316fe49ac1f28b3911aa0f1a064c0171b96032400b8d3d10d2227400494b1229e2f4a064c0171b9602f600d8b7a8073006c8488025144d009e104849505ce11bc8bb845f01ea038c1bc8103062200a2012c48108c2006c0048997004a442c3a483eb08061b0437c828e804300246ee80068037008400480c9003500860138021007202f406b835b195d035e8958021007202f46204027803652d40108039017a328200dc0d7004200e405e8009004e091406c80e71736006c1ac8bb680370024013801b004200e405e80e702da2ed40138009048a2e6c06c82b506aa2e32073c027004200e405e8207076a56146554027804200e405e8027225607fc06cc039004202f45414027804200e405e820701b232bc5df8561004e1dd465540d9804200e405e820714f6078451a40218042002406c80c981da047c8e681068043081c3ba8021007226f441788270012126c20180d90c3e1e5c07380ed019247345f28be10eca2f6a073c0ed019a013cb2f94df20920adca41842a81b3081c3ba80ff0041032601084610072100c004860b08fe5524b29882901f6571c06480ed02920cf403880811bce11042c2401b8036088a064c0390042235410940218012036400d80c9296a088c02880c901ce008400480d9048a03cc15a8ba706aa2e5a073c0c90072036400495850f6e006e1038709003500860648009296a00848c58a42804300e406494b501b2561401040d9819200e4103819f019200e410380d901ce33240b681c681cf081c3ba80090072032407980d9296a088cac28be481b3081c3ba8039019203642b0862b10da1eb4434889d296a088c205874f0f0a1c5c3be40d9819252d400480d9076203cc37340d9a2560324a5a8039040e1dd411183f101b229045188a37296a0ad41ab8a2e81b3561401c40c980120364935803901b2081c07380c881b303640968207086e036401c80090b9233742b080270c562f4c434889d0f0a1be4ad240d981b2081c3ba8cd681b300e41f88cb701b2013c54a40d981ce00e601c812d040e10dc177811901b207ac01c835915bd036608c81eb007204b40048b1115be036411183b1158657941aa8ace81b307ac06c8009092a00e43a781210aba2c5c9358709158622c493e818d0cb6062407d801902de0e6a090c1eb08e2171c3a7803f0c560cd44368ac30f5a1cfc15a800307d62f7456783d523de1df208cc009012603660f58039025a03640908119024e064c14881d8824f0d945824121a25606ec01c81eb01b204b4103800902422c148c58ac1277e10da090c1eb01b200e42b0912b025a081c56f8b0708ce0db421b80d903d62c1c24380390c122c442388009092200fc10381830d0e1d546a88bf70c5218ac56188a1162e17bc2e187a703d206e400182dd0bf21ce206cc1eb007204b406c912b03b1046601f836515f103660f580d9164503ce238838681b307ac8958b110c3e1e4423895670361035e8c58008812f1074ac7409388ee081c090870905ce125411a916f050e00dc06b830e807300e4002803f15f652d404b800500ab03f458e403983d62872010c0090e12081c551801b8c3242ec0938118802f001c00282908013006c00b800904121c141da82228037008400d80930011008601c8009041200843ba814715d1008601c859315de00e415780088037005c004861d0412134c90080f2802f002401c82090c12008400d8aa500aa1dd400b8291190a2d741218c30802f002400b8021012700e409a892516c10156004801b154a008409b80168037008400b8039001204d410487750036) (ReplayFast.packedGroup 6 0x50e491d8443088e112423783e107c609f419784ff019a08d4054875f02a604140bd809f080e403c7e3824b043d05ee0f7835702f5041627f8727029a052c02081b309be0412054c22b01521c2c0a242358296072c0ac8c6c845f1254a42422d86524d62114c01306c2075201dc0250076004c1ac816e843f05845ab419d954a462c0ce81808403064c200816483f701cc29493a883d31d7400d912283c7102c92341e190b623f20efc4810d59076e0ef85eb01ed04de09b836106ae05b20c0c18102da0d3c0ee41c783b60d140f741a5869e07620cfc79110e906061a2835b025105e61a5834502bd041e0bc8aa50e1e041a0bcc179231604620bccaa5069e065a0b8c5df0c6100560a1801482d758fc9d49222826b185493682492cce031c31f86488257082410f411d811a0f7406ac459088e020c371830f1acd0346237925280b705ac0bb4005802600140fd83f9005e07a2002c01302d600140958405005e064a002c01307d6047402d8005004a10141ac8195069a035413e849501a23a2c0d1411d802600bc207813507d6552c0cf821703c204741a08170823b11cc14540d1892a09f40d296252b1e1ccc1bd811d296e078c068416b8822102c0c1816b005e071a0b5c41101e104de0aa815f06b604da0b4c75d0f2a006c80540a58f3602920adc2e7023620fc19984950859052635283af029904263ca8730814b1b54100907c806b177401a405380a605241e8964d291e029405881090c8609a4385857301320df40ad80b10c96190c3688185259e225c0a9410981de042429685448213014ca47870b0162029404c814901de18fc134854302d615b40b481090e8e16320b4c4432845056e0f3815a829303bc0a594672c9a046c0a486370b7236dc10e414980a605e40b4870b03020522112c4810d69001600284b2843b001437a421b800a132a10cc0050711085600282a8842700141294201800a0e920ffc005178d07ee0028cb483f3001478a41f5800a46120f7c00515b507ae00289f883d3001454441e1800a29ca0eec0051865076e0028aea83b3001464541d5800a33ba0e9c0051709071e0028a90837b00142b341bb800a32ea0dcc005198d06de0028cde836b001466941b1800a33aa0d5c00517ad068e0028bba834300145e7419f800a28fa0ccc0051619065e0028ccc832b001461e4193800a2bda0c5c0051951060e0028c9c82ff001458c417b800a2c7a0bbc005164105ce0028b1482e30014531416f800a31720b6c005189505960028acc82c70014603415f800a2fba0aac0051829054e0028c2882a300145bb4147800a2d9209bc005184d04d60028a528263001460e412b800a2862094c00518ed049e0028be282430014673411f800a2a6208cc00518fd040e0028c5281e7214c04940f1800a336c07980f10bb2335a078c103000a336c0788bd3020f1e4c5ff410381e21c145e940f181e2561458840f3800a475466d40f1800a51ac66d40638f021e0c03140ed86960d1c54940e98cf60e82026c04d1ee9039e002833a81c302f400940d98d3e05ca06bc0050682322a064c0b30da902f6a35809f000a372c675409f800a32b204ec0b1291d024e00b8223012602740f381f303da10f410d94ed1c02110c93094d9058216f204ec017044605dc2ee947303ee086407080f08127005c111817729da177428e81f903560f6a03ec07d00ff00147c9407d800a2a44531834114e5016e0028a7f080a2a4202ac0050e9900fe3948632807300148464027800a4c8a00bcec728d6009c01c8017231653440028c93177606643078753193a32d43764039800a009c7898c9d000a009c53f939f002e024ca688005004e370c53f4027a9a200146e58cda802f51ac00b80271d8e0352013d4d1002e009a017c0050789009e7638005193a00141a68a7e804b00146e14021800a2a9a00bcdcb28d6534400b401b800a330200bc00518ee2a448c9956a8027001466d4009800a2a7a003c11b257a096c07487cc800b00248c58005007e0024a618017000e180c009801b0f0e0a9c5e0401b800a00bc01f80092986187c99f818a8027001401f8323002d001e00d8007167200140178009007e005c00d93bf0de63bbc0c58b70800f006c59c8005005e00fc00494c30036187c00b93bf0f2e48d45b84005800e004c5528005002600940038021194211940ed401380422efc00980250c0600145628021195500160108007000a2bea009c0fd000f182400980070042006c01c8afb0baa1f02009c01b0042004c02a80090ef60a440038afb158a05b43798bbf192e3bbc0134013800e01540108609004a01f4009805b00fe00840048c392a26545424e926b0b921f740bd8bb680ff04c41ac81bd1735016e579805786b22b4a009c02500ae001e00380170026016c003807d80aa1bcc004861f00ef1e54af1405580420024012860300aa18246578a830ac2090c6208d0523162efa02dc46f1fee014202bc02102e222ec53d4055804200e46578365194100e60108a82804b008400d8b688043015c01280210baa001401c8b170b8a015201cc00500aa180c002807f158609ec01c91cc8077061437987090b3e196a012c021004a00ec30485d50b8e0a441118a1d07ca01f201dc01b0b8e088c2ea803a80af006c01080250a0a175400d803b8ba20f9455940398fba)))) (q (q (ReplayFast.packedGroup 6 0x1e3c00841038446041c67040ff8f2203cca3780ea81e704843c7946328de03cc0038ce30e9e000c44a8bdb06d60632079d46f28c61e3c20f82230e9e000c018805f17b62a74674818d1db203ec641939b22ce45c40b3405f80be03cc9d28207094903ce02f82e5296a081c0d5821301e604446e08775036d03ce02f94b5023e03fc0ea82e503563b6408c95e501e503fe02f80ff00be52d408f810502320d0c9c28102820b017c17281ab020a46ac088410580be041417295e50355041602f94d100be52d408f813102e60214060802f042644ac0ae8f330496040a079c11f06c604c202fc03d00be2f2c079810519965614a798b08820b03ccb2f844903e1017e02f80f3807a065c0168157179603cc5849585033503fea688172813b308436a8105018202147a0403d807a315c04e8359153900f601e816b022633a465380ff17b604345bf834d19061464088816526aa3082086c11319d204341228c82821b0d340b540ff807a329c0898ce902d612c41a68c82807b048401e80ff17b6518c08640ff82d60d3464186b10222587c1af8c20807b03fc230809d02422f6c01e8b1681ff027407f802d02a204820b5c09d153900f6240864d10522274201861111aa355c01e822082cf55b42a2816b2735054630b82092349044e04e83651539027604e92790241027604e80eb0226338c5ed8b1713ca013c5bf4113813a338cac28b16813b048404e946f02a203aca318b932c7253c421085e500290276090927902a203ac0b38c1b013a044c628834118f9059e0a88611090252046e5874f114a06343f680fb044e58e40c48c032d8207420b2c40f022200b4196820716fe0594449882902ca467c0884165822200b4173867117b50546671874f0c1a103c1af81df22964554a1d8a9c828f051c20684070305051e0aa840302c504f6306874f0822077a088c1bb24f203aa086c61702e203ae3ae80030e9e51c2071c7951d4103460299505015900de14382e7091e11bc06881a901c600da072c5dd0ad2069c341858c815b0084034c0110e1e0862004d4390011012e1d9870f063213d414986cb04fa3dfc7b9869304ea450443b86af27563dc46bc8f76804f009c0c18465028d009e230846902a10046013812d03aa00440258215013d012e009804b024e08246e583b50361012e35881b8802306e40258127090a00440b281770852009c3a886110f1222943f680691e3a0762034c4912b96360c04f948d03a5012e00881d502ca05dc0dc8d7505ca124c03494470362074c8b1816f0ea61834101809f0d5635443ae848707e60b7c45181d9103606ca008c027005e0754013806701ca03ac17380d103aa009c03380e501d60bc423782e702f6054c2488011009609a431f87091f7d004624891c122ee184c056813d2bce00442fa40eb82a60d240ec40e582a602861aa816e80cf054c1af8012804f019c3ca8067004205940bb81d5004e028425380a1002606e421380e503a60fe408681b10ea643a2072c42701ca032a050c01303b2014c1a0816e804f019c01081b902ca05dc05081b1004e58ec0e980eb0025043692680eb8a32049a013c013004e06e408881270c22081404f836d0026118423d8751294a209445088a3102a206c1e0831b03b203ac0b792191cbd0286033801302ca05dc2c980bc80cf00840dc816502ee05f404f806703620fcc1b6924911b206245f4812680cf05940bb8067114606e43a88d751aae049a033c16502ee06e4010817d013e014c0b7810d0852054c6ba812703d6205c40d94d103a602843a0836d07e6092c233838d090a08143088751104a0f041e182e105c6019c0b3410d9aea049c242820502fa027c1f9836d00a605bc23386110ea21e2441288a305ba0b7c40d81d907820f0c248826d03120ccc086803482fb014c0b794c322c655140ec8479024e18443a88789114a1fb40be81b1090608e419f815282fb551409391630896109423680531e3203ecb1c814b02fa503a0d9c20306da1aac1e082dd05ee09b4a7e908083271e74073416582ca045e08b81270372004c1fb879d036218343aa960f0872077a0b2c1170372049c5528215013e0fc40b2417b82de033c0fa831282cb1e740d8415b96de0b4a08bd1ab037102e613e841d092a030c4ae8445290e1e42054d1d50bc649e495e80a900e635f49d488448153046c91140318c862532003c031000e046c30a92bd23aa4d1c2a9403f807e102c2048164807f058c2098192806300c40a9841d04fa001c3a4849112ba4b9c222818914e2093407d88ed024d00c62488031088a11bc0b7835729d60752018c293296a074ca1c809f000e12447fb84a3095205dc1ea83d7079a05845f381270062079401f833124ce476485e403f9e9619ec173803f258d00c624884a90526027c234874923e21a844a995ed02de0bf43888210800f001c01880a9083a50e405c816f08de0b9c117823b02b502e60ea835702a500c600380a9083e05dca1c809f07d600c408b81d3024e0584246924702f500c600380a9083e05dc20e81532872027c23882e501722f74093816f049600c40bdc4b5036100c624683eb03221d3c0188fff05420f4c84c415b8c5a056a082c6b929a5001e054841f083a046c00391d524464af40fd939a817f12dc05f40ab82764a3a054c0ab018608b411784951b06) (q (ReplayFast.packedGroup 6 0xe40bb802f004e10d4021802b001a0a4c05280871e5a0b241679421008e3f0c7e88f6b1f92199caaa94328087010c0248f7a804f00e40bb80a5025a00147e380270092010c0264027807200bc096803d000a05dc0528fc702ae009c9378fe500be130c1118191027a068202fc12d010e2b5a01ec039005e04b40028013085e1e740814017895e04b41208017008a02140a982b5095e0b940968241002e07fc0e081411fd100d601e809100be020404980cd0069024e01e80910142017c04080b1013206b4158844d012600d602f81ad0069028602f808108a60de4385809381ba5252048c48f007a017c2518449034d020600295ce807b177404081ad005a15a41ec861903ee0244106857d007902060d681fd083e1e5202fc4210125013e07a916c807712b402f4025816e048a009c04f0222004c012802100760284027403b8076013c38781f4809f004c040403b802600841a1802501720762012c03b0026008401280b32bf201fa01dc01300760082009d521154a036c02781d30362279400940db954a013c06d805b03a60664389817e81af035c0b740db81b603820a3c0f5254504de2308012814b02940e94135826e0752094c129209904ce2d5931882533cf40bd9056821b3ce40c1904a81eb19e433a854080cb083c5c1875b021e0192077cf3903523d02075c1ab20a1039624a8d7d0f42497206ac18f1e79031e0948f3c807b415483b803d1e8d01be03780c720a205c482d40c7835205f482540bf817e01dc0b7812701ae085c1a9815280ef02cc03b40bfac6e0852059d6370042009437980c7250501de0e980b3024e01dc010805301de052c07d80ad813e05dc3088403015901de01286f3069a01dc0ec40b3842a03bc9a481d9069e59340ea40ada14a224a054c12713ce06c2052c161021902760ec817728f606c204bc61d0e1901d607e86e90ee901be82b904d02e6418a022c17724ea01bc30a926d005a0114105808309b21b8c0a6922300e60e3a022c0a90c2a1804022856d09b101be111878f00de2c8c3a78075031a03ec9df8a1d160e3b64577809706c62b3a03ad651158501be591806f013a067403a81c1000e071a04ec06f01030864010407588de067407781c1029e25748e680be80df01bc30a84b880df185403781c109261c32037c61500de01d4257926d0102475430a809d0a8a150c371808324190276a1c848f016611bc4ae84a30daa0f2c04e920d242a035204ec54101d60c146dc845e8103123c93a861523aa08246c981af231604cc636920d013a150c07a8317026901be03a806f010204746368159038606fc2479243026614bc0208542810301bc05d94211b5d01d65528081005a01d4052817480eb05340a780750396029630a820b2c4502062578aa5038250e40a3815a80cb537c032808081431c3c0088153006e028204ac2b902821c840b5809527be06f201dd18b03f204b45f580a50de63bbc01d8151044500ee0fc8617025a2fac05285930de608243954039807600e4387801100260d34072403b825a00ec056413b82de0d0c1aa81d9024e57940a94017802e088a094d06303764132076cf37028240ea052c12d0b62029201cc03903aa0d440944001a81600040e840d18cca21048c181da816712dcb1f84d0808b475493a8c6d0f1e011404e40ab80b64122053c1651551024e04981f323a9029605280a7149a03b453640a7814e0d445fa40a5982e029c5544093814a107c00980a50836107c05580b301260fac0f3802701a1039601d81d881a3130c11282228157029420d80ab03da0392055c0a5083e02ac111841b012607cc0cb80d102aa059c3a7906d000600c60188a6881a3009c1f582248157054c052841f083607cc0f680d10f2a059c83e80ab22750346052841b025a107c05e815c814b01a401080a503da07cc2c6856d039902960a980a501a2109485e8069004204ec9d680b3015647c2052c0690042014c0348021026202cc25380a48263054c098816d067e04a20eec4f50d7d06f627a81bc83b713d425f409589ea02520e8c4f509b500f6289803c8377145401e4089811200f20dbc5d7007906ce2af803c8357143c01e41a98a1a00f20cbc5cb0079063e284803c8307140c01e417d8a0200f20bdc4fd007905ce27d803c82e313dc01e416b8a3600f20b3c6bd0079059635c803c81db0d24076415f82861dc2074c6a501d105760788a94825704ac119415b8bc64c14ade415780321cda0a3c4b724dd04c610d81dd068e057a090c22902a503de0b08485031e03dc2f5823681ef102c0ad80f70ece0a62043c0870079029e1af8363069231e2014c0a7013600a205fc06f017d047e29882cd0da9046604c92388227014c010403788de123c089812712ba054c1a481d9006e3a2a089c6f3022308243ce8658821b00bc04f41078e9e2a8a081c01b0d01022e045803c81ff051c100819881e706546e5816c81d714e42b8803c80bf16942f885a2807b00f402f8cd0813b15d42a0405f824203fc330812101fe185c31885c31a02040cb28818901e6017c5bf8b17013a329c205874f03b50276079812101fe34046748107013a185c318820908da108c075802d06e615da04eca9d19d2027458b410582c2078a07fcbdb024203cc58b958524f2338a079c12101e65114079939701d503ce07980ff0e1e) (ReplayFast.packedGroup 6 0x6003800900020b1400f400780120004162800b004d0006009879100121a940098fb701d2003432780090d4a002c006801301d246bc7db801103aa05e4000802308da5144a1f400180020084218800703b1004600981d5098e00fc872871f21c500360058013001a004407f879b2091004600680090d4a004c367857f02690036008800d0026002435280e91f6e3aac09a401180260872006c4350017002435280130016003c006827d0e05003e07a86cc801b00bc00580090d4a003420f800f0d8e048a007c00b00020084006841f09f21cb42f38014801b004c0ea800f0301002e004863b00261a9400580f50d9a000401082c5001a4af48cc400d80f60092005c0010042002431d81488013003400580090032004c36a801f023e14cc25593dd0b2100260098019001619ec008800923f256e410e400b8016006c0048013091e21ea00dc01300220154004801108de004c0008021033e11344704019801a000401080b501620b3c07a80130d9a1a7c3c8801b0066076401c80c300b50026006800900320b3c00dc0130f22030c0084019803600f4015400980261e4400c8009006700340098001004203d416780b50d9a013c06c40098012004c09a402f8026000401080b10191006601a800980260022006c00d0032004c0ea816f068a076200cc001291e0082006c02f00320004010803700660b2c0068d292945003600981d5000200840b7800d06b603c2006c00d0002049c019802f00424cac0038429013e06e40bb80f703a6173401ec0130f2100de0a98675002600dc40686f70dbe537401e4037802600dcb0c8010806f0b9c00083a9004100be0008021005e00cc16881e5003e00dc020830b061209640a280110a8e0de448c4041802655e4ad786df007b141c0084037803e00bc262801300021e5c010803703b200e4029805a8073439c18f90ca806f007c01ac01303020752019c01902a500be009801f0f3600ae00981d521061c7c835402780261e6c055401f802653a200dc0132b51006600987910065004e0008021002603f40734013801650e400f8001013e0034093800b004252d40e980130dc6020c00381d9091605dc08287750361004e00681270032074c00d84690002008400580070026007c02281610a8a033c10887dd226e027200fc00b091e00040108007083e04642518443003e043c0c28100803f58e40a5822b0561004e009807480370004005802100361b9400681a3000200842a280fd0eb2062cac28044803700040058021000e07640098195067e058a00cc001001652d40104013801e004c0068019034206643ca9585267e38a43b081b4803350e4000800b00c20082009c49b001500460088019002500460088019800203f4010401180021e5401080530392006c3ae8011223e00640588f67012a448407086c90d865aec04783828033000401084a70261004600080210f2a014c0ea801b0eba447c00c872101ea4482005c00d000200840788127004e027c09b800b002206e4334817700a600aa005c001004203c4017800b003e014c01a80cb01ad00d6000802100b200d200fc001004200bc013809f001a049c0788177003e1e541ce86b303b1007e0008027013e00840788403026e0034054400b8002008401380f103a6007c0008021017a002c01a402f8002008407881d5005e01dc015402f83aa000401080f1069e076408d845100570d6c0b7402780020034093802101e2009c01581d50242085c0d2402b800200840158177001a03c40138127017e561402e81b08057009c000802101e2042c05f402780020084078800d024e06e4013851903a5009e08b885302ed007e0008177013e00340938481004202b4a7b81ce8033006c3ae81d50e321c7c0f491712101004e00681ff038205a2007c001022500360098192800300040098068800308640008069006e04ea000c027003e0034000800f00820ada000c219025a00e400f8067005e00042178027005600341678109003200f43928fad0a7a01f201ec21900ce000401382cf0f2a1cba015c6850e12493c2228506803308640338001007200bc217800d003e03ec8e780df2b1601fa006c02b00ce009c00082c3007200bc21781770432006400680a300da1a142fd85e920520c740ec402b8482007a002c6190a990006096800501c6007c01c8177000206dc81e85e90b26066a000c0670526009c096803902ee001410c870f0d9640fc01582230b9e40f4294852f207240dc34880d10cca07748b980008057086403386cb025a00bc00285db0dae1dac26185b524c214d2013c12d007200bc0028027086a03b2013c03902ee009c04387951e8d009e795812d007200bc10c86cb1ef6009c45681090431009e16d82d5085e0f3c13e828307a604aa00fc0491e56012401c802f005608640bb803d025a029401384350086061c00f842f2c5e1c24afe83e8809300e4017802b043205dc01e812d014a009c21a8043030e007c9378157085e074c97c80492c5e130c38495fd044603e407980d30095012610c803902ee00f409680a5004e00bc21a802b0086055c97c91cf05ae4512021c12d0086021c79696491f2204e47e64043825a1b2c7e681411e5a028c09f81391ed63e440af92510de64d42015c039005e009c21a8177014a010c01580af1f9a0504796402b825a))) (q (ReplayFast.packedGroup 6 0x15a404b4001801250e40048001083a01fa000c001002207140058031008a00ac205804c80030004009800900d2003ca1c802680030014000400f800e0062000c00f0082173c0048013004e004400b854b172e00bc0008f3e802f072400b804b002200da00bc00f0012004c013848f0082173c0088207002e11c40128bdd09462e5c00090930d4e346400f803a802701a40094019836e010c0088f3e802700b4010801b002301a40e48013003a009c0e48013003a004403f8009083a006497381c900fe01c41638035008e01ba013c327001e01f2012c2b500a20192009c1c900d2004a004c0250011003e0198069008a05940069063001e009a019c03300ba014a019c0052b0a0102002c1c907ca06dc0218007000a3cfa014c165008a418a00ac00f00cd004e00a803f002500560198125002a0122009c0130a850086010807a802300a401c400f8022003a00ec02900ed0066014801c802f005c00c405380222c8a027c01106e901360768018809700a48a2404980525922022c1b30031010e0438018800b00a400240418052088a01fc02904ed00f6008804e8077576400c40379ef6006201ac029017500be042801880570044657402580221e4a00cc00d001600440108029005a2aa4013800f003200949064019800e006400d4027802200d4022402582ca385200fc2c5007d006e008803c8033008c0304013805201cca1040118042007c0098011004e021c01b40118036004402e8b108027004400d805d162200840148011003600940178019004e001c11180130e9e56140018041165d009601080110036007c017803b02c2328400c8027000e00ac012403b8052008400d801f002201740218019004e001c2e180870446004c796874f00763f2c02680608087008400f8019004e001c2c18025810e0092020c367111a010a017c0210032001c285402b80420dcc03f8419004e006400380130ed21104017804280230084013802b0032001c00840378042009c00c8007005a00940108575009100ae01480210032001c111802b003e017401b80412256372c02b40419b962ac201bc021004e0064003801300ba010c020802b003e01fc20c8ec706e603941a68aae80570084013802b0052007c11180130082065c00680430012119403f805d0022089401b83eb069a062400e8b4115dd00460108013008600b400f8087004a004402f40258026010c02e80610049010e0108e090f5d0106014802b0dcd006e010801a806f0784a54401f80520084021807f151a00dc0ae80190b86007c52184972a42471c11181892952228c013917d002623f200fc02900ba010450e401b803e006a021c029076600ac0358222808356140158222805301a4014403f9e064f42014c07f007e00b402080430051010601f802d001a012c010820d021e014c2ab403f8096053403c814f005a010401f81ca8097015401a804b00dd0156025806f0096002439485490012016c025805480b7050cb36404b804200b4025805b00ea180202dc5750019012e00680070096016c0a6403b97a6064401d8908808b01bc022802d0aea18047048e1502fa3832009c0630026135c02e80210aa601b4b248015808e0052031c4d700ce135c02c401389ae018c009805880c7020c040806302f64132031c08300263454006800101ea1b0c031804500121ca426040838102004c0c181711e710206006800101ea1b0c031804509ae483403ac0750081004e00680010136004a03fc00100190106105808d0396047201ac041006900f602a800f007901f63a783ba80f708242be406580ca088a03bc007000901d608a803280d30084013405d8046003202cc05d00b1015602a812880cf00240a3803480bb01740c1816b20b500f6063803d01dd016682b80d520c5005600a805880c301cc0258059a842150a026c047046100760608073276a35f400e4031809a3cf2017c3731afa1e84a6d400180b2008c003800b005e00040018107010e02243a78aca800300bc0008023001601640608007006200f6063816b01d500be005802300b203040008f39005e1b547a081a9018d00be011800b00b20304000802599fa3ce4011800700163cf402a81a91e82099c017813309a500060058009005a15d401180590182001c1118061003e0094024803d19fa000201ec03d0dc2282c5038a1308ca103c112403d8116021c01e406180b2008c005806100ce029c04380890d2e2c8a033c575001600b436a8e1500010186004802500b2002c01680230182017e67e920c80bb3d040be8f3a80b3011402c8553001600b402dc4d90087082c0214059801600b4011805909b2082c01f4059829a052c03984cc80ab04340b881ab1e75014e03993e7275101367e681d72075012e03980128093081c3004045804a0022021c56d0001003e351800e80831a7c007403f8ada49fa01eca2113ca293201cc4b723d100066368000806f1b74000403584920002019d223000100be9cd8000805749e40004027a4da0002012c62f0001008e2f2800080431854000401f8f1e000200dc6350001006631880008027000401691d50026150c00a814327524e6a00ac0010a86050c9114013800218540089223025e4832008c0010c2a01cc062920c801b4754000400b8bc60002004d2750001001e2ec80018002004c0ea87910d29) (q (ReplayFast.packedGroup 1 0x340058009000e1e7c1048011005a003c93f8059000a010c00080110006013c0228f3c800700f40014007801a001c0008026801f002424980010392) (ReplayFast.packedGroup 0 0x1a40068001002a008c01480528003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39523 : (runProg 6 (evenMask 217) (s39523,get4 s39523 0) p39523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h80 h88 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s39523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7323,(R u1 Z3 1)⟩,⟨Z618,(R (R Z4714 u62 62) u126 126),Z618,Z618⟩,⟨Z1424,Z5341,Z1424,Z1424⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R Z6306 u16 16) u80 80),(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩⟩,⟨⟨Z141,Z3813,(R (R Z7481 u16 16) u80 80),Z141⟩,⟨Z969,Z4834,Z969,Z969⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5547,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2555 113),Z6494,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z317,Z4124,(R Z7753 u64 64),Z317⟩,⟨Z1127,Z4996,Z1127,Z1127⟩,⟨Z1824,Z5974,Z1824,Z1824⟩,⟨(R u103 Z2816 103),Z6640,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u106 Z503 106),Z4354,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨(R u106 Z2176 106),Z6134,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R (R Z7409 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z724,Z4752,Z724,Z724⟩,⟨Z1447,(R (R Z5380 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2446,(R (R Z6338 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z176,Z3882,Z7516,Z176⟩,⟨(R u24 Z996 24),Z4890,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1645,(R (R Z5606 u62 62) u126 126),Z1645,Z1645⟩,⟨(R u113 Z2603 113),(R Z6532 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4182 u62 62) u126 126),(R Z7842 u64 64),(R u103 Z342 103)⟩,⟨(R u24 Z1158 24),(R (R Z5049 u62 62) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1846,Z6014,Z1846,Z1846⟩,⟨(R u24 Z2859 24),(R Z6708 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z542,(R (R Z4415 u62 62) u126 126),Z542,Z542⟩,⟨Z1349,Z5212,Z1349,Z1349⟩,⟨Z2212,Z6170,Z2212,Z2212⟩,⟨Z3319,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R (R Z7439 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4780,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1484 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z192,Z4033,Z7552,Z192⟩,⟨Z1019,Z4933,Z1019,Z1019⟩,⟨(R (R Z1734 u38 38) u42 42),Z5693,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2660,(R Z6568 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u24 Z372 24),Z4232,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1203 24),Z5082,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z6050,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R u60 Z2961 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z561,Z4498,Z561,Z561⟩,⟨Z1382,Z5247,Z1382,Z1382⟩,⟨Z2241,Z6212,Z2241,Z2241⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z99 1)⟩,⟨Z927,Z4803,Z927,Z927⟩,⟨(R u29 Z1501 29),Z5510,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4074,(R Z7710 u104 104),(R u102 Z282 102)⟩,⟨(R u29 Z1050 29),Z4966,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1796 103),Z5775,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2731 u101 101),(R Z6602 u104 104),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z471,Z4300,Z471,Z471⟩,⟨(R u24 Z1219 24),(R (R Z5113 u62 62) u126 126),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2050,Z6088,Z2050,Z2050⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6856 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4568,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1408,(R (R Z5301 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2277,Z6260,Z2277,Z2277⟩,⟨Z3454,Z7241,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7383,(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4734,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1428 60),Z5348,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6314 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z160,Z3823,(R (R (R Z7487 u16 16) u64 64) u80 80),Z160⟩,⟨Z983,Z4844,Z983,Z983⟩,⟨(R u29 Z1567 29),Z5577,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2574,(R Z6504 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R Z325 u39 39),Z4136,(R (R Z7775 u64 64) u104 104),(R Z325 u39 39)⟩,⟨Z1139,Z5002,Z1139,Z1139⟩,⟨Z1828,Z5986,Z1828,Z1828⟩,⟨(R u103 Z2823 103),Z6658,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨Z1323,Z5193,Z1323,Z1323⟩,⟨(R (R u106 Z2183 106) u110 110),Z6142,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6951 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R (R Z7416 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),Z4758,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1456,(R (R Z5410 u62 62) u126 126),Z1456,Z1456⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3976,Z7528,Z180⟩,⟨(R u24 Z1000 24),(R (R Z4899 u62 62) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5638,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R Z6540 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4194,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1187,Z5059,Z1187,Z1187⟩,⟨Z1853,Z6022,Z1853,Z1853⟩,⟨Z2877,Z6725,Z2877,Z2877⟩⟩,⟨⟨Z546,Z4446,Z546,Z546⟩,⟨Z1355,Z5223,Z1355,Z1355⟩,⟨Z2217,Z6180,Z2217,Z2217⟩,⟨Z3327,(R (R Z7079 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z883,Z4786,Z883,Z883⟩,⟨(R u93 Z1488 93),Z5458,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),Z6388,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4043 u62 62) u126 126),Z7586,(R u65 Z221 65)⟩,⟨Z1029,Z4942,Z1029,Z1029⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5703 u62 62) u126 126),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2667,Z6576,Z2667,Z2667⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4246 u62 62) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1207 24),Z5088,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6062,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z2999,Z6799,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4515,Z565,Z565⟩,⟨Z1388,(R (R Z5256 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2249,Z6224,Z2249,Z2249⟩,⟨Z3385,(R (R Z7192 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z933,Z4813,Z933,Z933⟩,⟨(R u29 Z1506 29),Z5522,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6424,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4082,(R Z7732 u64 64),(R u102 Z286 102)⟩,⟨(R u93 Z1076 93),Z4973,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R (R Z5784 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u102 Z2763 102),(R Z6612 u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z488,Z4314,Z488,Z488⟩,⟨(R u24 Z1226 24),(R (R Z5125 u62 62) u126 126),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6096,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3056 60),(R (R Z6886 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z600,(R (R Z4582 u62 62) u126 126),Z600,Z600⟩,⟨Z1412,Z5314,Z1412,Z1412⟩,⟨(R Z2293 u124 124),Z6270,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3462,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R (R Z7401 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z692 u16 16),Z4738,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1432 60),(R (R Z5361 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6322 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z164,Z3854,Z7492,Z164⟩,⟨Z988,Z4854,Z988,Z988⟩,⟨(R u93 Z1581 93),Z5588,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z6512,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z4150,(R Z7797 u104 104),Z331⟩,⟨(R Z1144 u88 88),(R (R Z5010 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1832,Z5994,Z1832,Z1832⟩,⟨Z2841,Z6676,Z2841,Z2841⟩⟩,⟨⟨Z519,Z4378,Z519,Z519⟩,⟨Z1330,Z5197,Z1330,Z1330⟩,⟨(R (R u106 Z2188 106) u110 110),Z6152,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7038 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R (R Z7420 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4769,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1463 u124 124),Z5425,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6358,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z184,Z3991,Z7534,Z184⟩,⟨Z1004,Z4908,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5653,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z6548,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4210,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1194,Z5063,Z1194,Z1194⟩,⟨Z1860,Z6030,Z1860,Z1860⟩,⟨(R (R Z2892 u88 88) u104 104),Z6770,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z551,(R (R Z4463 u62 62) u126 126),Z551,Z551⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨Z2225,Z6192,Z2225,Z2225⟩,⟨Z3339,Z7084,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R (R Z7447 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z906,Z4793,Z906,Z906⟩,⟨(R u93 Z1492 93),Z5467,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z6396,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z4055,Z7612,Z255⟩,⟨(R Z1036 u88 88),Z4952,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1754,(R (R Z5715 u62 62) u126 126),Z1754,Z1754⟩,⟨Z2677,Z6586,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z408 1),Z4254,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1211 24),Z5092,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z6070 u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6832,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z573,Z4535,Z573,Z573⟩,⟨Z1392,Z5264,Z1392,Z1392⟩,⟨(R u60 Z2259 60),Z6238,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3417,(R (R Z7196 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R (R Z7470 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z945,Z4820,Z945,Z945⟩,⟨(R u93 Z1529 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z4100,(R Z7740 u64 64),Z290⟩,⟨Z1095,Z4979,Z1095,Z1095⟩,⟨Z1811,Z5954,Z1811,Z1811⟩,⟨Z2773,(R Z6620 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u106 Z495 106),Z4321,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1278,(R (R Z5136 u62 62) u126 126),Z1278,Z1278⟩,⟨(R u109 Z2122 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3066 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z607,Z4680,Z607,Z607⟩,⟨Z1416,(R (R Z5325 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u45 Z2302 45),Z6280,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3488,Z7307,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R (R Z7405 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4746,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1441,(R (R Z5371 u62 62) u126 126),Z1441,Z1441⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6330 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z172,Z3868,Z7499,Z172⟩,⟨Z992,Z4863,Z992,Z992⟩,⟨(R u93 Z1593 93),Z5598,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),Z6522,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4168,(R (R Z7802 u64 64) u104 104),(R u103 Z335 103)⟩,⟨Z1148,Z5042,Z1148,Z1148⟩,⟨Z1836,Z6004,Z1836,Z1836⟩,⟨(R u24 Z2850 24),Z6694,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z531,Z4402,Z531,Z531⟩,⟨Z1345,Z5208,Z1345,Z1345⟩,⟨Z2199,Z6160,Z2199,Z2199⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7068 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R (R Z7435 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4773,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1469 29),Z5432,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2491 49),Z6366,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z188,Z4007,Z7546,Z188⟩,⟨(R u24 Z1008 24),Z4925,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5666,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2645 60),Z6558,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u24 Z363 24),Z4215,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1198 u88 88),(R (R Z5071 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z6042 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z557,Z4474,Z557,Z557⟩,⟨Z1369,Z5241,Z1369,Z1369⟩,⟨Z2237,(R Z6202 u104 104),Z2237,Z2237⟩,⟨Z3353,Z7089,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R (R Z7454 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z921,Z4799,Z921,Z921⟩,⟨(R u93 Z1496 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z6408,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z275,Z4066,Z7690,Z275⟩,⟨(R Z1040 u88 88),Z4960,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1787 u39 39),Z5743,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2682 49),Z6594,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1215 24),Z5102,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6078,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6847 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z580,(R (R Z4546 u62 62) u126 126),Z580,Z580⟩,⟨Z1400,Z5273,Z1400,Z1400⟩,⟨(R u106 Z2269 106),Z6252,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3432,(R (R Z7200 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R Z7476 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z960,Z4826,Z960,Z960⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨(R u113 Z2551 113),Z6442,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z294,(R (R Z4115 u62 62) u126 126),(R (R Z7747 u64 64) u104 104),Z294⟩,⟨(R u24 Z1107 24),Z4987,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1820,Z5964,Z1820,Z1820⟩,⟨Z2787,Z6630,Z2787,Z2787⟩⟩,⟨⟨Z499,Z4327,Z499,Z499⟩,⟨(R u93 Z1292 93),Z5144,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2166 106),Z6118,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4701 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1420 60),Z5335,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3495,Z7313,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7330,(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4715 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1425,Z5342,Z1425,Z1425⟩,⟨(R u45 Z2333 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z148,Z3816,(R (R (R Z7482 u16 16) u64 64) u80 80),Z148⟩,⟨Z970,(R (R Z4836 u62 62) u126 126),Z970,Z970⟩,⟨(R u29 Z1564 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),Z6496,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z321,Z4126,(R Z7758 u64 64),Z321⟩,⟨Z1128,Z4997,Z1128,Z1128⟩,⟨Z1825,Z5976,Z1825,Z1825⟩,⟨Z2817,Z6644,Z2817,Z2817⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4361 u62 62) u126 126),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1309,(R (R Z5181 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u106 Z2177 106),Z6136,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6943 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R Z745 u16 16),Z4754,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1450,Z5404,Z1450,Z1450⟩,⟨(R Z2456 u64 64),(R (R Z6340 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z177,Z3883,Z7520,Z177⟩,⟨Z997,(R (R Z4892 u62 62) u126 126),Z997,Z997⟩,⟨(R (R Z1653 u80 80) u88 88),Z5611,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6534,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,(R (R Z4183 u62 62) u126 126),(R Z7851 u64 64),Z343⟩,⟨Z1161,(R (R Z5052 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1847,Z6016,Z1847,Z1847⟩,⟨Z2867,(R Z6712 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z543,(R (R Z4416 u62 62) u126 126),Z543,Z543⟩,⟨Z1352,Z5216,Z1352,Z1352⟩,⟨Z2213,Z6172,Z2213,Z2213⟩,⟨Z3320,(R (R Z7075 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R (R Z7440 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4782 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1485 93),Z5443,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z6380,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z193,Z4034,Z7555,Z193⟩,⟨Z1023,(R (R Z4935 u62 62) u126 126),Z1023,Z1023⟩,⟨(R Z1735 u38 38),Z5694,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2661,(R Z6570 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z380,Z4234,Z380,Z380⟩,⟨(R u24 Z1204 24),Z5083,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z6052,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R u106 Z2982 106),(R (R Z6790 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z562,Z4500,Z562,Z562⟩,⟨Z1383,Z5248,Z1383,Z1383⟩,⟨Z2242,Z6216,Z2242,Z2242⟩,⟨Z3375,(R (R Z7188 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z100 1)⟩,⟨Z930,Z4808,Z930,Z930⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R Z6418 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4075,(R (R Z7711 u64 64) u104 104),(R u102 Z283 102)⟩,⟨(R u29 Z1051 29),Z4967,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1797 103),(R (R Z5777 u62 62) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,(R Z6604 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z476,(R (R Z4306 u62 62) u126 126),Z476,Z476⟩,⟨(R u24 Z1220 24),Z5116,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6090,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R Z3051 u127 127),Z6863,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z593,Z4571,Z593,Z593⟩,⟨Z1409,(R (R Z5305 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u106 Z2279 106),(R Z6262 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3456,(R (R Z7293 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R Z7397 u64 64),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4735,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1429 60),(R (R Z5350 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2386 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z161,Z3824,(R (R (R Z7488 u16 16) u64 64) u80 80),Z161⟩,⟨Z984,Z4845,Z984,Z984⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5579 u62 62) u126 126),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2575,Z6506,Z2575,Z2575⟩⟩,⟨⟨Z328,Z4138,Z7776,Z328⟩,⟨Z1140,Z5006,Z1140,Z1140⟩,⟨Z1829,Z5988,Z1829,Z1829⟩,⟨(R u103 Z2832 103),Z6660,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z513,Z4372,Z513,Z513⟩,⟨Z1327,Z5194,Z1327,Z1327⟩,⟨(R (R u106 Z2184 106) u110 110),Z6144,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6952,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R (R Z7417 u16 16) u80 80),Z35⟩,⟨(R Z749 u16 16),Z4764,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1460,(R (R Z5413 u62 62) u126 126),Z1460,Z1460⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z181,Z3984,Z7529,Z181⟩,⟨(R u24 Z1001 24),Z4904,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5641 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z6542,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z4198,Z347,Z347⟩,⟨Z1191,Z5060,Z1191,Z1191⟩,⟨Z1854,Z6024,Z1854,Z1854⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6733 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨Z1356,Z5224,Z1356,Z1356⟩,⟨Z2220,Z6182,Z2220,Z2220⟩,⟨Z3328,(R (R Z7080 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R (R Z7444 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z894,Z4787,Z894,Z894⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),Z6390,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4044 u62 62) u126 126),(R Z7587 u64 64),(R u65 Z232 65)⟩,⟨Z1030,Z4946,Z1030,Z1030⟩,⟨(R u102 Z1751 102),Z5711,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2673,Z6578,Z2673,Z2673⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4247 u62 62) u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1208 24),Z5089,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 Z2021 103),Z6064,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6809,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z567,Z4530,Z567,Z567⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨(R u60 Z2250 60),Z6228,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3388,(R (R Z7193 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z104 1)⟩,⟨Z934,Z4814,Z934,Z934⟩,⟨(R u29 Z1508 29),Z5526,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z6426,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z287,Z4083,(R Z7733 u104 104),Z287⟩,⟨(R u93 Z1077 93),Z4974,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),(R (R Z5855 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2764,(R Z6614 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u106 Z489 106),Z4316,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u24 Z1227 24),Z5127,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6098 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3060 60),(R (R Z6902 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z601,(R (R Z4583 u62 62) u126 126),Z601,Z601⟩,⟨Z1413,Z5316,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6272,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3463,(R (R Z7301 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R Z7402 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z694 u16 16),Z4740,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1433 60),Z5363,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2409 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z165,Z3860,Z7494,Z165⟩,⟨Z989,Z4855,Z989,Z989⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),Z6516,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z332,Z4152,(R Z7798 u104 104),Z332⟩,⟨(R Z1145 u88 88),Z5015,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1833,Z5996,Z1833,Z1833⟩,⟨(R u24 Z2844 24),Z6680,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z522,Z4382,Z522,Z522⟩,⟨Z1335,Z5198,Z1335,Z1335⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7039,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R (R Z7421 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4770,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1464 u124 124),Z5426,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6360,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z185,Z3994,Z7536,Z185⟩,⟨Z1005,Z4911,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5657,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,Z6552,Z2626,Z2626⟩⟩,⟨⟨Z357,Z4211,Z357,Z357⟩,⟨(R Z1195 u88 88),Z5067,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1864,Z6034,Z1864,Z1864⟩,⟨(R u113 Z2921 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R (R Z4464 u62 62) u126 126),Z554,Z554⟩,⟨Z1360,(R (R Z5233 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2234,Z6194,Z2234,Z2234⟩,⟨Z3341,Z7085,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R (R Z7451 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z907,Z4794,Z907,Z907⟩,⟨(R u93 Z1493 93),Z5468,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z6398 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z261,Z4056,Z7616,Z261⟩,⟨(R Z1037 u88 88),Z4953,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5738,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2678 u124 124),Z6588,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4256,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1212 24),Z5096,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z6072 u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u60 Z3009 60),Z6839,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z574,Z4538,Z574,Z574⟩,⟨Z1394,(R (R Z5266 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2260,Z6240,Z2260,Z2260⟩,⟨Z3422,(R (R Z7197 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R (R Z7471 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z957,Z4821,Z957,Z957⟩,⟨(R u93 Z1531 93),Z5532,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),Z6436,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4103,(R Z7741 u104 104),(R u102 Z291 102)⟩,⟨(R u24 Z1096 24),Z4980,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1815,Z5956,Z1815,Z1815⟩,⟨(R u102 Z2776 102),(R Z6622 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z496,Z4322,Z496,Z496⟩,⟨(R u93 Z1281 93),Z5138,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3067 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z611,(R (R Z4686 u62 62) u126 126),Z611,Z611⟩,⟨(R u60 Z1417 60),Z5328,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2305 45),Z6284,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3489,Z7309,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7406 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4747,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1442,Z5376,Z1442,Z1442⟩,⟨(R u109 Z2421 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z173,Z3875,(R Z7500 u64 64),Z173⟩,⟨Z993,Z4864,Z993,Z993⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6524,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4170,(R Z7806 u104 104),(R u103 Z336 103)⟩,⟨(R u24 Z1149 24),Z5043,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨Z2852,Z6696,Z2852,Z2852⟩⟩,⟨⟨Z536,Z4406,Z536,Z536⟩,⟨Z1346,Z5209,Z1346,Z1346⟩,⟨Z2209,Z6162,Z2209,Z2209⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7069 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1473 29),Z5433,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),Z6368,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z189,Z4012,Z7548,Z189⟩,⟨Z1009,Z4927,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5667,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2646 60),Z6560,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u24 Z365 24),Z4216,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1199 u88 88),Z5073,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z6044 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2942,(R (R Z6784 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z558,Z4476,Z558,Z558⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨Z3357,Z7091,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R (R Z7455 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z923,Z4800,Z923,Z923⟩,⟨(R u93 Z1497 93),Z5499,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2520 113),Z6410,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z276,Z4067,(R Z7697 u104 104),Z276⟩,⟨(R Z1041 u88 88),Z4961,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1788 u39 39),(R (R Z5745 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2694 49),Z6596,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,Z4270,Z455,Z455⟩,⟨(R u24 Z1216 24),Z5104,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2047,Z6080,Z2047,Z2047⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6848 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z581,(R (R Z4547 u62 62) u126 126),Z581,Z581⟩,⟨Z1403,(R (R Z5275 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u106 Z2270 106),Z6254,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3434,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R (R Z7477 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z962,Z4827,Z962,Z962⟩,⟨(R u29 Z1554 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),Z6444,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,(R (R Z4116 u62 62) u126 126),Z7748,Z300⟩,⟨(R u24 Z1108 24),(R (R Z4989 u62 62) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨(R u63 Z2789 63),Z6632,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4330,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1293 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2170 106),Z6128,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4702 u62 62) u126 126),Z615,Z615⟩,⟨Z1421,Z5336,Z1421,Z1421⟩,⟨(R u109 Z2321 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3496,Z7314,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7347,(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4716 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1426 60),Z5346,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2382,(R (R Z6310 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z158,Z3818,(R (R Z7484 u16 16) u80 80),Z158⟩,⟨Z979,Z4838,Z979,Z979⟩,⟨(R u29 Z1565 29),Z5573,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),Z6500,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4134,(R Z7769 u104 104),(R Z322 u39 39)⟩,⟨Z1131,Z4998,Z1131,Z1131⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨(R u103 Z2819 103),Z6648,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4362 u62 62) u126 126),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1321,(R (R Z5185 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u106 Z2178 106),(R Z6138 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6944 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R (R Z7412 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z4755,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1451,(R (R Z5406 u62 62) u126 126),Z1451,Z1451⟩,⟨(R Z2457 u16 16),(R (R Z6342 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z178,Z3885,Z7522,Z178⟩,⟨Z998,Z4894,Z998,Z998⟩,⟨(R Z1654 u88 88),Z5612,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2605 113),Z6536,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4184 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1167,Z5057,Z1167,Z1167⟩,⟨Z1848,Z6018,Z1848,Z1848⟩,⟨Z2868,(R (R Z6716 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z544,Z4422,Z544,Z544⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨Z2214,(R (R Z6176 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3321,(R (R Z7077 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R (R Z7441 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4784,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1486 93),Z5444,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),Z6384,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z4036,Z7581,Z194⟩,⟨Z1024,Z4939,Z1024,Z1024⟩,⟨(R Z1736 u42 42),(R (R Z5696 u62 62) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2664,(R Z6572 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4235,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1205 24),Z5084,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z6058,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R u106 Z2992 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z563,(R (R Z4506 u62 62) u126 126),Z563,Z563⟩,⟨Z1384,Z5252,Z1384,Z1384⟩,⟨Z2247,Z6218,Z2247,Z2247⟩,⟨Z3382,(R (R Z7189 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨Z931,Z4809,Z931,Z931⟩,⟨(R u29 Z1503 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),(R Z6420 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z284,Z4076,(R Z7726 u64 64),Z284⟩,⟨Z1065,Z4968,Z1065,Z1065⟩,⟨(R u103 Z1798 103),Z5779,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2755 u38 38) u62 62),(R Z6606 u104 104),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4308 u62 62) u126 126),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u24 Z1221 24),Z5122,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R (R Z2054 u38 38) u39 39),Z6092,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u60 Z3054 60),(R Z6873 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z594,Z4574,Z594,Z594⟩,⟨Z1410,(R (R Z5308 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u106 Z2281 106),Z6266,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3458,(R (R Z7296 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R (R Z7398 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4736,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1430,Z5353,Z1430,Z1430⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z162,Z3825,Z7490,Z162⟩,⟨Z985,(R (R Z4847 u62 62) u126 126),Z985,Z985⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5582 u62 62) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2576 49),Z6508,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z4143,(R Z7781 u64 64),Z329⟩,⟨(R Z1142 u88 88),Z5007,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1830,Z5990,Z1830,Z1830⟩,⟨(R Z2835 u127 127),Z6662,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z516,Z4374,Z516,Z516⟩,⟨Z1328,Z5195,Z1328,Z1328⟩,⟨(R (R u106 Z2185 106) u110 110),Z6146,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6953,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R (R Z7418 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z750,(R (R Z4766 u62 62) u126 126),Z750,Z750⟩,⟨(R Z1461 u124 124),Z5420,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6350,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z182,Z3988,Z7532,Z182⟩,⟨(R u24 Z1002 24),Z4905,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5645 u62 62) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z6544,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z353,Z4200,Z353,Z353⟩,⟨Z1192,Z5061,Z1192,Z1192⟩,⟨Z1858,(R Z6026 u64 64),Z1858,Z1858⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6749 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z548,Z4456,Z548,Z548⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2223,Z6184,Z2223,Z2223⟩,⟨Z3333,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z68 65)⟩,⟨Z904,Z4788,Z904,Z904⟩,⟨(R u93 Z1490 93),Z5460,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4052,Z7590,(R Z244 u101 101)⟩,⟨Z1031,Z4947,Z1031,Z1031⟩,⟨(R u106 Z1752 106),Z5712,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2675 u124 124),Z6580,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4248 u62 62) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1209 24),Z5090,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2022 103),Z6066,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6811,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z568,Z4531,Z568,Z568⟩,⟨Z1390,Z5262,Z1390,Z1390⟩,⟨Z2251,(R (R Z6234 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3390,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R (R Z7468 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z936,Z4815,Z936,Z936⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4084,Z7734,(R u102 Z288 102)⟩,⟨(R u93 Z1082 93),Z4975,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),(R (R Z5858 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u102 Z2770 102),(R Z6616 u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z491,Z4317,Z491,Z491⟩,⟨(R u29 Z1255 29),Z5132,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6106,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3061 60),Z6907,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z605,(R (R Z4584 u62 62) u126 126),Z605,Z605⟩,⟨Z1414,Z5317,Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6276,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3465,(R (R Z7305 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z23 65)⟩,⟨(R Z695 u16 16),Z4741,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1434,Z5368,Z1434,Z1434⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6326 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z166,Z3861,Z7495,Z166⟩,⟨(R u24 Z990 24),(R (R Z4857 u62 62) u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 Z1590 93),Z5594,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),Z6518,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4166,(R Z7799 u104 104),(R u103 Z333 103)⟩,⟨Z1146,Z5016,Z1146,Z1146⟩,⟨Z1834,(R Z5998 u104 104),Z1834,Z1834⟩,⟨Z2846,Z6690,Z2846,Z2846⟩⟩,⟨⟨Z524,Z4398,Z524,Z524⟩,⟨Z1337,Z5202,Z1337,Z1337⟩,⟨Z2197,Z6156,Z2197,Z2197⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7053 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4771,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1465 u124 124),Z5427,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6362,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z186,Z3996,Z7537,Z186⟩,⟨(R u24 Z1006 24),Z4915,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z6554,Z2628,Z2628⟩⟩,⟨⟨(R u24 Z359 24),Z4213,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1196 u88 88),Z5068,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1865 u104 104),Z6036,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2927 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,Z4470,Z555,Z555⟩,⟨Z1363,Z5235,Z1363,Z1363⟩,⟨Z2235,Z6196,Z2235,Z2235⟩,⟨Z3351,Z7086,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3718,(R (R (R Z7452 u16 16) u64 64) u80 80),Z87⟩,⟨Z908,Z4795,Z908,Z908⟩,⟨(R u93 Z1494 93),Z5469,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z264,Z4058,(R Z7622 u64 64),Z264⟩,⟨(R Z1038 u88 88),Z4955,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5739,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2679 u124 124),Z6590,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4258,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1213 24),Z5098,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6074,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u63 Z3018 63),(R Z6840 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z575,Z4539,Z575,Z575⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨(R u60 Z2261 60),Z6242,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3424,(R (R Z7198 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R (R Z7472 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z958,Z4822,Z958,Z958⟩,⟨(R u93 Z1532 93),Z5536,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),Z6438,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4108,(R Z7742 u104 104),(R u102 Z292 102)⟩,⟨(R u24 Z1098 24),Z4981,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u102 Z2779 102),(R Z6624 u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z497,Z4325,Z497,Z497⟩,⟨(R u93 Z1286 93),Z5142,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2164 106),Z6114,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3068 60),(R (R Z6935 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4687 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1418,Z5329,Z1418,Z1418⟩,⟨(R (R u45 Z2312 45) u61 61),Z6286,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3491,Z7310,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,(R (R Z7407 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z4749 u62 62) u126 126),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1444,Z5377,Z1444,Z1444⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z174,Z3880,Z7513,Z174⟩,⟨(R u24 Z994 24),(R (R Z4866 u62 62) u126 126),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5603,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6528,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z4171,(R (R Z7807 u64 64) u104 104),Z340⟩,⟨(R u24 Z1154 24),(R (R Z5045 u62 62) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1838,Z6008,Z1838,Z1838⟩,⟨(R u24 Z2853 24),(R Z6698 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z539,Z4408,Z539,Z539⟩,⟨Z1347,Z5210,Z1347,Z1347⟩,⟨Z2210,Z6164,Z2210,Z2210⟩,⟨Z3317,(R (R Z7071 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R (R Z7437 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4778,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),Z6374,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z4028,Z7549,Z190⟩,⟨Z1017,Z4931,Z1017,Z1017⟩,⟨Z1712,Z5668,Z1712,Z1712⟩,⟨(R u60 Z2648 60),Z6562,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z366,Z4230,Z366,Z366⟩,⟨Z1200,Z5075,Z1200,Z1200⟩,⟨(R Z1870 u104 104),Z6046,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2946,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z559,Z4492,Z559,Z559⟩,⟨Z1376,Z5243,Z1376,Z1376⟩,⟨Z2239,Z6208,Z2239,Z2239⟩,⟨Z3359,Z7092,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R (R Z7459 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z924,Z4801,Z924,Z924⟩,⟨(R u93 Z1498 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z6412,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4068,(R Z7705 u104 104),(R u102 Z277 102)⟩,⟨Z1042,Z4962,Z1042,Z1042⟩,⟨Z1789,(R (R Z5748 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R Z6598 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z4274,Z459,Z459⟩,⟨(R u24 Z1217 24),Z5109,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2048,Z6084,Z2048,Z2048⟩,⟨(R (R Z3048 u124 124) u127 127),Z6849,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z585,(R (R Z4548 u62 62) u126 126),Z585,Z585⟩,⟨Z1406,Z5298,Z1406,Z1406⟩,⟨(R u106 Z2272 106),Z6256,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3451,Z7206,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z967,Z4828,Z967,Z967⟩,⟨(R u29 Z1555 29),Z5545,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R Z6446 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z4122,Z7749,Z308⟩,⟨(R u24 Z1111 24),Z4991,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1822,(R (R Z5970 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u63 Z2796 63),Z6636,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4346,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1299 93),Z5153,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2171 106),Z6130,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6939 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4703 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1422 60),(R (R Z5338 u62 62) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2323 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,Z7316,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7356,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4733,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1427,Z5347,Z1427,Z1427⟩,⟨(R u45 Z2383 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z159,Z3821,(R (R Z7486 u16 16) u80 80),Z159⟩,⟨Z980,Z4839,Z980,Z980⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5575 u62 62) u126 126),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2558 113),(R Z6502 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4135,(R Z7773 u104 104),(R Z323 u39 39)⟩,⟨Z1138,(R (R Z5000 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨Z2820,Z6656,Z2820,Z2820⟩⟩,⟨⟨Z506,(R (R Z4364 u62 62) u126 126),Z506,Z506⟩,⟨Z1322,(R (R Z5188 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u106 Z2182 106),(R Z6140 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z32 65)⟩,⟨(R Z747 u16 16),Z4757,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1453,Z5408,Z1453,Z1453⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6344 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3886,Z7524,Z179⟩,⟨Z999,(R (R Z4896 u62 62) u126 126),Z999,Z999⟩,⟨(R Z1655 u80 80),(R (R Z5615 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2612 113),(R Z6538 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4190,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,Z5058,Z1186,Z1186⟩,⟨Z1852,Z6020,Z1852,Z1852⟩,⟨Z2871,Z6718,Z2871,Z2871⟩⟩,⟨⟨Z545,Z4426,Z545,Z545⟩,⟨Z1354,(R (R Z5220 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2215,Z6178,Z2215,Z2215⟩,⟨Z3323,(R (R Z7078 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R (R Z7442 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4785,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1487 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),Z6386,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4042 u62 62) u126 126),Z7582,(R u1 Z195 1)⟩,⟨Z1025,Z4941,Z1025,Z1025⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5700 u62 62) u126 126),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2666,Z6574,Z2666,Z2666⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4240,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1206 24),(R (R Z5086 u62 62) u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6060,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z564,(R (R Z4508 u62 62) u126 126),Z564,Z564⟩,⟨Z1385,Z5253,Z1385,Z1385⟩,⟨(R u60 Z2248 60),Z6220,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3384,(R (R Z7191 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z932,(R (R Z4811 u62 62) u126 126),Z932,Z932⟩,⟨(R u29 Z1505 29),Z5521,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6422,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z4078,(R Z7729 u64 64),Z285⟩,⟨(R u93 Z1070 93),Z4969,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,(R (R Z5781 u62 62) u126 126),Z1799,Z1799⟩,⟨(R Z2757 u38 38),(R Z6608 u104 104),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z486,Z4313,Z486,Z486⟩,⟨(R u24 Z1224 24),Z5123,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R Z2055 u39 39),Z6094,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u60 Z3055 60),(R Z6883 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z599,Z4576,Z599,Z599⟩,⟨Z1411,Z5313,Z1411,Z1411⟩,⟨(R u106 Z2283 106),Z6268,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3460,(R (R Z7298 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R (R Z7400 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z671,Z4737,Z671,Z671⟩,⟨(R u60 Z1431 60),Z5357,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2395 45),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z163,Z3830,Z7491,Z163⟩,⟨Z986,Z4849,Z986,Z986⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),Z6510,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4146,(R Z7786 u64 64),(R u103 Z330 103)⟩,⟨(R Z1143 u88 88),Z5008,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨Z2840,Z6668,Z2840,Z2840⟩⟩,⟨⟨Z518,Z4375,Z518,Z518⟩,⟨Z1329,Z5196,Z1329,Z1329⟩,⟨(R (R u106 Z2187 106) u110 110),Z6148,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3310,Z6965,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R (R Z7419 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4768,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1462 u124 124),Z5421,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2467,Z6352,Z2467,Z2467⟩⟩,⟨⟨Z183,Z3990,Z7533,Z183⟩,⟨Z1003,Z4907,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5648 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z6546,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z4202,Z354,Z354⟩,⟨Z1193,Z5062,Z1193,Z1193⟩,⟨Z1859,(R Z6028 u64 64),Z1859,Z1859⟩,⟨(R (R Z2891 u88 88) u104 104),Z6766,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z550,(R (R Z4462 u62 62) u126 126),Z550,Z550⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2224,Z6190,Z2224,Z2224⟩,⟨Z3337,Z7082,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R (R Z7446 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z905,Z4789,Z905,Z905⟩,⟨(R u93 Z1491 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z6394,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z4054,(R Z7605 u104 104),Z247⟩,⟨Z1035,(R (R Z4950 u62 62) u126 126),Z1035,Z1035⟩,⟨(R u106 Z1753 106),Z5713,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2676 u124 124),Z6584,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4253,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1210 24),Z5091,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2023 103),Z6068,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6812,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z569,Z4534,Z569,Z569⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨(R u60 Z2252 60),(R (R Z6236 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3413,(R (R Z7195 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R (R Z7469 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z941,Z4816,Z941,Z941⟩,⟨(R u93 Z1528 93),Z5528,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4099,Z7735,(R u102 Z289 102)⟩,⟨(R u93 Z1083 93),(R (R Z4977 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1810 103),(R (R Z5864 u62 62) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u102 Z2772 102),(R Z6618 u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u106 Z492 106),Z4318,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1261 29),Z5133,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),Z6108,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3062 60),Z6918,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z606,Z4675,Z606,Z606⟩,⟨Z1415,Z5322,Z1415,Z1415⟩,⟨(R u45 Z2301 45),Z6278,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3467,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7404 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z714,Z4745,Z714,Z714⟩,⟨Z1440,Z5369,Z1440,Z1440⟩,⟨(R u109 Z2412 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z167,Z3866,Z7498,Z167⟩,⟨Z991,Z4862,Z991,Z991⟩,⟨(R u93 Z1591 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2588 49),Z6520,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,Z4167,(R Z7801 u104 104),Z334⟩,⟨(R Z1147 u88 88),(R (R Z5019 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1835,(R Z6000 u104 104),Z1835,Z1835⟩,⟨(R u24 Z2847 24),Z6692,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z525,Z4400,Z525,Z525⟩,⟨Z1344,(R (R Z5206 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2198,Z6158,Z2198,Z2198⟩,⟨(R (R Z3314 u126 126) u127 127),Z7054,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R (R Z7434 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z776,Z4772,Z776,Z776⟩,⟨(R u29 Z1468 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z187,Z4006,(R Z7538 u64 64),Z187⟩,⟨(R u24 Z1007 24),(R (R Z4919 u62 62) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5661 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2633 60),Z6556,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z360,Z4214,Z360,Z360⟩,⟨(R Z1197 u88 88),Z5069,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1866 u104 104),Z6038,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z4471,Z556,Z556⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨Z2236,Z6200,Z2236,Z2236⟩,⟨Z3352,Z7088,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R (R Z7453 u16 16) u80 80) u104 104),Z88⟩,⟨Z920,(R (R Z4797 u62 62) u126 126),Z920,Z920⟩,⟨(R u93 Z1495 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),Z6406,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4062,(R Z7689 u104 104),(R Z270 u38 38)⟩,⟨Z1039,Z4956,Z1039,Z1039⟩,⟨Z1765,(R (R Z5741 u62 62) u126 126),Z1765,Z1765⟩,⟨(R Z2680 u124 124),Z6592,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4260,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1214 24),(R (R Z5100 u62 62) u126 126),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6076,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z3041,Z6841,Z3041,Z3041⟩⟩,⟨⟨Z579,(R (R Z4545 u62 62) u126 126),Z579,Z579⟩,⟨Z1396,Z5272,Z1396,Z1396⟩,⟨(R u60 Z2262 60),Z6244,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3427,(R (R Z7199 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z959,(R (R Z4824 u62 62) u126 126),Z959,Z959⟩,⟨(R u93 Z1534 93),Z5537,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),Z6440,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4114 u62 62) u126 126),(R Z7745 u104 104),(R u102 Z293 102)⟩,⟨(R u24 Z1099 24),Z4986,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1819,Z5962,Z1819,Z1819⟩,⟨(R Z2782 u126 126),(R (R Z6628 u64 64) u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u106 Z498 106),Z4326,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1287 93),Z5143,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2165 106),Z6116,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3072 60),(R (R Z6936 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4688 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,Z5330,Z1419,Z1419⟩,⟨(R u109 Z2318 109),Z6288,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3493,Z7311,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R (R Z7408 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z722 u110 110),Z4751,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1445,Z5378,Z1445,Z1445⟩,⟨Z2435,(R (R Z6336 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z175,Z3881,Z7515,Z175⟩,⟨(R u24 Z995 24),Z4889,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1639,Z5604,Z1639,Z1639⟩,⟨(R u113 Z2602 113),(R Z6530 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4176,(R (R Z7817 u64 64) u104 104),(R u103 Z341 103)⟩,⟨(R u24 Z1155 24),Z5047,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1840,Z6012,Z1840,Z1840⟩,⟨(R u24 Z2856 24),Z6704,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z541,(R (R Z4414 u62 62) u126 126),Z541,Z541⟩,⟨Z1348,Z5211,Z1348,Z1348⟩,⟨Z2211,(R Z6166 u64 64),Z2211,Z2211⟩,⟨Z3318,(R (R Z7073 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R Z7438 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5439,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2506 113),Z6376,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z191,Z4031,Z7550,Z191⟩,⟨Z1018,Z4932,Z1018,Z1018⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5670 u62 62) u126 126),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2651,Z6564,Z2651,Z2651⟩⟩,⟨⟨(R u24 Z369 24),Z4231,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1202 24),Z5077,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u102 Z1969 102),Z6048,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u60 Z2950 60),(R (R Z6786 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z560,Z4495,Z560,Z560⟩,⟨Z1380,(R (R Z5245 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2240,Z6210,Z2240,Z2240⟩,⟨Z3372,Z7093,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z926,Z4802,Z926,Z926⟩,⟨(R u93 Z1499 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6414,Z2522,Z2522⟩⟩,⟨⟨Z281,Z4070,(R Z7706 u104 104),Z281⟩,⟨(R u29 Z1044 29),(R (R Z4964 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5774,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2714 113),(R Z6600 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,Z4292,Z465,Z465⟩,⟨(R u24 Z1218 24),Z5111,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2049,Z6086,Z2049,Z2049⟩,⟨(R Z3049 u124 124),(R Z6855 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4567,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1407,Z5299,Z1407,Z1407⟩,⟨Z2275,Z6258,Z2275,Z2275⟩,⟨Z3452,Z7208,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R (R Z7480 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z968,Z4833,Z968,Z968⟩,⟨(R u29 Z1556 29),Z5546,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),(R Z6448 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z314,Z4123,Z7750,Z314⟩,⟨Z1114,Z4992,Z1114,Z1114⟩,⟨Z1823,(R (R Z5972 u16 16) u80 80),Z1823,Z1823⟩,⟨(R Z2810 u39 39),Z6638,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z502,Z4351,Z502,Z502⟩,⟨Z1304,(R (R Z5155 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u106 Z2172 106),Z6132,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4704 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1423 60),Z5340,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,Z7318,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39523 ok39523)
