import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335336) (lf 57349) (lf 57349)) (node (lf 119307280490633) (lf 116559775957036) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 129754720993336) (lf 12685058205) (lf 12685058205)) (lf 7986798631)) (node (node (lf 79791760605869320014209028) (lf 79171280289808) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 14227865684) (lf 26940786663461) (lf 26940786663461)) (lf 1044953874296258756) (lf 16577896691)) (node (node (lf 43433863667727) (lf 7895918118056491204636) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049777679) (lf 6789194530728616263694) (lf 61026049777679) (lf 61026049777679)) (lf 134704738771093) (lf 3178765)) (node (node (lf 99516071190661) (lf 10603839518) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 127556637229126) (lf 103915996881045) (lf 103915996881045)) (lf 1827027) (lf 3440975))) (node (node (node (lf 872488965) (lf 14227767331) (lf 872488965) (lf 872488965)) (node (lf 120956816359564) (lf 117659421818926) (lf 120956816359564) (lf 120956816359564)) (node (lf 1728707) (lf 129755660517446) (lf 1728707) (lf 1728707)) (lf 860201)) (node (node (lf 11476770955) (lf 6715326495137909162008) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061833) (lf 8707601867903835865096) (lf 31339370061833) (lf 31339370061833)) (lf 12249124496039062568972) (lf 134706416484532)) (node (node (lf 9346855575561) (lf 7895990175650529263644) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071953480082866342) (lf 96767089967126) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 122610110881943) (lf 3440927)) (node (node (lf 47830836387863) (lf 963865983540641832) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 135255768875116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510338127) (lf 3473761))) (node (node (node (lf 13221798021) (lf 6346382602065745772560) (lf 13221798021) (lf 13221798021)) (node (lf 303139) (lf 7896161325630509187124) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 9003074076237361938520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 59930564993069)) (node (node (lf 42334217805837) (lf 7822194189957278826520) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 8560117987306438590472) (lf 59926672416805) (lf 59926672416805)) (lf 61028197523471) (lf 7986815065)) (node (node (lf 96766755192968) (lf 116558702215196) (lf 96766755192968) (lf 96766755192968)) (node (lf 11879702673) (lf 1343524) (lf 11879702673) (lf 11879702673)) (lf 53332287348809) (lf 3506477)) (node (node (lf 100615985488019) (lf 13422362664) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813353) (lf 9002983975657512042532) (lf 31339772813353) (lf 31339772813353)) (lf 1925349) (lf 3178869))) (node (node (node (lf 13355786375) (lf 9664004112) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682631049378) (lf 7896125307828606435400) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 57729259987013) (lf 7449731119)) (node (node (lf 112711552835717) (lf 7822338305145354944536) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812916909) (lf 91268860657676) (lf 130304812916909) (lf 130304812916909)) (lf 8929188018558074372242) (lf 3195139)) (node (node (lf 29139004497941) (lf 7896017198347805163550) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 1441840) (lf 64324987297813) (lf 64324987297813)) (lf 119311307448473) (lf 3391803)) (node (node (lf 48929945346057) (lf 810742497369554988) (lf 48929945346057) (lf 48929945346057)) (node (lf 499763) (lf 9002983976757023670310) (lf 499763) (lf 499763)) (lf 7852564517) (lf 900827137522073616)))) (node (node (node (node (lf 1204357) (lf 11677319203) (lf 1204357) (lf 1204357)) (node (lf 972861642219094152) (lf 7896017207143898185774) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 8707908139066776682552) (lf 4228243487) (lf 4228243487)) (lf 15638257863)) (node (node (lf 84122371432581) (lf 9664462864) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061863) (lf 82472499068936) (lf 31339370061863) (lf 31339370061863)) (lf 1044953874296258696) (lf 16309182643)) (node (node (lf 87420906365063) (lf 819740897712603164) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 96766955749396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8117540287063797563540) (lf 3522833)) (node (node (lf 117108525670533) (lf 117658348077086) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 1933420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810525) (lf 3391829))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 2483134469) (lf 2483134469)) (node (lf 1302559) (lf 7896026217641687826484) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 127557845188696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638249672)) (node (node (lf 909820592747806859) (lf 86871619387416) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 89464347826477860678582280) (lf 91268592222216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 112713566560397) (lf 7986798679)) (node (node (lf 10035244958226898321416) (lf 7527091322972686172188) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1450033) (lf 118757322850326) (lf 1450033) (lf 1450033)) (lf 118211661586583) (lf 3178789)) (node (node (lf 30238650327047) (lf 98961281417256) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107859607) (lf 7969741127546529169444) (lf 101717107859607) (lf 101717107859607)) (lf 6375989279) (lf 3260771))) (node (node (node (lf 1543577607) (lf 711647908646338576) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 12080382004) (lf 1400995) (lf 1400995)) (lf 47834057990151) (lf 59930162339885)) (node (node (lf 112709673787531) (lf 7895990173451506008088) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651620) (lf 7969876220142187741192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12322920488879339913230) (lf 7852597305)) (node (node (lf 12013707411) (lf 783713199668396062) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 96768163708966) (lf 3691421747) (lf 3691421747)) (lf 5973401625) (lf 3457327)) (node (node (lf 118208171532423) (lf 116553870327848) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 6789194543922755797030) (lf 3825655849) (lf 3825655849)) (lf 1925351) (lf 3408249))) (node (node (node (lf 11208417415) (lf 6715398548333900709904) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 963880277863219272) (lf 1368103) (lf 1368103)) (lf 57729259986953) (lf 7449976937)) (node (node (lf 7527046280383705464964) (lf 963853888912998424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 129751768203276) (lf 130304812884109) (lf 130304812884109)) (lf 102762974726248130400632900) (lf 3318163)) (node (node (lf 29139004465157) (lf 819741998834958366) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 130853695766576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 119311374549144) (lf 3178821)) (node (node (lf 48932092846089) (lf 819749696624312364) (lf 48932092846089) (lf 48932092846089)) (node (lf 1414164371881738282) (lf 8560118009296671146032) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15638241477) (lf 10200834072)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (node (lf 972878684850651272) (lf 7896107279136445759534) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12617973936) (lf 8560181070686570725444) (lf 12617973936) (lf 12617973936)) (lf 16040911015)) (node (node (lf 684626317392527492) (lf 7526974227183351070744) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999399) (lf 101164197019656) (lf 57728185999399) (lf 57728185999399)) (lf 7181295691) (lf 7852679221)) (node (node (lf 96217938911367) (lf 954848888546983964) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 118757188632596) (lf 97318524477583) (lf 97318524477583)) (lf 9003002018649834291348) (lf 3424537)) (node (node (lf 7822122132367603810436) (lf 918828887084204072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 127557845188696) (lf 1499191) (lf 1499191)) (lf 6241820701) (lf 3424599))) (node (node (node (lf 10000343173) (lf 5829855753602429288464) (lf 10000343173) (lf 10000343173)) (node (lf 1288081174635470862) (lf 900818887963639860) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125908377215173) (lf 129757942218856) (lf 125908377215173) (lf 125908377215173)) (lf 15906726059)) (node (node (lf 24740957888523) (lf 819738698689347608) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745468587) (lf 9002758780282980319240) (lf 11745468587) (lf 11745468587)) (lf 130306960629901) (lf 16577880279)) (node (node (lf 1225005488064790536) (lf 100066027552796) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 3288719401) (lf 8707610882799672016918) (lf 3288719401) (lf 3288719401)) (lf 9076798002144061571222) (lf 3162407)) (node (node (lf 100615582834835) (lf 900819985864507432) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418967) (lf 6789194542823244169252) (lf 135801968418967) (lf 135801968418967)) (lf 1585320401457348696) (lf 3285391))) (node (node (node (lf 2617368583) (lf 7822131135164449013776) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 112162400469046) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 118210990497927) (lf 130307833233612)) (node (node (lf 86321394720901) (lf 819738700300075032) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577771) (lf 127552476479496) (lf 130304007577771) (lf 130304007577771)) (lf 5704933395) (lf 1693418338862694456)) (node (node (lf 945853788350218387) (lf 10603528222) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16308936883) (lf 118758396592166) (lf 16308936883) (lf 16308936883)) (lf 5973385289) (lf 3424565)) (node (node (lf 7895918115861830975622) (lf 963886874261880872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 8707655927592038826022) (lf 3825639449) (lf 3825639449)) (lf 1990891) (lf 3506553))) (node (node (node (lf 13745036271621) (lf 7822230214356251344912) (lf 13745036271621) (lf 13745036271621)) (node (lf 88859811120685952352403462) (lf 116561923440716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12101532535098123534404) (lf 202317522370664)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 91268994875406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 134704738771155) (lf 3482023)) (node (node (lf 99516071190675) (lf 7527172388865490616350) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 1507384) (lf 99517816152213) (lf 99517816152213)) (lf 761931) (lf 3211591)) (node (node (lf 10330573028832560971784) (lf 918828887218683948) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12617924778) (lf 130853695766576) (lf 12617924778) (lf 12617924778)) (lf 15906676901) (lf 10469531676)))) (node (node (node (node (lf 1597579) (lf 13690830915) (lf 1597579) (lf 1597579)) (node (lf 1279072875734867988) (lf 963865983540903982) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 680003) (lf 134153572876356) (lf 680003) (lf 680003)) (lf 1908841)) (node (node (lf 900803498022609028) (lf 85772107743256) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57727649128485) (lf 129751499767816) (lf 57727649128485) (lf 57727649128485)) (lf 1053954476615417994) (lf 134706483601589)) (node (node (lf 783713206245908618) (lf 7527046286976412385308) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971431) (lf 9002839851673342902292) (lf 131403384971431) (lf 131403384971431)) (lf 103367511432038939215151126) (lf 3473693)) (node (node (lf 7822230220957885309060) (lf 819750793317302312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 129757942218856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832738461) (lf 3318163))) (node (node (node (lf 11074117765) (lf 6715299469142098378768) (lf 11074117765) (lf 11074117765)) (node (lf 122056462221454) (lf 954862082686828596) (lf 122056462221454) (lf 122056462221454)) (node (lf 117111747289221) (lf 130857722298476) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458493610)) (node (node (lf 24740957921293) (lf 963853888912687128) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 8560081958509419560968) (lf 15772016811) (lf 15772016811)) (lf 1062970472097464460) (lf 16577650871)) (node (node (lf 97316510998665) (lf 963856087936253980) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288702993) (lf 9002983967960930648086) (lf 3288702993) (lf 3288702993)) (lf 1777753) (lf 3457321)) (node (node (lf 118208171548823) (lf 109956397858856) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107986675685277846) (lf 9002803831672416895012) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 193520556818520) (lf 3482023))) (node (node (node (lf 4765048839) (lf 819734300642836496) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499013) (lf 963870382258569270) (lf 99517413499013) (lf 99517413499013)) (lf 8486466154191170060422) (lf 130307430383788)) (node (node (lf 112710479126669) (lf 7822320290746845429784) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511141) (lf 9003056017858387312648) (lf 103915728511141) (lf 103915728511141)) (lf 16309199059) (lf 2023647)) (node (node (lf 29139004465171) (lf 783713203023888414) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 134151559610406) (lf 1482805) (lf 1482805)) (lf 5973286937) (lf 3424567)) (node (node (lf 7896026205551422750854) (lf 786472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 8560118003799113007142) (lf 12416639129) (lf 12416639129)) (lf 7315726437) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 100065222246416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531652258) (lf 14362001486) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 128106595147913) (lf 202317388120112)) (node (node (lf 43432789811215) (lf 6346391615862070296604) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189316623) (lf 1163278) (lf 26941189316623) (lf 26941189316623)) (lf 134705007239381) (lf 3293449)) (node (node (lf 117110136283283) (lf 112160789856286) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 1605700) (lf 103916265447573) (lf 103916265447573)) (lf 1558297154291384394) (lf 3391821)) (node (node (lf 101715094462601) (lf 94564443078700) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548469) (lf 9002983982254581809200) (lf 1548469) (lf 1548469)) (lf 9003074085041038983332) (lf 10603749406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1597480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119309428007061) (lf 963864884700430380) (lf 119309428007061) (lf 119309428007061)) (node (lf 12684992669) (lf 130854232637496) (lf 12684992669) (lf 12684992669)) (lf 6912794663)) (node (node (lf 84122371432583) (lf 9664315408) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 14362083414) (lf 31338833174565) (lf 31338833174565)) (lf 972888033719779464) (lf 16443662547)) (node (node (lf 81605370723237347941498886) (lf 86871887822876) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91276186993368266130636814) (lf 127552879132686) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 134705007206597) (lf 3244303)) (node (node (lf 117108257235077) (lf 7896161313535881281566) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 135253218738246) (lf 134702322458773) (lf 134702322458773)) (lf 1827019) (lf 3457359))) (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (node (lf 120958896808084) (lf 11677728814) (lf 120958896808084) (lf 120958896808084)) (node (lf 1613893) (lf 8560262136579375169606) (lf 1613893) (lf 1613893)) (lf 7047028777)) (node (node (lf 13624254603) (lf 711652309242986520) (lf 13624254603) (lf 13624254603)) (node (lf 57728186064937) (lf 9002749773083725561864) (lf 57728186064937) (lf 57728186064937)) (lf 12249124504285601153036) (lf 134705476960436)) (node (node (lf 26939175854093) (lf 95667980976156) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071953480082866318) (lf 101165136543766) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 135804250415303) (lf 3473695)) (node (node (lf 47832447000599) (lf 95663954444328) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 134156391448686) (lf 101717107957927) (lf 101717107957927)) (lf 6510338079) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 6641530507245635469328) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 319523) (lf 954862083492184116) (lf 319523) (lf 319523)) (lf 1630279) (lf 7315693645)) (node (node (lf 81000834017446539126980612) (lf 7895981166252251250712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 8707691939896383438856) (lf 59926672416781) (lf 59926672416781)) (lf 12322920488879339946054) (lf 7986815033)) (node (node (lf 96766755176584) (lf 117658213859356) (lf 96766755176584) (lf 96766755176584)) (node (lf 11879686289) (lf 118758262374436) (lf 11879686289) (lf 11879686289)) (lf 6510288983) (lf 3359023)) (node (node (lf 118208171532435) (lf 963882476215304232) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 8707908128071660404772) (lf 31339772813337) (lf 31339772813337)) (lf 1990885) (lf 3252619))) (node (node (node (lf 10134610055) (lf 6641602564839673528336) (lf 10134610055) (lf 10134610055)) (node (lf 1026915284114751620) (lf 112163608428616) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 40136939708425) (lf 16040943791)) (node (node (lf 112711552966797) (lf 7896125281440327368728) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 96766418878476) (lf 130304007577741) (lf 130304007577741)) (lf 1744981) (lf 3219847)) (node (node (lf 46731190542357) (lf 810734800788160542) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 118759067680816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 119311374647496) (lf 3473723)) (node (node (lf 31337759285257) (lf 98967589650476) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 8707908129171172032550) (lf 516147) (lf 516147)) (lf 6778560549) (lf 9663963152)))) (node (node (node (node (lf 1597573) (lf 13087653934) (lf 1597573) (lf 1597573)) (node (lf 972878684850667668) (lf 810743596881182766) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548473) (lf 9003056044246666379320) (lf 1548473) (lf 1548473)) (lf 15638257831)) (node (node (lf 110510650499205) (lf 702645107438092312) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663433) (lf 90169080578056) (lf 26940786663433) (lf 26940786663433)) (lf 1044953874296242312) (lf 1108019665060905138)) (node (node (lf 96216999387271) (lf 900805692213231644) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 101165002326036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9003002018649834406036) (lf 3178773)) (node (node (lf 117110136348821) (lf 10603986974) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 1949806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510321749) (lf 3539285))) (node (node (node (lf 4630618117) (lf 786499) (lf 4630618117) (lf 4630618117)) (node (lf 1288063580368977934) (lf 819754094670823476) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111747322053) (lf 129756868477016) (lf 117111747322053) (lf 117111747322053)) (lf 15638233288)) (node (node (lf 1155085) (lf 774702701744554008) (lf 1155085) (lf 1155085)) (node (lf 89464347826477860678565896) (lf 7969741112153366380552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 130305886871693) (lf 7986798647)) (node (node (lf 1224988445433233416) (lf 819740899323330588) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 26941189365777) (lf 127553416003606) (lf 26941189365777) (lf 26941189365777)) (lf 135804116066455) (lf 3195173)) (node (node (lf 47830836371463) (lf 954862082686615592) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 8560036937906308562980) (lf 135802102669463) (lf 135802102669463)) (lf 1827031) (lf 3309923))) (node (node (node (lf 2617319431) (lf 6420178585559972954128) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 900819987475267638) (lf 1466531) (lf 1466531)) (lf 98531217785703672605851654) (lf 13429720636300764741676)) (node (node (lf 95118293049483) (lf 95667712540696) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 8560172030501967134728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1728595) (lf 7852466233)) (node (node (lf 12013723795) (lf 819741997224230942) (lf 12013723795) (lf 12013723795)) (node (lf 7717969971) (lf 101166210285606) (lf 7717969971) (lf 7717969971)) (lf 53332287332425) (lf 3506479)) (node (node (lf 118209782210711) (lf 117653516173352) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 96768163708966) (lf 3825655833) (lf 3825655833)) (lf 1990887) (lf 3424633))) (node (node (node (lf 13355901063) (lf 7895990169053459496976) (lf 13355901063) (lf 13355901063)) (node (lf 30239724216359) (lf 117661166649416) (lf 30239724216359) (lf 30239724216359)) (lf 48933166948361) (lf 7449976881)) (node (node (lf 7527046286980976582794) (lf 10201186328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 118756651761676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 102762089264516544363790356) (lf 3326211)) (node (node (lf 46732801187861) (lf 7822239229252087496734) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 134152230699056) (lf 101716973740197) (lf 101716973740197)) (lf 119311240331416) (lf 3293509)) (node (node (lf 10330428896601853558792) (lf 100067101294636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548467) (lf 8707691961886615994416) (lf 1548467) (lf 1548467)) (lf 15638241445) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 918844288233209928) (lf 1597575) (lf 1597575)) (node (lf 1286173) (lf 900815589428756526) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 118760409858116) (lf 565315) (lf 565315)) (lf 16577781959)) (node (node (lf 7379382255801213173892) (lf 7822122132363240767512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 1114120) (lf 57727112241161) (lf 57727112241161)) (lf 15772262603) (lf 7852564533)) (node (node (lf 6420178585566483398790) (lf 963856087935942684) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 134150351650836) (lf 131403519221927) (lf 131403519221927)) (lf 1761367) (lf 3375389)) (node (node (lf 7822230220957885309074) (lf 963864884028997672) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 129756868477016) (lf 65424767508519) (lf 65424767508519)) (lf 6241755165) (lf 3490135))) (node (node (node (lf 11074084997) (lf 684626310882066448) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613777367054) (lf 109963242962996) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 130857453863016) (lf 117111478853765) (lf 117111478853765)) (lf 16040943819)) (node (node (lf 42333143932939) (lf 900803493189976088) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611234443) (lf 6789194527430081380360) (lf 11611234443) (lf 11611234443)) (lf 1062970472097464516) (lf 16577880247)) (node (node (lf 79724190736521) (lf 109961632350236) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719377) (lf 7969786155846221561878) (lf 3288719377) (lf 3288719377)) (lf 9076770979996205891734) (lf 3260711)) (node (node (lf 118207768879251) (lf 100060793061416) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 7969786163542802956324) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401457348696) (lf 3375473))) (node (node (node (lf 4764852231) (lf 711647912404434960) (lf 4764852231) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 954863182198456374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1035945575462789314) (lf 130307833233580)) (node (node (lf 95117487743109) (lf 7896026202248525037592) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 129751499767816) (lf 95119232770189) (lf 95119232770189)) (lf 7718232147) (lf 1693418338057388088)) (node (node (lf 1220629) (lf 6641602572536254922782) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 127554489745446) (lf 12282388627) (lf 12282388627)) (lf 5973385241) (lf 3522869)) (node (node (lf 7896026205551489900690) (lf 14227767336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825541145) (lf 8781442903887011250214) (lf 3825541145) (lf 3825541145)) (lf 1925315) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 98965710602256) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360903) (lf 117661435084876) (lf 100617059360903) (lf 100617059360903)) (lf 12101532535098123534344) (lf 1657385143260479536)) (node (node (lf 17043571204107) (lf 963853889584152600) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709976289488437388) (lf 96766553096206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 119311307530389) (lf 3547567)) (node (node (lf 117108257235091) (lf 900806793335734302) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 118759604551736) (lf 134702322573477) (lf 134702322573477)) (lf 778323) (lf 3293511)) (node (node (lf 84122774184073) (lf 112161729380396) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 134152230699056) (lf 4094074925) (lf 4094074925)) (lf 16443547845) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 13691805772) (lf 1597587) (lf 1597587)) (node (lf 1279072875734867980) (lf 11677581358) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1614019) (lf 8560262135479863541828) (lf 1614019) (lf 1614019)) (lf 860263)) (node (node (lf 1006739467) (lf 711652306692849688) (lf 1006739467) (lf 1006739467)) (node (lf 31338833158153) (lf 6493992579054663139336) (lf 31338833158153) (lf 31338833158153)) (lf 1679437) (lf 134705544077493)) (node (node (lf 783713206245908614) (lf 7895981168451274506268) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384971407) (lf 118757188632596) (lf 131403384971407) (lf 131403384971407)) (lf 103367511432038939215052822) (lf 3522845)) (node (node (lf 1237015) (lf 918829986595848232) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 130857453863016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 121510263619740) (lf 3375457))) (node (node (node (lf 13221601413) (lf 7822104113566684741648) (lf 13221601413) (lf 13221601413)) (node (lf 14899470486) (lf 963869282075787316) (lf 14899470486) (lf 14899470486)) (node (lf 7822338331541218279556) (lf 134156257230956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941613)) (node (node (lf 42333143965709) (lf 83569326489624) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 8707655911099364409352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8707854107422429315212) (lf 1112522164304265398)) (node (node (lf 792713258540826760) (lf 10469621788) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288670225) (lf 91270471270436) (lf 3288670225) (lf 3288670225)) (lf 53332287348821) (lf 3375405)) (node (node (lf 100615582834823) (lf 954873077803057192) (lf 100615582834823) (lf 100615582834823)) (node (lf 1107986675685179542) (lf 8560118002699601379364) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 193520556802136) (lf 3506545))) (node (node (node (lf 9597689991) (lf 900799095143464976) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 117659958689846) (lf 125906229502117) (lf 125906229502117)) (lf 1035945575395639430) (lf 1957999)) (node (node (lf 112711552868493) (lf 7896107267041817853976) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 6789068428839538032652) (lf 97318390243469) (lf 97318390243469)) (lf 14295916691) (lf 1958111)) (node (node (lf 46731190509587) (lf 95668115193886) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638464533) (lf 135251071254566) (lf 31339638464533) (lf 31339638464533)) (lf 119311441764553) (lf 3506487)) (node (node (lf 1253401) (lf 95669054717996) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 8707691956389057855526) (lf 12416622745) (lf 12416622745)) (lf 7047258149) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 109960827043856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 786510) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 128107668906181) (lf 1990771)) (node (node (lf 43433863553039) (lf 7379409283991684235292) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060967) (lf 118756785979406) (lf 61026184060967) (lf 61026184060967)) (lf 121510599237781) (lf 3326217)) (node (node (lf 86321931657349) (lf 954849988058923038) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 118760409858116) (lf 101716973625493) (lf 101716973625493)) (lf 1827037) (lf 3457357)) (node (node (lf 119307280507017) (lf 11543363628) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548461) (lf 9003056039848619868208) (lf 1548461) (lf 1548461)) (lf 7047274535) (lf 13087522846))))) (node (node (node (node (node (lf 1106053) (lf 900827139401121836) (lf 1106053) (lf 1106053)) (node (lf 119309428007049) (lf 117659287601196) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 134152767569976) (lf 4228309039) (lf 4228309039)) (lf 16040927463)) (node (node (lf 110510650499207) (lf 116557896908816) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 5460866824533992112136) (lf 22542605918217) (lf 22542605918217)) (lf 1044945627757707400) (lf 16443662515)) (node (node (lf 87420906365067) (lf 774704900767809564) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 130851414065166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 134704470204565) (lf 3408145)) (node (node (lf 117110136316053) (lf 116558836432926) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 1769560) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728715) (lf 3490127))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (node (lf 120958896808076) (lf 7527091336166825705524) (lf 120958896808076) (lf 120958896808076)) (node (lf 46734412161093) (lf 9002983994349209714758) (lf 46734412161093) (lf 46734412161093)) (lf 128108541542600)) (node (node (lf 11476787339) (lf 7822131139562495524888) (lf 11476787339) (lf 11476787339)) (node (lf 57727649128457) (lf 6494001586253917896712) (lf 57727649128457) (lf 57727649128457)) (lf 12249124504285601103884) (lf 2023543)) (node (node (lf 26939175854089) (lf 810733701276532764) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071953480082833550) (lf 108861718052886) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 119311441649815) (lf 3490079)) (node (node (lf 30238650327059) (lf 11677319208) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957911) (lf 6494001601647080685604) (lf 101717107957911) (lf 101717107957911)) (lf 6376054863) (lf 3514795))) (node (node (node (lf 1105927) (lf 7822122127965194256400) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 116560312827956) (lf 1351843) (lf 1351843)) (lf 47834058006599) (lf 7315693613)) (node (node (lf 86321394720907) (lf 94568200896536) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 7305793433487435923464) (lf 59926403915789) (lf 59926403915789)) (lf 12322848423038629232654) (lf 7986683961)) (node (node (lf 1543675923) (lf 10469769244) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 127554355527716) (lf 97318457409680) (lf 97318457409680)) (lf 53332287348761) (lf 3408175)) (node (node (lf 118209782145171) (lf 112156629106728) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 9003056033251550101540) (lf 3825655861) (lf 3825655861)) (lf 1876163) (lf 3277175))) (node (node (node (lf 11208351879) (lf 6715389541134645952528) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682161262724) (lf 7896161336625625464904) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 57730333745223) (lf 16040911023)) (node (node (lf 6346382602072256233604) (lf 112160387203096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 1146892) (lf 130304812884133) (lf 130304812884133)) (lf 64327403610181) (lf 3227907)) (node (node (lf 29138736029701) (lf 98966650126366) (lf 29138736029701) (lf 29138736029701)) (node (lf 93091568025198314593337380) (lf 127555160834096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 977398781112287384) (lf 3350935)) (node (node (lf 48929945329673) (lf 7527091331768779194412) (lf 48929945329673) (lf 48929945329673)) (node (lf 516139) (lf 9003056034351061729318) (lf 516139) (lf 516139)) (lf 15906709733) (lf 9664225296)))) (node (node (node (node (lf 1138823) (lf 12080021539) (lf 1138823) (lf 1138823)) (node (lf 7969822186296669536392) (lf 98967723868206) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548465) (lf 108864805060676) (lf 1548465) (lf 1548465)) (lf 16577847527)) (node (node (lf 110511187370117) (lf 6420169582758764707864) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128487) (lf 91268592222216) (lf 57727649128487) (lf 57727649128487)) (lf 1663051) (lf 2007157)) (node (node (lf 96217938927759) (lf 918820090991149084) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510375) (lf 108861583835156) (lf 97318524510375) (lf 97318524510375)) (lf 9002984002601856041108) (lf 3375385)) (node (node (lf 117110136283269) (lf 783720896249823272) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 1998964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510321741) (lf 3359063))) (node (node (node (lf 4630814725) (lf 1597536) (lf 4630814725) (lf 4630814725)) (node (lf 1288081172555022350) (lf 100067638165556) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 125907840344261) (lf 134154915053656) (lf 125907840344261) (lf 125907840344261)) (lf 1925227)) (node (node (lf 24740152582155) (lf 783709901133512728) (lf 24740152582155) (lf 24740152582155)) (node (lf 1400875) (lf 8560036922513145774088) (lf 1400875) (lf 1400875)) (lf 130306960629957) (lf 7986667575)) (node (node (lf 1225005488064806924) (lf 7822239228152575868956) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 3288719405) (lf 129752439291926) (lf 3288719405) (lf 3288719405)) (lf 9076798002144061571270) (lf 3309861)) (node (node (lf 47832447049751) (lf 98962489376808) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 8707610890496253411364) (lf 100617327796375) (lf 100617327796375)) (lf 14967038111) (lf 3342691))) (node (node (node (lf 4764803079) (lf 6715326490739862650896) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (lf 98531217821732469624815622) (lf 130307900154029)) (node (node (lf 112710479093899) (lf 810731502253277208) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318390292645) (lf 108860778528776) (lf 97318390292645) (lf 97318390292645)) (lf 5839167571) (lf 7047159865)) (node (node (lf 14161207443) (lf 900806791724859422) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 108862791794726) (lf 12282405043) (lf 12282405043)) (lf 6510288981) (lf 3522863)) (node (node (lf 118209782145159) (lf 6443089960) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339638497305) (lf 7969786164642314584102) (lf 31339638497305) (lf 31339638497305)) (lf 1892547) (lf 3449251))) (node (node (node (lf 13356032135) (lf 783705506442493968) (lf 13356032135) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 13422559304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729259970569) (lf 7449944113)) (node (node (lf 7527046286980775231620) (lf 7896161310237346398232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 129751768203276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 102762974726248130400632852) (lf 3350935)) (node (node (lf 83418980840614172431630340) (lf 819742000042917918) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 107764488110136) (lf 101716973740181) (lf 101716973740181)) (lf 778333) (lf 3342661)) (node (node (lf 10330573028832560988180) (lf 7896107278036934131756) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 127555160834096) (lf 1548459) (lf 1548459)) (lf 16443613413) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 13422362691) (lf 1204363) (lf 1204363)) (node (lf 1279055281468375052) (lf 109962840309806) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 581699) (lf 127556503011396) (lf 581699) (lf 581699)) (lf 16577781927)) (node (node (lf 900799099506311300) (lf 7895909108658213191704) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339370061861) (lf 118756383326216) (lf 31339370061861) (lf 31339370061861)) (lf 13758980235) (lf 7852433461)) (node (node (lf 711647915559436422) (lf 10469310492) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403519221903) (lf 6789194534027151147028) (lf 131403519221903) (lf 131403519221903)) (lf 65426780905495) (lf 3391773)) (node (node (lf 7822230218758660702340) (lf 94564442800168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 130856380121176) (lf 65424767508503) (lf 65424767508503)) (lf 14832804045) (lf 3359067))) (node (node (node (lf 13221568645) (lf 6346364587667236257808) (lf 13221568645) (lf 13221568645)) (node (lf 122606218043535) (lf 918833286473154612) (lf 122606218043535) (lf 122606218043535)) (node (lf 125907571875973) (lf 134155988795496) (lf 125907571875973) (lf 125907571875973)) (lf 16040943787)) (node (node (lf 15944059559941) (lf 83568118530072) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772000427) (lf 96766150443016) (lf 15772000427) (lf 15772000427)) (lf 990904631520952460) (lf 16577781975)) (node (node (lf 97316511015053) (lf 918820091125661724) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941055115281) (lf 118757322850326) (lf 26941055115281) (lf 26941055115281)) (lf 9076798002144061472918) (lf 3309863)) (node (node (lf 87421443301511) (lf 100062001020968) (lf 87421443301511) (lf 87421443301511)) (node (lf 828762948696850582) (lf 8560081973902582349860) (lf 828762948696850582) (lf 828762948696850582)) (lf 1585320401457348696) (lf 3441009))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 12214452278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 963880284776317062) (lf 1067481769849749676)) (node (node (lf 112709673787525) (lf 819738701508034584) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 8560262102494514708488) (lf 130303739125925) (lf 130303739125925)) (lf 5839151123) (lf 1693417238545760312)) (node (node (lf 15944596496403) (lf 94568603549726) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308953267) (lf 129753513033766) (lf 16308953267) (lf 16308953267)) (lf 6510288969) (lf 3359031)) (node (node (lf 7896026202252887867526) (lf 117654187327528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 9002803832771928522790) (lf 12416639157) (lf 12416639157)) (lf 1990851) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 819734302253563920) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 13690994764) (lf 127005875364007) (lf 127005875364007)) (lf 110514274869385) (lf 202317522370608)) (node (node (lf 43431850270731) (lf 117657945423896) (lf 43431850270731) (lf 43431850270731)) (node (lf 1433647) (lf 101164599672846) (lf 1433647) (lf 1433647)) (lf 134704470319301) (lf 3178761)) (node (node (lf 99516339626131) (lf 109961766567966) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 127555697705016) (lf 134702322573461) (lf 134702322573461)) (lf 778315) (lf 3342663)) (node (node (lf 101715094462613) (lf 954857684640317484) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 135251742343216) (lf 4094074909) (lf 4094074909)) (lf 16443547813) (lf 878297595452440606)))) (node (node (node (node (lf 7158066364012550996100) (lf 639043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 7896161322331974303790) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 9003056050843736145988) (lf 1630403) (lf 1630403)) (lf 860261)) (node (node (lf 9814001136676590682123) (lf 6346391613663047041048) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 57728185999397) (lf 7969732104954111623176) (lf 57728185999397) (lf 57728185999397)) (lf 42336231399437) (lf 134706416615636)) (node (node (lf 783713206178758790) (lf 94568469331996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 90170020102166) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415315) (lf 3359007)) (node (node (lf 17044108140563) (lf 95662746484776) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855638) (lf 134155988795496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1826911) (lf 3408225))) (node (node (node (lf 11074183301) (lf 7895891089861657165840) (lf 11074183301) (lf 11074183301)) (node (lf 14899470478) (lf 98962489589812) (lf 14899470478) (lf 14899470478)) (node (lf 8412634141899923931268) (lf 135255903092846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742797)) (node (node (lf 42334217707533) (lf 10200875032) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 9002803816279254106120) (lf 1417261) (lf 1417261)) (lf 1062970472097415308) (lf 7986913385)) (node (node (lf 79724123619464) (lf 7896161312436369653788) (lf 79724123619464) (lf 79724123619464)) (node (lf 11879702701) (lf 96768029491236) (lf 11879702701) (lf 11879702701)) (lf 5973401685) (lf 3391789)) (node (node (lf 118207768879239) (lf 963880277192015912) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107986125593821334) (lf 8707691955289546227748) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 106994141370981130044981282) (lf 3539313))) (node (node (node (lf 10134560903) (lf 79170072018960) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436549) (lf 12214599734) (lf 125906229436549) (lf 125906229436549)) (lf 1646665) (lf 7449960527)) (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 8559955859918876213260) (lf 130304007577765) (lf 130304007577765)) (lf 16309215443) (lf 16510730462)) (node (node (lf 46732801122323) (lf 7379508364282998194206) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864357) (lf 101166881374256) (lf 64325255864357) (lf 64325255864357)) (lf 119311441764505) (lf 3522871)) (node (node (lf 13745439023113) (lf 6715425585324827770924) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717040857240) (lf 127554489745446) (lf 101717040857240) (lf 101717040857240)) (lf 7315693605) (lf 878288798419763216))) (node (node (node (lf 79791760605869319544422404) (lf 918813494055895056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 963886874932985940) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 128106595131529) (lf 7986913395)) (node (node (lf 43432789794827) (lf 7526983236581629083676) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026184060943) (lf 127552879132686) (lf 61026184060943) (lf 61026184060943)) (lf 134704738771141) (lf 3358987)) (node (node (lf 99516339658901) (lf 963857187447881758) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 1622086) (lf 134702591025317) (lf 134702591025317)) (lf 1810643) (lf 3490125)) (node (node (lf 119309428007063) (lf 7896161321232462676012) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548445) (lf 118759604551736) (lf 1548445) (lf 1548445)) (lf 7449927751) (lf 109964249595944))))) (node (node (node (node (node (lf 1138821) (lf 13087637548) (lf 1138821) (lf 1138821)) (node (lf 828746454143238280) (lf 11543511084) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 135252279214136) (lf 4228309023) (lf 4228309023)) (lf 16577798375)) (node (node (lf 110511187370119) (lf 117657408552976) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 81372987424776) (lf 57727112241189) (lf 57727112241189)) (lf 8560262138234951729288) (lf 16577880243)) (node (node (lf 96216999387275) (lf 810733698323644444) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957880799342247591950) (lf 134149948997646) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 9003002018649834406084) (lf 3457297)) (node (node (lf 99516339626117) (lf 963857188119035934) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1900648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122060556353738) (lf 3539279))) (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (node (lf 990895282651824268) (lf 7822239241346715402292) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681079912863791333380) (lf 9003056051943247773766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638249700)) (node (node (lf 13624270987) (lf 711652310450946072) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999369) (lf 6789149491433807593480) (lf 57728185999369) (lf 57728185999369)) (lf 130305886871749) (lf 7986896951)) (node (node (lf 26939175837705) (lf 98966515908636) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071952929991475342) (lf 1228822) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 135804250415255) (lf 3522847)) (node (node (lf 47830836371475) (lf 819754091852234792) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669491) (lf 6789149506826970382372) (lf 135802102669491) (lf 135802102669491)) (lf 6376054815) (lf 3539297))) (node (node (node (lf 1006706695) (lf 85771570872336) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 117659824472116) (lf 1368227) (lf 1368227)) (lf 56630687948871) (lf 7315497005)) (node (node (lf 95117487743115) (lf 6715398552731947221016) (lf 95117487743115) (lf 95117487743115)) (node (lf 90671650296583557193433100) (lf 107761266884616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12322920488879339945998) (lf 7852597337)) (node (node (lf 10134659219) (lf 774706000279437342) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 129753378816036) (lf 1466419) (lf 1466419)) (lf 5973401673) (lf 3440943)) (node (node (lf 100615985488007) (lf 13690830888) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772715033) (lf 9003074047650059616292) (lf 31339772715033) (lf 31339772715033)) (lf 1876131) (lf 3375481))) (node (node (node (lf 13355835527) (lf 94567664025616) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 116561655005256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 48933166964745) (lf 131407344877742)) (node (node (lf 7526974222789667537028) (lf 954846689524039704) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 118756651761676) (lf 130303739076749) (lf 130303739076749)) (lf 64327135043605) (lf 3293443)) (node (node (lf 46732801155093) (lf 7527091324072197799966) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 129754184122416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311374647448) (lf 3547567)) (node (node (lf 48932092846101) (lf 7822239236948668891180) (lf 48932092846101) (lf 48932092846101)) (node (lf 417835) (lf 101166881374256) (lf 417835) (lf 417835)) (lf 16443580645) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (node (lf 972878684850667656) (lf 100067235512366) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1515697) (lf 7969885260326791331908) (lf 1515697) (lf 1515697)) (lf 16040911047)) (node (node (lf 110511187435657) (lf 6715317487938654404632) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833174537) (lf 96766150443016) (lf 31338833174537) (lf 31338833174537)) (lf 5302231115) (lf 7852679253)) (node (node (lf 96217938911371) (lf 85767141785628) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 1212436) (lf 97318524510351) (lf 97318524510351)) (lf 9003002017000365523092) (lf 3408153)) (node (node (lf 6641530511650192507012) (lf 900814488306286632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 2015350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510321693) (lf 3408215))) (node (node (node (lf 9463472261) (lf 5756068777307456864272) (lf 9463472261) (lf 9463472261)) (node (lf 1288081174635470870) (lf 7822320306140008218676) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 112713432342661) (lf 135254426697816) (lf 112713432342661) (lf 112713432342661)) (lf 16040960235)) (node (node (lf 42332338626571) (lf 810731499300388888) (lf 42332338626571) (lf 42332338626571)) (node (lf 3154485291) (lf 8707610875103090622472) (lf 3154485291) (lf 3154485291)) (lf 130305886822541) (lf 13798700558169410289718)) (node (node (lf 1225005488064806920) (lf 7896026204447548293148) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 26941189333009) (lf 8707601875600417259542) (lf 26941189333009) (lf 26941189333009)) (lf 8191327264458147414166) (lf 3326245)) (node (node (lf 87421443301523) (lf 12080021544) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418983) (lf 9002758795676143108132) (lf 135801968418983) (lf 135801968418983)) (lf 1826975) (lf 3195245))) (node (node (node (lf 1543626759) (lf 711647911196475408) (lf 1543626759) (lf 1543626759)) (node (lf 29140078370853) (lf 918834384776822838) (lf 29140078370853) (lf 29140078370853)) (lf 127008023060679) (lf 130307497500845)) (node (node (lf 112711552835723) (lf 98966247473176) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 7969885227341442498568) (lf 97318390292621) (lf 97318390292621)) (lf 7718215763) (lf 1693418338862825560)) (node (node (lf 14161436819) (lf 86867861372958) (lf 14161436819) (lf 14161436819)) (node (lf 12148170899) (lf 1359910) (lf 12148170899) (lf 12148170899)) (lf 53332287332377) (lf 3391797)) (node (node (lf 6715326495144419672198) (lf 639016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639465) (lf 8560081975002093977638) (lf 3825639465) (lf 3825639465)) (lf 1892515) (lf 3473785))) (node (node (node (lf 1122313) (lf 95667175669776) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 13690847308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 57730333745161) (lf 7315726385)) (node (node (lf 7527046286980976582788) (lf 954846690329395224) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707655931444491223180) (lf 82472901722126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 119311307530437) (lf 3449251)) (node (node (lf 86321931657363) (lf 100066161770526) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025331) (lf 108863999754296) (lf 134702591025331) (lf 134702591025331)) (lf 761939) (lf 3162439)) (node (node (lf 10330573028832560988168) (lf 109962706092076) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466539) (lf 129754184122416) (lf 1466539) (lf 1466539)) (lf 15906676933) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 1279072873654419468) (lf 112161863598126) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 614467) (lf 129755526299716) (lf 614467) (lf 614467)) (lf 15503777959)) (node (node (lf 900803498022609030) (lf 702645111196188696) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786647049) (lf 127552476479496) (lf 26940786647049) (lf 26940786647049)) (lf 15772246155) (lf 13724904574675183108148)) (node (node (lf 783705509597364358) (lf 6715389547731715719196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 96218744414351) (lf 9002803822876323872788) (lf 96218744414351) (lf 96218744414351)) (lf 103366625961301253300994070) (lf 3440925)) (node (node (lf 7822230220957683957892) (lf 11543085096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 134154915053656) (lf 65424633159703) (lf 65424633159703)) (lf 14832803997) (lf 3391835))) (node (node (node (lf 10000375941) (lf 6641512492847125954576) (lf 10000375941) (lf 10000375941)) (node (lf 10671538318) (lf 112162266251316) (lf 10671538318) (lf 10671538318)) (node (lf 125908377247941) (lf 135255500439656) (lf 125908377247941) (lf 125908377247941)) (lf 15772246187)) (node (node (lf 24740152582149) (lf 954846689523728408) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452171) (lf 7969786148149640167432) (lf 11745452171) (lf 11745452171)) (lf 1062962225558880396) (lf 16577781943)) (node (node (lf 97316511015049) (lf 112160655638556) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 129752439291926) (lf 3288703017) (lf 3288703017)) (lf 9076798001593970114710) (lf 3326247)) (node (node (lf 100615985504407) (lf 12214255656) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107986675685277862) (lf 8707655926492527198244) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 193520556818524) (lf 3457393))) (node (node (node (lf 4764917767) (lf 774698303698042896) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 116560447045686) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1035937878814244998) (lf 130307833036972)) (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 8707908112678497615880) (lf 130303739125901) (lf 130303739125901)) (lf 14430150867) (lf 2023663)) (node (node (lf 29138736029715) (lf 7379481342685233922078) (lf 29138736029715) (lf 29138736029715)) (node (lf 8929043885775664726162) (lf 130853024677926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510288921) (lf 3408183)) (node (node (lf 7896026205551489900678) (lf 14362001448) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 101166210285606) (lf 101717107974297) (lf 101717107974297)) (lf 8929278100447367282850) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 7822239221555506102288) (lf 40134926016521) (lf 40134926016521)) (node (lf 819750800901554310) (lf 14227767374) (lf 819750800901554310) (lf 819750800901554310)) (lf 119310502125705) (lf 202317522337840)) (node (node (lf 25840603766799) (lf 10201333784) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994343) (lf 108861181181966) (lf 34637904994343) (lf 34637904994343)) (lf 121510599237829) (lf 3211529)) (node (node (lf 117108525670547) (lf 7822338308443889827870) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 129754720993336) (lf 103916265447589) (lf 103916265447589)) (lf 680011) (lf 3457353)) (node (node (lf 119307280507029) (lf 963864884029276204) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094009373) (lf 8560262124484747264048) (lf 4094009373) (lf 4094009373)) (lf 15369543845) (lf 107212987547678)))) (node (node (node (node (lf 1089541) (lf 1597518) (lf 1089541) (lf 1089541)) (node (lf 103364630315148) (lf 116559910174766) (lf 103364630315148) (lf 103364630315148)) (node (lf 1663171) (lf 127556637229126) (lf 1663171) (lf 1663171)) (lf 860233)) (node (node (lf 9597722763) (lf 6641539518842936737816) (lf 9597722763) (lf 9597722763)) (node (lf 57727112224777) (lf 8560027915313891016712) (lf 57727112224777) (lf 57727112224777)) (lf 59928551661581) (lf 134706416615604)) (node (node (lf 1187857) (lf 7527055294175667142684) (lf 1187857) (lf 1187857)) (node (lf 792729753094504590) (lf 91269531746326) (lf 792729753094504590) (lf 792729753094504590)) (lf 119311441748119) (lf 3408159)) (node (node (lf 30238650343447) (lf 954858784151683112) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 134156257230956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6510338135) (lf 3440993))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (node (lf 122056462221454) (lf 12080234548) (lf 122056462221454) (lf 122056462221454)) (node (lf 8412670170696942895236) (lf 9003056061838852423768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742765)) (node (node (lf 24740957888517) (lf 6715389545532692463640) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055082509) (lf 101164197019656) (lf 26941055082509) (lf 26941055082509)) (lf 43435743043599) (lf 7986913369)) (node (node (lf 96766755192972) (lf 954848889352650780) (lf 96766755192972) (lf 96766755192972)) (node (lf 97318524526737) (lf 101166076067876) (lf 97318524526737) (lf 97318524526737)) (lf 48934106603545) (lf 3457325)) (node (node (lf 118209782161559) (lf 109957605818408) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 9002839860469435924516) (lf 1515577) (lf 1515577)) (lf 1892581) (lf 3391859))) (node (node (node (lf 11208302727) (lf 954842291477217296) (lf 11208302727) (lf 11208302727)) (node (lf 810742502000967812) (lf 7822338331533634011208) (lf 810742502000967812) (lf 810742502000967812)) (lf 48933166964805) (lf 7449927759)) (node (node (lf 112710479093893) (lf 918817892102406168) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511117) (lf 90169349013516) (lf 103915728511117) (lf 103915728511117)) (lf 14430134419) (lf 3162371)) (node (node (lf 15944596496389) (lf 7527082316872943042590) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325255864341) (lf 108863462883376) (lf 64325255864341) (lf 64325255864341)) (lf 119311441666201) (lf 3359035)) (node (node (lf 31337759301641) (lf 810742496161595436) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 129753513033766) (lf 516157) (lf 516157)) (lf 7852564549) (lf 878297594512916496))) (node (node (node (lf 79791760605869320014209030) (lf 112159850332176) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 117661971955796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128107668906121) (lf 13651122103080490516530)) (node (node (lf 43432789794823) (lf 7822131141761518780444) (lf 43432789794823) (lf 43432789794823)) (node (lf 61026049810447) (lf 130851414065166) (lf 61026049810447) (lf 61026049810447)) (lf 119311307415701) (lf 3522827)) (node (node (lf 117108525703317) (lf 86867861684254) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025301) (lf 118760544075846) (lf 134702591025301) (lf 134702591025301)) (lf 1810635) (lf 3359055)) (node (node (lf 101715094446217) (lf 954857685445673004) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 127555697705016) (lf 12685058221) (lf 12685058221)) (lf 7986798663) (lf 327715))))))
set_option maxRecDepth 524288 in
private def p25984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33f667e8cff168a0a6c5ba4cff853e0a9c59f4cfd952e2a4414e8a8a98cf091401c825e8d47051c0c746a18d46170c3504659802a033463346578cb2170432b473f8f721cfa67dc2af061133e62fb8266991f027c0724c358d021a7a602c6810be61a7a1d3c3a707e1300e05e8aec97ff051c0e8489397fe300c3348c008d8f1534449462b8d8e18ac61a46c78d8e323c61646c78d9a1b1c6024cf7828e065267ac09f01d133c664283f10d0e0d5a5f8cbef17e219a45f64c7798ee161a0bbc17719e109fe30a827e996332c411d47598f9a1d62679c41b0be611042cb8505044533c62cb822299df0bb417982b301cd33b604f80e699d713643454ce9813e0452174c2e917d9339e1b6818e99cb0924159801c8d8301343604bf3872609ba4d8c0110bad112e20a844a8f97105402c844c8f6f0d341f847b5848e18442eb476f8e621bd2395c61100be09ea378c8730d2a2212377c72b0fae1bda360c415089601ec339c76f0faa1bd227ac00f002a0452258c2b1063d0ba65f986bd17e900ae2f6865109ea00aa170c6050c4d00ae2f686510ca6312c346863b0cb60ba436d802b06520b841688c8507e21a1434e869f09f20dbc1a68c750bae181425885610ab614e437886730c4219d429c87b50dde1f2c45e83cb0d821b42339c6730f6a1bbc3e586d50d9e0f2c1e486ad11711bc64db86210ce61ed437787cb0daa0f4c46b44b1865214e425886f10ce6188430f89b08de31edc37887a11262297452a858f16dd12c625883c919c318845ba44b1865214e4258855d19c2338e30f89c099c319cc3da86ef0f961b3c360c6ad13ad12c645e83cb16e100ae2f686510962194c15e849b0d820ac416a86670b961814308869f06b220c45c38b410c3e00aa5b7c5a10b612d7e3ce85b48ed71bbc3e546e98c421b522edc621066209ac5e744278c420cc45f642518826109a015c2410bb6094439686e90ed62de457284130056109a41ec7d50edd20c6418883d16a60a045a2483d85320a3459d4831967a2d941438b488d8312c42f6865310621b02129c24104a520c62f682e507e21a141b9869e8d830fec17544b18db60ba42f68651095612c42c38b5f09e21a72341c83d107206b441842e98db617b432986510d820b8c25584b105ae0ba42c383f10d0610441b7869e8d831b5c2f686510ca62dbc2e58627171e2e1c3608b8499bf199c5c1c2b107e12dbe2f6869d0d3e16541ff84b50b0a14241bf837508220b441f844f58bda129c25686db0b0e1a0c27a869c96bf1a0c2c341238562029408940ef95ca048c57c40eb81d6001c0774b4d8b2a10ac25a4791880e067c11746e38812040411844a585620cf419144a1894215c425241998a321e443904193832600240cc4099848a00cc2fa837d04c9025e04c8005012d1b8637b80030dc61b82592c6330931046e035811a95ef0cf464547118f3e116e3e6871082371074295861308b50116024804b009a011c022812702362bdc5928b5f169a0c441238cd91702337c30a8b830d862dbc1d4827699bf33645c0824719b609fc5b783b30d862e0a08dc127023e01240258047008a107466f8aef163e2c8418886170236116c2d6823a99bf049c0258047008a2d8457c8b4f0622185c66c8cad19b62e1c1d98b7119bb1b0c5c74cdb848e0ea413e45018a02159a281c4f50a06161a66cc2470c1609ea66bc0a5062e044a66ac5e70c4d30de1aa83f0985f165425c4c29869a0eda603c03f03292ff66148bfd17fe1b046034c29985e30a43628c36985f1b343618c2e99a7051c0ea4cd189ae161a667c2b105d533362fb80410879332e34086ba8e5f05241f846ed8dda1cba662c30d07e1115620e84549977107422b4727883a3312379c7270b6e1bcc3d3471d99761c72664c7830e45331e13f86110c2a1b72662c61708ad330e30a827c9983091c13f4cbf8296073a65ec147039d1dfe3bf8cbb8fb61e6a65cc18902ee007265bc1730306007265ac5d10d3d310e2cb8c42996716542844cb182960fc2657c41d08b532b6123861704fd32ae26b850e8e771cec654c7db0efd329e340869c8ea71bcc3a94ca58c2e09f23c6c7db0f19328e38a879c8f071bc43c1473d8fb21cf23c9c7a50f251e46377879099431e4c3d2875a8f031d643e68780993f16641fe8224993b1dac3cc872c99370fec6414c4b8b32312a64cc7510f9a1c5a64bc621049e2ed264ac62f0ca5324e15883209923179c34f85cb0c49323e3648b728c572dd43658b908c5318a42df862a991b1bc43db4c8b87f61042644c3db189d321e06f8224990b092412583f099070ac41784c818c4219da63fc6bf0d7a2e4238ac7d90e2931f63528c7b8cb61b7263cc111047931de0a6823a8e9f1f643a74c75883e10842c34c738a7a13342764c71899a1462637c34d18db0ac41ff83f098d7054c0f64c69880205f41114c67844a0884200819498cb09ac5a44c6386920e72630c1850421317e0db823a98bb179c3124c5b8e521cc63ea873098b30ccc57941198232003408d474d8de61d323a4c7b90e91315e3d987438fb61d0a62ac1470039314e3ed871c8e4b1e943924c518ae2131a627c3f9082131361ff82ec9897038c624c4030449311e05c821b025a1c543ec8704988b16842db4c4382fe088a2ddc5d10b9208ec0dc81b70d7516e62dd856d0b71) (q (ReplayFast.packedGroup 6 0x36fa6e1c5a9020208ca6e0c2eb1b7f17c41324dbd8c420cec33c4dbb89ae14ba1cdc26b073536e624784c69b6f019400e4d9987e20d5c2e18d989b6b1e142d84db386fe1a82664ccc9098d36c62a185b89b5f058410c4dad871a0fbc1764dab8316088a278c4f10b0d36a60d1839c8ebf0d243af47878c1609e23a6c74d0f0d1dee3bd87189b4f184c22b4da58bea09826d1c76b0da9368606b82248e1f1c543874d9f85d6367615a86509b3717b434f8d998ba219426cbc3d5189d365601e825e9b2717ac1304d91825a363e38387229b1b012c233860300fa19cc2264d8b83e62ffa6c4c5eb1b0f00cc1314c5580c63152136c60304d91d260a48356800301f4022800087d30c243a483e88bbf019c69d44e789ce177a6aec0651ab934be2e58d2e9b0b00e413145f78bee01041314d73807a35ca6c1c5ad0479360600282649aff1a141ab4d7d8bd60b8221dc03b087535ee2fb8041088135e60518b249aef18d415d4d7586fa09926b9c5eb1ae30dec132425586ba09526b7c5e304a109562f082549adb17ac3134639892618e2380c34d0771185e30b827a81871c040614095806602526b5c5f504c935a62bd85309acf16fc1314d65836605426b1c5eb04c51bb63b686ed04a9358602e80908e6f1cdc2264d5f8bee099269ec03304bd32960308ca48eaf05f42008599044512f63ab839c896f12dc2bf84bc998318446604147828e34f45ff4d5d863a1eaa279c4fb09e5356e1ec841081430b5c31880a09ab316d437f879c9aaf155c2a188e89aab0d341c24d538c2a09ea282c505070d354615c85d69a9f14142204d4d8b9219426a5c6350143028415d4d498bca0b826a3c6211091351631088b49a170fb41124d05874a0752673c60f195d331e2d7823c990f05e40a845df8bbe104a081c2f904d9000e0018102988f00d42f4843c974f0d341c348db87fa088a3d8c34f02a11c0e3d88bbb174e0a345d840038e06000a3edc5950a121f662c284b48fab16bc11c47cd80be1eb23e2c49501511cd637387348f7f150c2ab88da8bf7014417c85fb04d91ee63b98d0c8eeb031400e47378eea1cdc13647b18f622ed41448baa8f630a441518ba48f5b0c4c3d5c61104f51ea630b84588f4b0fdc623402b8c5e00aa3d1c247198d1e6602c8d0a8f2f105468247678292339a12bc599190d0906120825684ab090412a4271848609c2226c415089909b6121826c8dcb1d9c372475d8ece1d7238dc7670e351c263b387088f0b1e943d1477d8f4a1e123b2c7a50ef91bae3b286ea8df71d9437d46e78f321b9a3bdc7b90ef51dde3dc87768e731ee439c47078f721c1a3a8c7cd0ea119fe3ec867e8dff1f6437f46fd8fb21bf23bcc7d90ef115e63ed8578813b1f6c04e47558fb61d523cac7b10f891b7e3ea86de8cff1efc33f45bd8f5a16f23b1c7ab0b791d863d485bc8af31e542bc46ff8f2e15e21f4c76307d11bf63b083e8813b1bf404e46e58dfe0272001c6e500051b7e36f80028dcf1b9c00146eb8dd6000a29ac5ed0a69112e2e8865280a7014c2254cff840a33fa686c0591a190e3e20e838e99f3091467c472b848e1caa592c41f16491b8e2d486e299b701a466d4cd780ca335a15dc249057509ee123827a84f3091c13c4499883e1262133c24504cd0996122826484c309141304263848a098a13bc24704ed10ee20d843a8883106c2204459883a11621abc24b06ad138621084e084bf091412f443d883610f21d9c069076534c63098d309a3b092468e4d2380ca348a656c06d1959333620d8ccc9a870fbc1db4d41803a173413d4d3f835e007269ec10500390bce2cb819485df0bbc1f682f288eb11d465d4d3b8c1e32ea1bcc5ef06f109f602f82470e56184418c827c8e6f1d9439b427d84fa34e61d183f09987024400381168767091c1d98cc28cb3166432c4d3789d21e263ce84298fb21e22209c413085134763188d1c84ff01a412383b304fd34d60338cae9a6718bc32844f389e6161a698c41d00d614ac22c47d78b2a142a22bc41d00c2115a3d7c7d70f5d10fe2f484ff087d1d7e3ed875f07d12fce3038bf28bfb11fc314444b8bfa13042254d2f8ba2199a696c0310125329620e860908f2115a288c24719491436286857d0a2134ae2f382e09a53165c1104d278c4e34962e0866697e72fcc35d4cd585ea0d12257c60719a90de620d803b095d0db61bc836d07e1348e1888cd89a430e941f84d0b882a0e5c6828d0d0ee7342c3b944af895e10f268fc52703a9347618782d1014a0aea68dc1bf041d0ebe1d783f09a33027c09a811697e7170c31340818bca189a03fc243009618045f9400180fe00040404d178c5e199a669c1f519a510fe20d843e9a2b181c3134d138bca343a688c2b907e109be1218601072e09ba21fc03f087d343e30586269a1b090c301826e88f7091c13e443f88f610fa16fc5af04750b3e16f82cf07e1342e3cc87348a43160c259451f8a42147c2c345358ca6174434e45338a66160429a472780da1c9a684c55d1a0f135c2984d058bfe145422646f98f321be267ac02f026633d23e1c69d06a21a82381c7c30e05340e0048005039d340600281d088a710742294cff88fe025a1c7c06708ad0e2e1c783eb071532960368ca483cb06e42d6853083af075c58581e516e5075e0f181e91621074e0eb800f03a5) (ReplayFast.packedGroup 6 0x3c1c52e4f1787de0e3278ac6b90db93c4e1f88edd8b5e3b7275ec6650cc63af2788c3d71da30d340db8db7077218547684f0f8cca0c84786c6151d213c2e3108b649d9f16bc7674f099446262c78380f70e7d3c1e4ec826b14453c1632d86a51d213c0e0fe823a9e03187c33c4eff837a11442994efd8afa161425d424b84963afa77dc58918d13be615a83f09a7f06d469f4eb981c63ae277bc0f1198d3bd61ff83f1070a09646724dcb835e372a779c44509893bc620482309ddf0cec6404eed869e31b2775c55f041d3b0e0888ec29dd32c047068bc89d1303dc2048e889da336dc0db8ed104f51cfe57a8e0d16951c6639f87189dcf046457a4ee5847a027c7524ee380d209ea770c5af18bd3b7e2cd85869dbb08f40528ea49db71a741c44ed982ea061c00e4ed7839208ea76ac62f05d93b4e24a8ea49da301943ea4ecf8f4601946634d258b7e3492766c1a303d93b2e15683f09d930fbc1f68d509d8f23cc0d688a69d8b0fbc1f683869d87043c00e4a59847631dc0ea496d91aa29640d0896c9d830d443454ebf869e007275ec3ff18da32141a885d69d7716542158e830a0d37de37184091bed3ae62cc82269d171adc7454eb782ea007275ac32116b60c8a759c493092a0aea758c6b70d6635466428d5107e13abe01c8d6296b7019423d4b5996a62d6c35e8b5881df03bc5b04ead8032045a755c3f106d60baa754c35107e13a9e2e185bf0d753a561ff8e949d4b08ec11e8063022d2f7e04884848af315e45ef4ea3802a0752750ca8f16923a7e02f82769d3b029415d4e9b81f216a41184e9984b20bba74bc42b0ac2143274ac2ed1d270dac1f84e918b5e1b72747c18b044d3a3633285d69d171acc2eb4cb98b2e32e231cc2b50c713a262d382309d0f100c07182f08f2f10043cb4e85835a169c1174e838b0a12ca72ac3ff0316038c1134e518802088a6ebce7b1bad06262cb81889c5b1684716477b87ee1dea6f4c58b1bd11966003865898e3167c6384e1589ae38526d7c5a71ca901e601180789a0b0fd46d74001804200023dfc14b1a09040e2aa87be80a301440814dab87ee39426b7c02d1add09b602c826c9b1701746c54da1880636823cbc5971b5517ee14685fa80af015c3cb4e8187fa310a133c5f104cd35fe1ba8d7e9a9f17cc6a74c4788fa311a67cc04119f139fe2c685b69ca3164c7284dff8b1e0fd42ab85b5194639321bccccd06f20baa65cc223044a027c65c41899bfe17c41328189044d39f62c88e1c85cf164c1734e7b81ae380273cc59f0b1e16d20ccc199045d39de1188d8f025d39d62008c429ce7169c0d0822e9ce30ce43d24c718a7631c26dbc1b7076912b61908323013e36da253c59904490b9e05d821a84cf00e417382668743129c2568586873f0e841f1839e9aff05246bf4d4f807e353a737c02d0bc6104a64ec063023909462f1825089cf178c01684e684a300b412844e789ce0d8437649b1805a178c1294843802626c241bc06f028509461288c9d04a520be417883702c6210a417c16b02ce20ba6ffc0391bfd39b62f28d491cd7345436e4e698d720ef2733c1bf041537fe2f882e704c50b7601982dc8c1b183433342dd85ba37fa6bac5f51ae9399601b80e49cc70c5408c4e6180d20ea413b4617800a04722bcc287168101b60368616893b12742bc4e5f8bfe396272ec6070db932d665a86529cb7157422c4e59809a11323dac62f0f69395e12c82ea9ca717d472940798092077403c4e218b4638826a0c2471a8139560d0822c9ca70df41304e518182086a3bdc58d0182086c3bd8de49c9f18cc2c34e4d8b1e36ba0e4c1c303920072725c5330a6e135c2b54e49856e0c8a6f2c58d1bc9391e19a8073026139162d681cb0475390e24584830c1232ba720c58f1c3938fe0db82369c7b16b40dc82389c7716b40dc823a9c73071c11b4e378b1e387471acca30b6938ce2d08e318b1e3874717cca30b6d38b607c8e2b846238a638e85b89c4f16e40968e258e121e9a711c33500ee04c2710c2311c3f1c742da4e158aba385270ec3f70172086a60acc1515a2118c60f453f899a14fc2764e1b82fa0e2a70cc0670a6d34a60bf8d289c0310047004e17866e3762704c6b91c1138560bf850894c306f410749ed93da191c5304e1381b20882708c69514cd383e30a8278992f137c0a84bbb849e0f3c3108c97081e2eea706c06504ed0c1619682af04d60c12705c2af02020c223d4cd310f520eda704c1bf077137ce1e78df28dd31a543744e079bc21b52702c62113810da61f9824f079e0da2701c341082138060be821e9bff17c41314dfd82021d36184874d098d325e19b8c969bf709cc1ee4233820208ca6fbcdf7061137e62f882609bef1c943a54df5894615d42d84df3866e093c16483e706c937c619086d7076d37be2c5854d0b6137b606c8c9e9bd70d046444de98a9a13b26f3c2af065a0b2a6f2c48f0945378e266853d0a3137863a987d29bbf09cc1da4ddd8b62376e3c287d09bb3188433c4dd78806035c10f816f02f636842bf8083003a33946e281370151374e0698dd29bab0ac419f83229ba7031c00e4423884612d26e8c7530f1508ce20385a7035a1ab4119839d1b9f1d643904dcd8c2209e26e5c4db02a137261428bce9b8f09cc085831e8e371c6c3c54dc581ae087c17882eb02f6))) (q (q (ReplayFast.packedGroup 6 0x3f4e6d28df918ce33e47e8cd951b093d767ae822e9f9f093c59e4db79b6e0c4471f4fcd8926194a110c0df04413f2e0b383669da7160c769453f82ce14fa7e4c2af07e61bf27e3c71f0e9e0d9a7e2ca750c8e281a7e1c2eb0c5e17c432840178c3e2e1a008c0170022044a7e0c6ad0a7a1b4275bc0bb1d6d3efe00a800f022d12a62ca85870952143a7dec69515011d7e202875e9d9b15247664fbb8d0a1a7a7dcc3f502c21d446824fb78d7234227dac68909be0d5a7d9c15306c50d961a48364927f059c49f43b986a60ee2136c41504d93ec60d081ec9f5f03e46d74fad8d221a4c2de4f7982d61a541b34ef78cc2131a75bc3331dee04b239ac3ef1ef109b602c873504d908ae203875518a60e64115826901e20c7a38bceb70e2d3eae26d84d906ad35de1f8831b863635da0b4c15902d21baa65ac5ed19693ea62f8830a9f4f0ac464182ed1f4b00e47d1c5eb04c9350e1868d42861700cc132430786160f941834fa1886e36127cfc5e70c4e172c34f4b0182322c027cec60b16b53e6e1fa859102d608627ccc63b1b793e5e018818e9f2b18ec1764e85880e3a127c9c5bf0d3d3e467078dcd0db93e3e0d783569f1b1c5410c4d5f8082357a3a8c7170ea20d8a6e7c1ad0b4e0e746e7822e9f17016c08b4f818012003c0484d6b85e20bb401c8d6a9e8f3d1c5ba4f4d807200dc1c24e8d8cc63a3278fceb11e3e03a278ec389007a0e1a765c323064201946744eb1801a001407441f38032002c07241238246281c19c81f3081e2d82750c439031a32ca6c2c5950976161428741f39d4207cc1fc841113b2331c18783f1069a29741e48b709a0710046c241f387f2340c1ea8d9713b207cc47b821587a62dc20f9c9d90c420ca41a68123140e20b47508d851e9a2514662834d1e660edc35b81f31d962dd410a85e71d613b2e7928d6d1e3907ce0f98e779ef600cc1c24d039316048c52e8d0307b63b2c7c08e7714f5340e52e83f90246281c208832913b2340c1e48f8b0eae29d432b864716ed3e2e52e898b02463d346c88a7a9a07276452e898b023e23dc7658d029b0b05f46c28e009f0f02ac7c34f898bd6179c1c54e778b5203e473b49878346067c4c34f8782a6089a6c7cd8f045517262e885c90d753e162ad84d71f0710ac6594f81940e0cd44ec47d38bda194a3aec75d0fa53de636b8f788493092412383209eff16ac36e4f7d88023a3c0c58d849ef70e142fa82629ef30c641db4f7789ae156c2ca842b0a0d364607c8d911d353dd62f286271ee717243294f71838e070400e4f6f9eda01a418f4e9b880e3a6a7b6c323063e3d5e308847a9d433a847ab4cd18b2a3342545ca97151a0a1c5454f6b800a045a7b4c5af1d4935de0528d769d973b2c47b4f679e5600bc00680e49ecb154c53e4f638e2a38726d4c6ad1b511c863908eb788b607b212bc797080216643ab82570cb23adc7284d858bea36141c245f5870a17d41c44f618802061c1c58039043d37de1578df69ebf314c6d74f5d8e42116c0f54ecb80e62762759ceb307e1085676582149eb7018c0e7421587ee0e1c1c4824d02a608527acc3d300e607c210ac71904293d5e08f812307f20d1420845778b4a32a43c684c70aee14627aac59509653d4e1e981ee9ea316b40e5823e9bef19846fb470b8d5a133429e81ad0a3105b6385816c8dc31b8403e47198e320b1a7a7c29d179d3d3650380b912893d2e2bd85089e933c745488b4b05262dd272ec5af18e937263028e5c976b03ec09641998b4e0662272cb8d09ca2de2387c70f03e12e962c88f4895372a6c5da8dc915712a6e54d8293053e2e9273bc4071ced3d260b182189e8f0a1c5a54f4580b6017c18f4f438376377a54dca9b050e2a927a0c1630a7d3c6e1ff82591e351ef61ff82590f7923561e483d311a93cfe00682769e7b02ec10b4f3b85420a941458bd89e7311ec02f8f3795262d840928af899b7336c5ad82369e6b11845664f33869a0ed22acc0750ab207ba798c23b00c608f2797c3ff030e037410f4f2d81223cac018821e96d32d24579830116d13cae01780909cd70b847354f2984d60f245e44f2787de0baa72ac5971ca9358630f86769a070f1c0cf8b231522340c6b04f259e4a0a6c1478b3a9e4b2a341418a8a9e3b3c74148828f152d3c765a982a715193c4e5c98b950cd22e42784c26b1e393bd61b883f09987016c6614ee987fe09640c383848e1301740ea412393b20cec77482b102460f6c20789d911ee01cc1ff811f0e122a3c636805f01220dac3dec02f05d51c2677482b102460f6c20789d911ee01cc649831f0cb603c4310812f0cee1c243de4ee982463a861ed83d5081e276447b807314463c1c1978ea082473ba46cb8f1313160cf451180f71dd20d344ec83ff023e188409183b507721adc13d806515fa0fc468782cd0bce3b12091c34d105a0ffc09183d311ee06c40dd83ff07e23bd40c08ce482472bd41f8806302453ba6789898b1e122bdc52e89d914463c1c07b832f07923ba2784cf1314ba276419e83c91e113c7e00481d49e273c4c1ff84109aa7017c6a94f139e3e0cf41a683ff023e3c4a78fc3ff1e3e1042791c323063e1844790c05f08f53c7e4ec833d1e0e29747678f1d87922d2a660c05f19813c6e06e82ea9d1f165c7474f19800a09da656ce0f195a09dc03485329e0f) (ReplayFast.packedGroup 6 0x106c60f8c1508c22b1e2348ac6983f107420d8c0d08da307a387cba502c61c3a843c5770f3616c2802d0050f3941c662f90708f4b163c3d25085850a2d02841c5a10b461fda840c5b31946393283fc5950a1d41f638e9048a0f7164438dc69518e513b67cd871b09d941e631d84baa0ef0cc454d507582a6236a834c3f920d141ce3338e909a3f006c00983ab1a3d41c62e685d51c761aea837c1fd0a6d384e2cc8e129b9f0d241e286ad1b9d41b65dc8baf05162a8a835c08f042141a61a683d507110ed61a683d50769415e6d58f25994616e21aecb9716e60d745a14d719e4a415a095c19b03ba08fc078812a9937191c5744115822a12923e1c9070f85304619e8c9a8f8735c420e841b0902205a237c65105dd0146160805088d704cc17744678f86119c237846b18212b2e2d5858688cb117c2328aca95ab168c2038ad4a0cf0d0c2084d71883a419c6b84b1182c62c42833c45d1e6b17342e2862488db11b479a4acd88be2b32260c4c10ce141961a08d9699031984488c3311901241e2e685c50c4d18c62c28f548c5f18bc3188322915f059c0b0891083c726ac4838163115d077e024802503be0a6c03e407f80460a3c03f876f03c53d2e26b8f4b1b75418e5a18b63052e2a52830cb63152a049457d505f87fa32e26b8cb85170e11945be4c5b8c42187c4df4413805a104a0f1c04d03c601f24d8cf81032909b601e8d7080ff0a3c03f4243848609b23dcc7b90f950146301828100a2316c4d8409580be025282ec64710fd416e1fe821e8fb316543ec850e96772a2c14f8293167541660b18717174937de0808df68ddf067c3c883c30e41095637782548097012c145807a9d5f0b6c75747cb8c061f2a82bcb3f16960a1454850558b2a12ea829c3fd1085141e2c2857f0a0d41468288aa115860a0c5575051a0a20a6c1478baca0a32ef41428bdaa09f1654283504d80be09ea42bc85700ea22aa825c0db06860bba824c5570b71411e3c485b2a08b067c2038f16a08718841e486d4a08316bc663823b035e3b0a81fc675207b32343d0503b9fb61f461278b408f271e4c3e84cc98202332281cc59f0a8616d281bc3f5043133660328cd89b0309e413b85bf1b0140d612f8261000a16fc23d470b8b4e1c2a79ec5931e79372e0b98dca9c9b0fd472644ad804a2d02124c249095937ce1f98df29b8b100c6e2414780c6051a3d4c06b0f512ade14c828117b92a7654e8ab6a0670fdc10d4d6582e235925e5cab5050a2f2a7fac0f71fe921a60348bfe8d170d4434c868a909721a44254ef181ee3bc27ffcd4f1d890396006800501c92b567ff85b6959f1e742db49d1876614b24dec9d1137614ec4de49d18a9615044e84ac98f862b245678ad4999b16142bf8ccd0a1d40c62c2857f0a1540be1fb8218a05b005400480e8a057127c57250298ac21222813c485083610b42eb50258b1a271a811c0a507e140862c78846a03f163c499501b87de0d3475a4f3b80120d3c0bc8f7a9d1f10047474c8789b6321a675c07503dd308e5478b6505262d2260dc35119d52a9e76c8222954b2a9c5524c0f99fa22ca3e1c7c31836118c6114acf88c22b3a3e1c46908da303a2f9c5f30f85359626f8d6495833e245604bcd956a0a3c5e54bb38bce17ac1c349838a8615344c14ac184c6406a093c12716c12ade5d98bcd050a2ada553cf3b15820a341518aa695833cec556828915812ea6200824b07120e1c1228ed8953b2ea4555828115392ea614b828b175140762cc84b2a0373dec3e1838aa0331424285869b08793336666838aa02f168c379822c81db3d3407650158aaa29aa7afcf5f0f35404e06a801c990f0d3c6434e1f8be2361a6b2c34f1ac921ae2d18e1f045921a64348e8510d540467a680e6a01f2e1c5c686c916e140362c7858d126d33ae34c8ceaa017163443f43838bee14241c185068227001c002811289e313e42784d319d2234c411d50098b1e162c4a0500797222d441488b72a00b1c546d55003967e0b145bb4dad87fe36b2800c1810085048657c812115c93a4e2ab8e92824304845494fff8e3a08ba78bc5a31c3e08ba749c5430a9a23b21bbc3771d2522ce2ab85551165049e572812715252ae61f783ed07192a9655c8bc9179e0a9c5524ab99e2e2ae41488ab29e2f0a4c1478be899df17ac2f38cef05de0bb401b8f169ffb16344bc4ffb88023afe6428ebf07e12d5e17e82f916ad3fe62e585bf0d3922962ab854d1149386e3e18e1a894f15344c240d981b2129a45bc54d116d3fde2db871d04613fd62048e20873710141cd4ff38b1a162c53849778a9a25da7f8cb29152a0774588468187121a0476dc5f51db53fbe2ab86d29d4700347514fed8b2e36827f5c00f000a065a7f4c2f1007a36fa7edc5f71bf2319c25b4fbd8a9206843908e72837706ec13983ba930f319c6ca821e87470fc41d1831e92db261c4b64ec79f7a292270ac5971c29210e2cb82248023004442185d6930f261c76343b187623f6a7b5c0071ed53f9e0fc823a9fcb001c00281149fc7099400785c306ad1c267c087089fc300cc0484fdf802a003c0894fdd85062d02421c8430032044a7edc14b0d0f1a1c1ab4dcf880e373a7ecc2771d3e01a410342218b3205ec1104ed78b5a3b5a75cc4031d7108ae0cf822a9faf18ec7d3493f82c224fa7eac5ad1a0d)) (q (ReplayFast.packedGroup 6 0x21c00e4a8d813e00dc00549078bee387c25b48af883e3e8222ac06708a920b625b8cf9168120a62c585b4903f13342cf851690371edc35d400b80163152409c00b20bd204600590409017002c76b480780162a9a402c00b1751092e005824a8ffb002c75f47fb80163fea3fbc00b1db11fd60058f708fe7002c69f47ed80163a3212bc00b04ad1f9e0058ec28fc3002c75e47df801635423eec00b1d911ed60058e8a8eeb002c65c4249801609223b6c00b0f69072600581c88ed3002c65b47038016374a37dc00b1bad051e00581468db3002c67245d78016175a00ec00b00391b263148b8088eb018423a46559b4e14ba2eaca370c8e278a2e6c5e50ca517163058f20893f058c10b441f8016032480943af801603443ba41e3915e078a0f9c00b0be21ed208ac0091a01015e6158aeb093e304a026cc23009a2a5c1458b52809b0a941468a8c8037043471f40198b5a1082008c0f1083d002e008800b00310046008804d105a16242c78da10fe5002e0268011068617342e2800b003632243138265213900664168019210600643fd882d0b6e1e6c62981f30fda155c822811501e2015c2d586dd0d72204208ac04d03e6129484440578fda36bc4144019809a00441a183fb082220b40f9908d1d2216bc02b823b1a3e07cc40f880b0fda19842ab8b94802300443f34013867601cc09740118022331c0f980111d2200640098eac803301341fd81f30b9a004c15884f9075e11ea008c04d03e6004c00c8115002220b440587ed0ff6207c2ab84091c59174e1ea8c288af3155c3e140118022006e02681f30b9a006c19e82b1102e3ad200dc01b0026002c00c8d408023015c0f9804d09f2202c0f9804d09f2174c2e685c50baa004432a81f30af22bfa32ac7dd01ee1fda2bcc661103d13e619e8c92883f2d5c5b4441d81ae0baa20dc19f15a9104e38a879d20910ba61fb8ba4852b0f54380427d9ec61e7203dc70300f60a5414c828117b101ee40d82831e9d015e0f98e910b5e41c2029c5431c6d0136026908b08361074029808f120e1212029c0570ba6171420f841b05d2424a026c80721162f7c02b827d2116117424d81f30b8a1074005841b16f22df45c58413023e35bc01687690eda20f437d805315f204cc09a8a9316c2013419b807a84fb106c13e84b68903155c2da40e987fa356a02bc4810ba6171432a901d00ae07cc20e841b184230e460b8c3108c203a43ef841d1842106c60b84610b8a006c009800b00320d046a082630af21ff2074c813100a002c00c80e918061f82240cf3500af171400580570827098c5a040578836107448384810ba6171432a845d03e6006c009841f0baa40746108c39182e30c42f186c918761a74271856109f2156c27884131cba1b643b481d1174220f402b8b368d931b24600840f0fbf19b45f747dd8fba1f7c07c87f48fbb040407d87dc904b0a5c14082991559206e5e4828717d1205e1ec8af6900715ec29b47c39e4a3932128c2c104a1189614c8b408843043411e427d8ba6171432941f3a12e09f40f986db0c4a20b43e18539084220942dc879d0e2a1f9c4038e7d0fe518962cd8c748843423c41681f304fa402484b85d30b8a194c36d86d70f8614e420e841b084218942b385b90ff614dc3ce819b096e1c5478b80ab07be086c3f946258b8a173420e841b214607cc36d86d70f8617342e2841d084218942b1853703f6307c40b41f384fa425c3e186db03e6423c63a87f30b2a16244168539100e206c3fd85a3200a16c20f9d0970ba61714329882d0f8614e432d81f31006407440387e7067240fa80ec8070c8e206a401c41f0836415213ed0970ba6171420f841b04fa0ba6329901c84fb0ff484b87c3083a002c210801904fa0ba42b585630b56200c074821f03ee2ade36b853690070ff42e985cd0cce16ac3e1841d0842380c36b906e85d3165c7408c750b5615a213ed09f21420ba413e909085d3174c2e683410ccd09f620e841b0b9a1714313848507fa09f4005909704c62d042ea869d0dae0ba455b8802a147023c85250a1a12e1f0c005801901d20ff42e685c5083a106c3138bdf090a080410f509d9062200a84bd09d212e427e2cb86db18e9425e84b85d30b8a19443e184030ba61734333833d05620fc4850856b0b8a427c5ef50a1803617546ad8c8906ad427e20180d70686087c177826d21214276850909f213a17342e2841d0836422c85190a58c4e1212851c3fb0562171400584b102660bac57b837704c912c61fd84b0a11717342e286252116205a850c5d30b9a199a84fd09d0ba6173419f8666a11f174c2e6908e97bf17342e2841d0026002c20d8bdea13b1fcc2e985cd0cce002c00c909d01ce0ac42e985c507f60cf432882f0a13b1f9c2e985cd0cce1f0c29c85c50baa0cf4416909d0b2a1a74401862706761b5c174509d8b1e207c62287a1191a1e7438a841f083639743fd8e2d07be086c05588031f3212ea815cb7920562e2281fd03f0b712f7e3138bde896312c413e8af6a13738bc6d5509987ee0b0c10d5097883e106c2cc80e309691dee323877aa12b0cf425850938ba6171420d81f30ca612da848c3fd08211f2e0cd8ad48e6f2d3c30180590e6d1dce3b987caa11f199c846c10d198d42062c79080a117107420d8b7916fa11845c35089903e1b8c4054c1f883a) (ReplayFast.packedGroup 6 0x39c407c8a789c7f3a4c2b38b62945338fc443492f925e3414514426993ae0cec039904907a618843d08739191a3a2c1548677140a09a432d84f89c7f23d44c48a211c0f41f42e74db78aae3882567c34d1b6d21a63108369079e381a415c29510d2174a413cf2f1c02027c3f6481587f61edc1ea876904b63b123fcc25f1b4a38fa3f5c98716791f968028e7e8c2710bc721411b8c26046a28bcaeb0fc905fe56787f90fd620ac71d88150fd60b7c0cd8e3b02fe20ac2c788270b3e145a3f5c82b0fd6155c415905502fe20ac2c78fb69a171ae414a4acf82fe20ac2c785a31a162b3a08dccaf0236019c3ea4e158d661b72709c4dd1d81106674884d70b5e1062705c6610812382a0bfc17f1055208e2d690411b051fc62d6823f839208fa20ac4d708563e0c241818302e6114400e841f092a2d320bfc7f1082a05fc41140df819a037c00e48238a9a208a6e5c42b0a0e12d20bfc41502fe20562a1882682ff372c29c88151c2a10cc0bf81bd0366007426b85970b56161c0518d28902b155440a417f9c2a05fc2d58d091b763afc1044dcb8aae1faa6accc431a520fac06880c51b95178e7098599044205bc2f1481d993e2a3446d44178d1a41a220ac82b0fe2105420b47e58b56135c0e48e91083308fc7ea85370ab6177a20ac58b104620743f284151ef9105e20c84171ab241562d0881ca0832a3411d441581f210543c187a10b71409e7728c9e8f63137c0e181750f61105620a84170b421312812c77916bd372e6e5901d0fda08da811d01d046d178e80e8237047a06d42f187eca03b0424082801ca0271ed411b4ffb8fda0b7a71cc1091c713ede20c84171ab13e861f780a88fcb16343f24f7d8ff23dc62d78f628bc7160c2f14f6387fa1dd27afc80111b53d3e135839e90330d0c6cb47e5903237b43f24f358c7602ac60845178832105428b4b57998e177c5ab4f1f8e06007421c8508871f14bc309838e9de71a545cb4ef1844608946bc84f285cb1a54172478f869a0f5c70445179a161e3c28b4ed98d72341a76bc08f04113b3635c85329d9301cc1e681f09d870fe43db4ebf8c2611d2747c2d306ed062e747818b08023df416983849c8f048c44449c38b72389472349939386191c4c94ebd81f208b4756c71d1b613a366518d3e9a17105c20c86fe8bc70ebc68580a8805b00b42f14e8b8672323439c87070c4201cc72383d31b7a0b141554e6f9d223dfc08a4cb782720adc0544843803a063c0ca80cb10852bfe0fe83ab07b909161228afe951b09145464a97848a2a5a575c24515d522be12288ae864709141914c85848a32da3bac2450ee90ebe12283ae883f091420f400b848a002a409c245102520461228810901709144054807848a201a3fbc245204d1fd612287f68fe709143fa47ed848a1fca3f3c2450fd9095e12282568f6b09143f34769848a1ed20e4c24503911c0e12287688df7091438146ed848a1bea0a3c245028d175e12285d6803b091400e45e39cde178c376426f80aa09ba5eacbb917aa0a1c5fd48018af608ea122c801190a091273ec6ad171d397609b8cc681b3100406c4c85881a3212179c2f3043d39661ff87b69c7f17dc01e850c93a314444e843ad84b2092a0a2c3ad07e1026e0a2804f0dbd000e027809b0005325e1a98c969c3f018c70f425583be0a6c12a4e1fa046045a6fbc009000a07526e2ce4d19462ab24e5c5a10b3e272a6d4c5ab1b5131de73d8dc4903f14ec40f45918b5e31da24fc591093d375e0b5907a9ba70cb46fb4da9837e3eda185c5eb061518e6326863894b33cc452c4da79d463c7a403c401100d34c61e58da898f70f2c7664b698b4a3bca5abc5af1a612bc65b489d715e225445ab88610b16274c2c789151d0222f44e78b8181f23d7c6d84b6995e225445ab88610b1e24542c589d30ada15c474088bd0b56273c07c85570b7238b43cd8407195226dc26386b918f52d5e812858f1bda245257fc2df1702331a578c58b13a620042c7891507fa2d5a339c6730f351076201841c802300445b48aff05f62bc26b7c5a30de71bcc2e74d51865603ec3d24d418f3a39fa69fc3f505cd2c161808b8a95d304043308b0495c7150473c4adf8cc21d32161c28105322f92160c2bf15d20b0c56f82c115c5347e1b085d49a03168c3c84b538a921ab436845538aa64162414c54f10512cee29385688b9f168c77845c7a0da2cec5ea82851579091e5e2828d175d09162e785c7048e091431388309623153c5884b3b852e0a045584a8b96762a2c5a982851689339607c812c857f0b0c5a382bf16cd0b0e16282c3167933261628b44997342145a7432385620c8c20183f106a60d540f980cb01ba007265bc7e7198d31d63048d3498c741744334c5580e60cec0984c238f0a1d6a3b6c3230eda0c7a566c0e71ed92b1628884f888cf04bc71285b688cb119c5648acd08ca2b12073c00d000a039a60fc1ad078a1ab42038c6298270d341eb838898071694600c44509912fbe0d085451e2d2f7e265850e97b3043411b4bc99c4a04ba5d4c5450b692e06082800a96af16bc3bac23d1e621dd259bc59f10512bae35a86b10bad2ab62a28e7883e70ac418f8c8303e60baa553c51508e51c86390822e8ce7314c37144ed99921b8a172c59102d613b216ac2d505ca0fc2025c6031cb219cc0254a97811a)))) (q (q (ReplayFast.packedGroup 6 0x1b627d2c99d01f2252278cc55704d937062d58f149afb35e46be855b0b36147a6bec489090617a41704d7b83ce35f466ecb4f1fba2dc255aca9316c20a2c5a747f19af63ffa27dce3b1c8a0f7420844f787b63e9203fc07f0c522e1c5b0833b19c50a8e7a88f190fe1025615182a7156901fe207862916e22e1c04a81191ed616b471d8f31047639140488e0d15262d3c3668b851b8215ac292852709ee13ec5be8b8f08da01fc58740958c522e1c2078cdd19c62e1c5b881e7053a02545a04cdd881e2dc409082e3171219a45c586d719b943b60bb868e8127135c28490eb0125142601a80310a1143ae02e80611b75404617885f10ca1195632a8d68992f071464b4d9f8dae14ca01ccc1100720bb25e6c0f71b3d2afe2e0826495532afc5e682a115513d1e5c88b51051a2d8a5eecb411e8e0a741418bdc9b8316b411d880b014e147a543c33d05620fec6e08c1083cf2e1c5b88291169d075e0eb8a871522079c54a4435886a0bba6a6c5bf1a992b162ef8ac498732dc4549828f169d30c614d8b4097e330c45f84c3387de0acc808462f85620fec60885f10c5e1942618cc33186219b461c4c338cd619bc6194d9f81f2286a177cd9f05dd43a62c688e49fbf16e43cd8c5312b6168c3c88a0e95530a24554426d915a35bc44d419585d617c413641139fbe044c0ca45f185e217c41754f2d80ba3cb2873c4d7216d439661b85d69f6b3ed41f850e38b1a285a852c2b321491c460b3854f0e2216ca870c7530f4d437e0e18356a1bb04047fb43958d9e0e5436a46738ce63112741c57d1d05436e0c28f848c731b5c31c504f8d36413a86cc4d70a5a01ac68345738ae637ba86bc54d128143562b58b848c7318e457550d38aaa24ca262c5a1091e1312868c7150f3a37ba85fc6b9077536e632d8db8907733a41c7c0e11075079666381b90b5a0e3c0f24039807233b2230cb7d170e11842348b79006a2a4a438c433090d21162d185b4907742fc067801c905f20bc422883b02c221c2427c5a30b42213a5ebc4030d1e1b640bd8226957f2afc5eb828b17cd433e2d08db8a19b0bc4177803d0db1337e2df85c30b820d5c66f4ff78b463fda865c633014e1262361c6c3170d432650d90c781f2256a326cd5d0c9943162a688849ad315f46b450c38a9a155c41d464d869a0ef22ebc64f0c9a175a85fd0bf003943062c58884982b3e8c606cd5f090d2b1e5e485b888db30542368ac7181942f606590bc9c4b16e471281309c9f393c31c504f886e413a85fc6d90f8942f606e81c88aff15fc0544c938e4e177c64950bb819642c60de90b08d1f032c34750b9837a14bc030820891cf155c2a688e6a16f100c2be84df1892088c06e81949dff16b411e823b03861ed2707c55f1dfd0e6e1e4839a9b9b37347078f7ea16b196c3528f7ea16739b47d350b183660072857c79f1b470f3c3108da2a15b06cc0b7820a94c3157c53050ab8db20fc2530c01d152e2982854c5a11bdd429e2d08a290efe37ba6cec2eb05de17946ce50a5819602a42bf8c48a04b40946f250a3879209ac310906ea143003c00281949d931f9c76549b1806226c2388c7111d913d963148bfc91e73a4c7b288f2a1073a4c5c249fd8aa21a5436a46a78a9a27f2347c0dd003919fe32384a28b7b011437044cf82b61bac2de868f099e1a9c33f42cb817a191c1654ef38cc233ea155c3d100e6188476482ab1d7f0d8436a4b0b8d462c2a514c5a101f61d863308db88de7221c3b08a83110e1bcc5028a291286163c7388ebf01e23bca514c88704d21bcc54189d71d0229fc2a68a050b721e846468dbd0c8e29cc3ab8a47079e28a2779ccc713112b861fa821a904f153477946f3a1062a0c44386f31896250c2c78a21104e35bc4c4482784d2288477089d714b63b3c13583c91692103c5a546f39506221c413898914e61bcc8418a208de7168c2c686f2904f420c134888714e6275c5108827128602ec2d78ee1198e296c706826b1dca2b8284fd0551021112e2e1844aa13b0cf415883fb18220bac2f8826d1abe143284bc0e719d1424e6cd8d6aa11f10bc25b508b8442204206fc0df193d42262e8835692fb168c4be5085867a3222841c33d16c141f63738762a0f7311438e8e9aa0e318841e786d4a0df2d2c3c38b74a0db35c48368f4885b30b3416c83f0904f0fec4138268a0db17ac735482785be06bc2d78f31198e3b8482a88270db23b941f8905b0e92417e34385d18b961744839505d82fa082a82ac17b01ba416a3b0c33b13ad05fe3ca8760813705fc04d400382fe000a370c17f0dc13eb60bf8fac82d305fc0b446eb82fe1baa36fc17f0dbd1d8e0bf87628b7b05fc2de476182fe1d82373c17f0dcd410630f86d29a430fec1588d2115ed23b62a588eca0633bb463781d4a00b1da47484fd58b4224e27dbc5a114f109a61348a829f331a845cb4f7d8b4223a2762c42b0ad240c240dcea9103509a6134888711ea16bc7cc85571efa291c2bc89431ec63b127bed0490f4232347be8a051d16275a7bec2b1067a313c7be8e949f33221c13488f514420ccc82487a10e0e331c078812f00e6275a514ca4713ae0ff45028987049e28a459e4f7d9f32275a762ca470d4229fc2b38ef29d83163c4a1497d8b4225f2134c269150528a62078b3e84d328a4443826911e93afe4a18a050b1e) (q (ReplayFast.packedGroup 6 0x153446c419588060652165c33905951be62ca8dca8d9b100c876438187023bd2365c3db20b9095629d8b3683170fbc0c54025804a0952362c0210de51abe19e8c4e8cf72bdc158833d07f63aaa321c3cb16a518ce0808db68bf7163c2c6891e8a57096c626417f8cfa190c31e817f0d5d14a60a08b8b19822d3a26ec58d0b162382227c66106a90e9e06980c710150d563238354847f16b43d883a701a2031480e823e874f16b43d88187203a08f20c3c401030e087a1aac32d0ce90b8e654876085b70abc196874c83e716b422785290a56161c74886330ccd024659f8cf916d901567f18f6c8043024416d881701220b6c8428e3b067a0ac41fd85ab004207cc7f284f5150e033c76590b10dae015426e83548043008471d83fb01222bdc842833d0562424c5c686f10aba3a041d3909c85b70b6c2fd8091067a313c3cb83d507f60b8c33d82b106ee0bac1d3d09715990b8e04882db067a313c1ea82b11e1e31b474a836f074e02045c68b8f0d7a2e1a16dc2e30d7216ac04885fb05b63484312c55b1a0d10660e586b908310b8e17180908c031b5c75a45fb8042180442785fb2186430443085b50f423234312467b867a313c1ea82b11d2a0e9c32787e11efd1896048833d189e0f541588b6106ee3a541d38b410c763dfc14c865b0ce11806048833d0bf6313c1ea82b1004216b477f8c791e1e1ef423d8ab510c117ee01084e58d421bc45c642a39c1a0a8a136c26d009910c63788b968123024401085ab09ca15740f485fb10c2079c6e486270bd610c42f383a319ba07fc28645fb90f615545c244e5804202442d588610bf6157c0f48b8503ce372431385e90bce139444241e783ce103c14645fb8c5221ec258c623170d024625880908bbf2e1c3128b60896301b401085ab1b9a3c5435c86111dc6392c2998323052a156c35090b7096114265b18b5105162a52048c3fb0b56180433d84d70bf6177c2ad8ab521d602447f08f2b0a1220c42ca8d9c8bf719ec30085ab081e17ec836855b21d63f8466e467b8c0216ac01083fb218619ec20885dd0d8a33fc146cb87169e0a345b046c58c022ad433dc021218618042d5840f0bf641b45c2847f03cd180601088608bf718a404b8f488bbf18a404b804c8bbb2d445b18f47050237246b68b4285473d4479f82a28a430fec2d58dcd1e2a1ae43088ee304f60e3c3338295000a2afa273c687215512c6417819309610e3e1c7866689631bc458944ad8cc2433a0caceb901c606521d1ccb915250e4e36c82ea871f0ad476a42719c9614b4032c19b0a723c5a02ac2b106ae0fc2010c02100aa09c40f98e3b067a0ac41fd838f09f2019467485f10c723dfa1c7c02100aa09c40f9831d210a38ec19e82b107f616ac36b8fe5150e033c85883551f6a0f641dd43558a6e14c42af8c9283e74254252833d07f60e4c1ec82731c120d541a9838f03e50e4e19e84a5212a184415883930bae13747b68511037a0c8a1c9c33d094a421415883fb18220bb40708f6d04ca003c66f4271804209c440b805484e3008419e8055210a38ec15883fb1f6a09c47f28a8719da032c7658ce92162019c191c5ab156d09c619e84a5212a184479c41e3867a4254139832280730cf415883fb00710156010833d04e201542d58f150d7219946cb83fb15ee42cc6258e4507220ac42898b83186e0b6c1d18d390fce175c22e8fe50be235ac3b38ce91eee3d14228804d16b222f43dc81e3161909c602a802107f60cf457b827105620b8c74a83771d52193c76482ea85c70f7457b427185623bfc0708eab07b901562d58021067a0ac41fd80551e2a1ae47618c370fce17c457b83791c8a0b6c6908b8f1a7233a4033845d164e42cc5a78f4516fa01343cc405587f6008419e8b8305620bd42898af705c60de427a8393164e0e9c5c78f7f063a2d3c02a83970c0209c439987950d5e19ec33e835706de2e321d3c6d70d6a3ad21c9c063197d0de619e84a509623cda171caf707f62e0c2d5833d056208ec7878eff05c63a541bb836d1e5e0dbc80d87bd19b61b5c1758b41161e2e3455a8b8f06f202046be852518fd0de65ab862906f211b42738b7885c70cf41fd84fa85b72bdc19e82b107f60e9c69083a31a72392c2ef84f88513259434a898484db3f8441842538d72174a0f4c06d195a06fc76641df8d020a5203fc9491a02266202fc557116d008603f845d00be04642d68e3b19863b9411d8e45024e3834207906d0a262a4c5b88ae5169e00840ef8b850a4a149c5be8b8f07261ee20efc51303d236343628b7d0a562e3a02fc05f03bd03be2bd852080bf0fec12980ef1e6e2d84017805f169e0a241368b7080bf017c74f8d5b012109b6140828d16822e1c2f58e8f04c9094e2078b7104a609b42d58f151efe3a7c35a8cdd1ada079a136c7cd1af5094e0908a9305b630c20efcd8315e201fc1fd851315f2077c0778f3716c2094c6ad8e9f169e0be47d2425388ba3c647958b8500be018423f8b4f16fa2e1c3b985fa83bf360c578845d081e2dc40ef82530abe2e1436686cb0d8a2e1c5c684af171d094e5b8845d0a2609b478c83cb170a156c23b847f16fa403c3dc8ff9209a2d3a0efcaf9057a144c0908a9305b60b8c02384ad16822e242ee82530e521cb441e86f900fa077c0f48b27170a14942938b7d1cbe2e3a0a8c3ef02a2) (ReplayFast.packedGroup 6 0x1f944f548df8b4616342ff85570b6a1e7438a8dab13c605166e08d0b04a60fe418c814482ff00fc0bf83fb068216342ff88df0d5e0efc01f82b10b4616342ab90450b6a26dc2d587a10f3e1884646876b1fde1b5447cc6a50d1a1b74709865b0fce19c412d8f9491bf106c516417f98de05fa2ffc5a31bfd05fe2ab83910b46163428985b50f361e743d0879f19521c54646876b1a0a28fc406848f1b8226bc32d83d30c42130c7f786d50ce217fc0bf44818b1a1202460c6210ce121f637d85f0907b16842478ade8f2b40f42d8451d93f62804330851d21511d9e1a184fa85b710142d0848f0cc20b6a3b2c3f7018219fe323867e860b0c14488474186623762182cc57060919fe33f87411bcd0c1620283048e57135c2cb90531af22b2a382c32d055e102424786611bf919fe2c687850eca37d2334c5550b6110761fe80d7083a3fa482d463399460ba22bac661171514a643e89f1126a09f4824451f88123fdc6b7810110f900fe01f8a17007e147c2948d8301e215b42b88a6f0cc2131c3c187a10b72155c87445298ada15c4537866109da3ff228fc03f11ca155c01f851f0a5229bc2d085b50f3e116c6c185ad0476066c7228a51079607bc0378767138d14a601f89788a3f102428f90dd11bd147e204863314dd07160559052807f071428f803f017a232c32390490f3a1de46f28a1a807f071401f886e8a3f071401f802113b507162c6803f038a35bc28f832b017a14a423085ad047a03c409687050e0e1de43d085b70aea19fa294c0bd065616346b78e2701e203ec6c189808a3f16340e28d6f004223144aa85ab066641242ab87a10f3e1c1c22d851f198e03c411d8e45025a066c4f580ab079614a228fceb7123907ce2ab854d118107160108c63014620fc19690490f42323433c862110c1028e010886680ff16e43ce8715009736ac423403f80960ff401f807f12b616b46c18105047608fc3ba81c90386034482d8c0701460d0c32b902a8147012c03f803f07fa19a44ad404b814601fc01f895b0b5a08ec6c181050392022c722845d023e07cc76788cb038a166c28f804a838b232c7228ecf0b5a08ec6c181050392022c22e811f0ab6012e2ab801f1b0603c428985b916c62a545a885090f36012c4ce8ca9098900fe03f81c50686195c0f9872b0b5a360c7988105047634640e4902b007e416a395c34305f907ce1a18657065201fc05181f30b5a360c7988e45020a08ec68c8137039240ac3b384330b36017c28f8b8483e707cc23085b883e71e8464689510f7a37620e2c1f307fa0714334c23f09f507160f9807f038a22947f685dd8cae0bf63de8b88838b071403f85b90f3632a44c0866105fa433a0f9c07f03e611846c180f10aae23ac290c5a11cfe198428ec79b1952433a230c557115107ce0e2807f0146117408f85130b5611846c181051d9e08ec0e4801f011614742cd81f30a3e2d8c5a88a9500962dfa28fc5270a3e2c947bf451d8ab62e12230c5ab0b7225446e685dd0f2a14820e2c07f1c8a16ac6e086b90cb607142dc879b1952260432d872b219d071629c88a509ae14b433484430b42123c73f877f098501fe230807f0aae232a03fc4610b1a147403f834308c2232c6e086b911f2103c32b89a516e22e241e685d480ff11842c685a30b6e1e6c6298229014607142d58dcd00fe1774146879588fe2ad2343c58d0a3907162308dc10cb616342d185b70f3632a40518a1b091e433c26180f108861a1c0e681c50f2a0ebc09f47958d72370447c87988d0f1ae46e082950a660c8c3cc855b0afa137c1fe822511b642841d744618b4616342db879b18a61024117819b1fee1b8c23085390d0e32b447385ab1a0e2d3c36b8b048d0f14e447385ab1db111862d1858d0b6e1e6c62986e30f2a11842c6883c88c30d0c2d1858d0b6e1e6c62986e31b82196c34389fa85fb2d8417e84608f2b1e542c685a30b6e1e6c62986e31079247e1ee9090907b295482288ea8f2b16342048ff71b821cae0788b6102820be43958b4e8d0f1e8464683548cd3155c451452998d6416a28ec8cb208a283a230c0f10a522d82151c93b11d615e451f427191320f4449340a3814614e43968629116609c46e681e684e3135c2d586b91b82436469d852c814716ac13883fd05460ff42d58dc10dba2e142b58797014510665ca8b630cda2e42151cb850ad6165c77840a38ad614742cb81771596089434380a30f2a1262138c5b90f3632a42d590d50c5209c45c284190546360c5ab823b03ce03c4082852703923a44230865b219e26e2138c6290cd21b5c138840f171e1b0e3618b7084e319a431490d509ae16e41388dcd0a4316340f38b4f16c2254429082f705f23fda290c79b18a601fe03f88ca84e31b5c32d86290b1a23e43cc827103ce2d3c5b0895105ee0be471042718b561634290806d04e220f247cc3d504a61c04470c6111dc519a631488e10686195c5c58b870cd22e22470c8f91b82373447048f99b82373431485b90f36314c46581e700fd14a617c852891c32d845c582fb169d22de454884f92ca1f0c481483d8b721e84646835512a623e43e1889c905f2a3c58481dd16411f8632388c48f7b191c4aa47b18c8e27aa3ccc8cb12461f0c5064271881209c23cac63707e11dce2d08e7e8ecf3834399cab5081e30e2396c5570aaa))) (q (q (ReplayFast.packedGroup 6 0x314c6d7885509cb16bc7b184e4863f07c400c8525063e423451d431f8a8a167c4af858d0a8a167c2da879b18a60ac41fd833d109e36bc078831f0c5e09cc37d8353170514964a18579148d07c60f88525077e24041e9886092030d0c848452583e2240429249618fe60b7a480c3bf07f6419c51d45258032258429241f1920200644f281f10b1a15142cf85b5157e16bc4378a0910c12afe00c89e5156f215441bc2a910dd07c62c685450b3e16d43cf845b01ae0d0c82d8153106e07c24f2c88701ae0d0c8298e3f14420cc44eb4901803224044b089e5147716342cf85450b6a1e7438a88731c9a211a4f2c9010a8a16342cf85b50f3e116c51d449f899a127c0b189e494770d0c16f8e39033607040f786fb106d258644385af07f60d0c66382df1c72104408281c1074a0ea41d587f30df63be474886670b7e37241778033009a275a480c5251202151442749018b1a151415487988a4b14944be84808a4b1e6c3ce8c530e2a14944b08e4d120114962d1858d0aae14943718a259272341451d4a098f3e1dac3d08c8d0c42244463e8fee93e30adc3db46e582a62482121c79701eb159c5c2403f834600fa057c243015e03d437242ab86760aaa4f2c49d09d526e614a85d3022a01a45ff8f7a933b0a542e9806903a12646431891c84eb09d427c495f908e4204439492983461ab428c49218a8a3ec20e6c1cd0f41243606b8da10686416c2bd90911e62334c11d473786620f4c5f345298b1a106c52d45259412420449043c7920234144b04397821a3dbc5ec42a988122fba0a2cca318890066051801911c900fe03983c703dd006601f8145003216b405182f50a260aa47b1823d10fe08ec2ab80f10b722e143d0856b0a4e1494383845d0dba2df4009831d0e6d0aa601f80a3028a0064010900d125214a472285a1188a1e843cf873908b61dac1548e311d162432154c9e513220f2c2ab833b0c4201cc7f782a9072e07ba494c01910fd051605189790146051443f802120921e844948e8b138d24a682487a10e0e27c407c80131321051601f8145126a028c4bc85a31252155c2dc879b18a61e4452849298682365c1fe87eb93e628dc4e3824f066e1faa0a2c0a312f2028c01f85a3201a16dc3cd8c530f2229440a289370af228da47ec3371f9d11865128e4d125109f647e8d0512bd052613e85b88147028c0a48460814726740a480210146331c07889b90cae270e3238b88937300842d68f6303e608ec5c285b90a4e27ec3cd86dd0b4232a46dc499d8146052472280210b5a26744a9c0f101d6195c3bd8953123a27ec2d08e7f0f361e743d08ca90eaa1c5438390cf0cb6219c36e80bb05ce3cf41e586a507be0f84095839c933b331c05149538aae16e43ce87151b56218c423477b93d629543bd89309293195c2514863817a326a420c8411a0a218a0a4c0a30b5a108401f40a38292028c454487d90fa1f9a395c337049e2eda0e2c1c51bc90526051814908c3008432b87e11711052605181490cae00fc1a087e116ce231419b88bc829316342d1803f0b6e1e84646879d126a0d0423081490d5e3bb43bc82b1068219ec05580d30492196c74a863b1bca351433841498b1a168c2db879d0e2a235c44c88cf080e2b840a48ff688c316342db879d0e2a1e6c654803f1b8231bc32d88990546233c24784c715c2052607880ab0c5d028e39580a3029202f423089c312a105260a4802101461cac82487a1191a1ef46de89468e57028c0a488548147168c2c680a30b6e1e6c62987910f4232343ce87790e5602f432383391bca19d432d8dc114a91cae0a480210146168c2c685b70f3632a439585a30b1a16dc3cd8c530f2227aa395cdc10cb627ec07c90ce814705242d1858d0b6e1e8464680a30c8e1bd670b88608947318c5c442898dbe1bd20bbc107021600720a4c14902ee00fc3958289114a0d0449a90910b1a1ef44c085a1091e16c43ce8779094602ac82d836d056e1fd4374c10b027d0a2601f814902ee1ba41a0872b126a42441df88a50b1a26042d085b10f3a1d3c144896f12ca26144aa834907e63f2a395c79712911ba601f8341126a365c2c68dc10e5622943de89810b4216c43ce873d0e9e0a244a889651be62552337c6a10f7a0a245cf417782ee168c01f8149126a16342ab90450b6a27ac4db87a10f6207366468e1682ef168c01f8341029242441df8d9711f205dc2c686570aae1a842da87a10f3e32343b581cd13c617544d7833716cd07360e686e90d2a2dac36a866f173d1ba64e986471c2d07364cb86e9140105de1a0817704e60734085831f07de39a24a4c3412122135c2cb905302ee2b2c0628dfb02162c94192493586820ac4209841c91f30d046cb82b1083905de1fe905302ee0eba209c0d70cf505fe6828dab13c5052601f8149120605fc4aa84131b5505fe15883fb02fe0d042c6846112de26042d583cb188a22dc3d0879f191a1dac4a88621208623e47f7417f82fe25543bd898082ff05fc2d08980922f1f944aa417f98de37fc4b241498b1a168c0bf8149126a155c82285b5122e1e843238c8d1c2e242249ac91d1b82191c2ab865b207e0cdc48a41498b46163401f814911bf106c498414987f60d046e08e7f1276196c3cd8ca9219e03c484a862f04e61bec5c18149192d05fe01f817f11be168c2c68557208a) (ReplayFast.packedGroup 6 0xde62a2859f0b661e6c6548a2885fb16342a2859f0b661e6c6548a290f310a8e2c6811f0d8a15142cf85b30f3a1c543cd8ca905ce28a4491424387f6096c1ea8ba683e316bc08f86c50b3e16342a285b3143620dc4e7407f80fe012a0e2c0190de501fe03f8657023e006437982fd0b1a15142cf85b30f3a1cf43cd8c5317de3ebc1f283df059627ea076c0731ea501fe03f811f0d8a151400c824300fe047c362854507f600645c2856720a61b3407681c515ee37ec27c41c58b1a15142cf85b30f36314c08f811915f20a8c0e240ed8b2e1b6c778407f80fe047c36280ed15f20de40f882a381f6431a0f8c58d0a8a167c2d9879b18a607164c08e89143503b67f2811919da19ea03fc11f0b1a1b142a2859f0b661e7438a879b18a6213c5f78daf07be03e4173893a80af16342d887a1191a191c70b89508097012c02b81c503e2151400c807f198e1e5c32b80f1054501fe0f88545003203b403f886681db16bc1fc908d198e0b7c798810501da37dc3fe8e9d063f0c6c1c340ed998e041432b82df211a16bc1fc834d07aa1edc3f980ed1d3a0c6c78e8e6f0b8218dc8158503194d07c600c8887211a331c07881f114f107160258057038a151400c831f0cae0e143de87970ace2e4a1c2c31f0cae16342a2859f0b6a1e84646801903420aa41c28c630dea219a1c2c7970ace2e4c59481d31b2e0f541a08b7307a6191c4c6431f8b3e0c7c48b8902863f16342a2859f0b6a1e6c6298e850ef616342a2859f0b6a1e84646879d0e2a0c7c6d58384863f16345f783df0a8a167c2da879f0ed61e7438a891d132e086431083d302a6105c36a42f99b56276a0e2c04b00ae163400c81c50f2e195c4c48e930ace41145c989930f620f541e98b72838b25f473f879d0e2a28146d589428097015c0258019038a16bc6638f630cae03c474982a38ace2e4c631908d0c8e14744ed41c592920ff432b82a305f2380c1df858d0b3e15142da879d0ef20c7c33787bd038a260218fc58d0b3e15142da879f08b6195c00c892102a6236c2cb856717261754323816714010be62c6859f0a8a16d43d08c8d05f2276c3238e1713490be62c682a912aa113c4c042a3803225f473f87a1191a28143238e1713ad012e02b858d00320a8c443859f0a8a16d43ce871500962102151c2a30b1a00648468cc701e20be42cf854504f216d217cccc701e2423418f42a380ae0064151858d0a8a167c2da87a1191a1e7438a82f9123a0e163238e1712290be62c6817e854716344c485a31cfe1e7438a82a285ef16340bf893a854705fc4a142798f3632a4151879884830b7c6638df7028e087a02bc05704820bda137c06f20d909b66658e9084830ffc00c826d0052221c2a282410b5e331c3cb8f2f05be3cc42b38ea3001640c43fd824b043e3b3c16982cf16a22d0c71f828110c109062c688870a8a167c2da87a1191a1e743bc879b18a60ffc120884b05623bb419e86af06ee3a5478d82eb0c760924055865b1bca2d04338903f05322172120c5450b3e16d43cf876b0552213435683cb1a8e3fba014c3ff06b20af400c83430826243406b87971202074c10f8e931c7e159c1bd837f15ce2d0c5cb8b2905de367401485e10b7e3a9c5c8824104f22e3c14c872916a21cc4137426d87fe006417c838504da0ac419e86af1e1e31b41bb8e9505d6406c6a480e710c211ec418426d80320be41c28ecf0b5e09b4207886105be1c24836426d9d9e09b21c3c5c91d2109b643085af070e3cc4136438787fe37240408cef0c4d0e161e3888685f30ffc2c6801906860e142cf85450b6a1e6c3cf8ca908b60be42d7908d1d9e331c16f84111e6203c40cd83bf0f7e07bc77c806f070e01344d284ad139d0e1e2d78dc917e641ca17cc385068600640e982f9070e068c59343878b1a15142cf85b50f3a1c543cd8c5312de2fbc6d783df01e218bc055821b11bd0be61c282f912de068c00c81d3164d0e1600c8387211a0e121c3c019070e155c2dc879b1952288453c8cc701e212b21c3c019070b14a44c442f780ae0bdc1c38385126a13941e3c8550a8a16348228878870b0e1c51d908d0b1a167c2a285b50f3a1c543cd8c53067a0e145f790451b5e0f7c078862f0156086c49843878032221c846897d126a163473f879b0f3a314c38a892f0f220f1a17bc05700320e1c17b84810a8a163455b85af1ec6159c3508430890316342a2859f0b6a1e7c22d83fb1202243406b83bf043e054c49081ed034625ba1c3c05700320bdc2c685450b3e16d43cd8ca905f20e14663879901e20a8e3b082a2870b151445b42f98b1a1514154868685ef0fec2c6888706860e1448680d71b42087c2bd8597214223cc2b38e3f0f462d447ef82f705f23fdc4c443858a52262466380f1063f0c7c3ce8fb709010c7e2c68715144a07c62908a2080af07c4637805685a306340bc87f32045096e1ff87b705660d3477c825b04b21da43f98e910c9a1f5202bc1f1069a0ffc1ea831f00ae240477483f1056625842928854859b0ffc1a683f105663be41ea8ee9102a201414a80691851015e0f8831f10320ffc1ea8545069a00643db8c330e6e0b441668387070a14046a78056906f0f4c504473787aa21bc39b88608a4b163441b431f83e2006440c888683e3163400c81f1063e23e40f1888701e2167c2a285b50f36)) (q (ReplayFast.packedGroup 6 0xa9c557466f97c60a3c56b465d8cba19bc14d829d15ad19be561829f181119765de8bc3054e2a82191c62f0646093c5034323946a0c8c4b1462f932a27144a789a305a6273230dcc0915860a4c5ed402596ee2a645968b9f004a2d1a30bc06b03a1001e00386168c23022c042801c8c1b034c74c4135826a331a304c6bd171d180e6fb86a288d3076c234420b8416081c04785628bc337844fe45d38686356a136c66704d917263f688008aeb39dc103456f820e3922227c41f089d12b631083cf0959154e4d68349136914a60478561042114963108c088a430f541a68bb30c4e343c30385d28a3b1f24369450187ee191c06087610e76379a272c3f7043240cc0a980ab1aaa17dc25b44cf8d2a05ac7cd8c9906d112b65f48d931761128619b8f0a893f103c8374481833e0f2c2a944698a9223ca09ec08f027911866eb8dd1070d11562a3904086970d2c26744539a5e3852227c4b7097210e424a801c889b023c775435187de0d443b644498e060822218c2f7040d105e19f82b118ed0e1619f82b107090f8619f82b119060bac7d4813a878f06f40d986fa873f1e041ce43978d5a0f240d6870b19423d3a1c3c3f51ef10e1600d839686f3020c00e432f869a340a191c9e114160b4c51e431f8ac6082a17ecc290e02238436e42f782e2060400e42898cbe19747d6427d8cb609f4191407983520a2403c42d7922222f2169c5a90e0905960b28452855712947658fe5150d0a8e06087191b5509f622184c284e32e3c128cb910d7a2e5a0b2c4550c1e1c9c192412b8916182424140f58c36187c22640af88062e0a01fc5770f3500a60b28d048047096c1fc8019004609a42a280f5009600a42d7803f198e1e5c16f812b1e62159c7518df7001611743fd824b20b6369c16782d305ae38fc1c68b430e122e4c679906304a22dea01fc019004609a42a280f500964034057879f08b6294443f803f138d00a600c802304d203d40258a5104fa1514014854504e1066618f82ba805315bc0cc8ffc8047008c12d80f5009600643cb80290aae159c5398a5103462ca40e98ea31bee16bc6638421048a40740a582f68047047c07a804b003229cc15185af0842331c16f80f1033629441e5804b01ea1514528900d015e1e7c3b5845b0f361e343aa859f03de07b401186ad073e146c7f7860308d20a4c360899b0cc215da151d00d0032012c07a8a730a8a2944138d04512f1096e138825b0b5e3d8c151425b8032096c37980f5009628dc4bc8dcf14a1096e07a801904b609c416f8ea305550bde1fe905b07e20b4615d8d4b070d0aae66385af01ea0064151859714b2432c1c3849884fb068c0d0896684b7096c07a801903a6012c539859f0a8a25e40d082a30b2e368446d865702a62cb42ea86ef14a1096e07a804b003240345398545015e1e7438a827d208a11820c3c073065e2b1a07ac0f50b5e096c66383fd1ec60a8c1a683d51d8602944b08f4d030d0a8e00c85670096155c3508b9714e21a5451b40f584b60a8c1ea82ab0a8a10043db8019031603d2155c04b0553006453942a384b6012c00c8a7305523ff40d08a370a8a167c1e882a30b120ff46d088db0fd6054c1a087210812438a154c0af0f3e116c3cd8c530a8a25e40d082a91b5e03c4155887f01da271a155c3fd142e078c1a087ea8547402c75e8a6e84f3111c224907c84b74034025801914e602bc3ce827904e224dc1fc87b70b5e10a438a825b0482108450b8cc714de0c6c2ba425b87f21edc637824304b60acc346815318e629c41688edc84f3403400c804b14e609c449b83d507f202bc3ce8715009625e41548a1718de380c1204271a01a00640258a73015e1e7438a82711a0a28da138c04b126d066620386ad033109064f98e1d10fd05fe15b801c82cb05841e8871682af116c49040af8b3e2ea203fc40301ae0902025c07f0b5e012c00c81570a8a0a8c0b280af0096047c03f85af12a608f20b2c58d009602bc0ab85450b3e16cc3ce816502fe0f5476186350e6a07c630686670c22174a0b2c04b015e01fc2d781570a8a047c075858d0b3e16cc3ce87151d22385432b86b702ca05fc1fc83d51d860d343ee85f502a63cf44c8417f8cae047c07587150b1a05fc4c841658096047c03f815702ca3b7476141658b1a1514025859f0b661e7438a80af05ee1e6407d827882af047c0e2412b803215a45c240e79d4a0acc72c8ea2815f012c08f86c50a8a01fc2d7801905460fec03f81f117060d1c025811f00320cf415882f50b1a1b142a2859f0b661e7c22d87a10e0e1e7421487790e2a1e6c2d782ab025602bc357837705d6039c81882de815f16342a2859f0b661e7c22d879b0f1a1d543d3893b091e24c44938271034600fc63d86ad1a620e7c0b281570a360f94057412b867a0ac43aa80bb05ce3cf469f849f02560f7c17e86af077e3a541bb8ceb03de18ec5a08073005a128217ecd3114590aae2c6811f0d8a15142cf85b30f3e1dac22d87a10e721c1c3ce87150b5e31bc17e89150556249a17ec0bb1e7a34fc09580ed135d096e1fd825a83e3012c08f86c50a8a01fc2d7801903e20a8e7b180f483e3012c03f81f10546248c2c6811f06f21b12151c11f0d8a0a8c2a2859f0b1a0f841ef83fb0b661e7438a879b0eaa3cf40a982fd070a34c4507825b84b60f546aa43858b1a) (ReplayFast.packedGroup 6 0x4d41a1853901ea0fc408d830304ba01041b982ad1cd612142b187d9201a195c30d846d13da167c2d88a4d0d5a0532181c38b200213f42f942ad84ba01047358251890a11b44e0411b8236339c74840f5998e16bc74e831b0b763a42000c07f1c7603d41ed8ee1198e0b7c11c86f30336000481080f10a860944310878510f109462a1859f10b21c1442e400199123b841ed86f30b3e0b7c0cd8cc701e20ca476782390b5e076c75280a7000209442c7846700de31842b084f10c52403a128c54304a22bc418289308003150c2cf900920721e6c3a18ca908ce389c037906d139e19842bb8c03060e132435680010ede3432128c5430b3e0dbc1d385b1048b1e846468c80829b0f2413584050f361e7c3a187550ed60e6c36983e7068e0c0c1c482a51e063f9c55540f580fe039e1a28c8880b319842d0854d1bde1e6c3d08743195232343b084c9207e0c1c4888677098e016430e861f01ea12443dc8771080a1ebc779864a80ff16bc0738cc705be3cc40788105033609141ff82590686365c2088ecf00fe37dc0ea8cd30f7e1ff40a68ef9055a094424484f31132163c31c85390206150c6ab8f8311a6238c45c8405066220f231cc6390c420cc45e7826b11ad18e638c88b511721c1445844f39d26159c45e862106622fda244c5af17e61ec4748425185be16bc79881d5029a334c1df8df700fe3b3c1a1819b0046036c12885950b0e0fa41368d751b92412c1d087db028614e403784890b1e20c40f789cb08b61e7c2da44898c761a3416f819b06de00ac74886a50da21f3c64689150cc22302128ce930ace2d445b182fb172a1b5c33387b1171e3fe412843a786de1684489870512110dbe4958939121e0c16310878484b3331c0828019074e202c1a1860d0c9e18e47488d2f0c1a0064327825907fe0bac1f78305031a00ac1c643058d3a0e340188142848b331c08282df0b5e091418283f903320d341ea8ec31b2e14843f98f1d05fa0aec31b8e5d0236170465384f30a06122423288dc860b091432688c511d6235c45e866106090916663810505be16bc1b7802307f206641a683d51d86365c3f98eb31e3a0bf415d8d1d0b8204d46178ca68333331c08285af1e620b7c6fb8199048a092c7bd436f998e04142d78f3105be00640e1880b083e0fe43a6859519a2135c0c684391d66143c1b9836f00863974208474d8c9a08fc16f819b198e03c42ced0090e9a16743308c450f3a1e843cf8715191a116c3ca891113a51e562a7816305d207b41e589ea8b3b239c4fd8a770b3a29523a6c55712761684330877d0e961eec3ca832d0e9a24c23f5c32d0cc216842028ef30f7b1df43a547a78cc20cb481f43e98b0a0fa20e4c1c90faa321c80e47858d5a0f247a7875d0da516761e5859c89e713c42799068830f231439d889881cf16bc0c3802101cd0fa62ca8ec50a1d0cae07d84c6830f1e8c2d78cc705be3b747528ec3014e3a8c00c8cd1030e430c41f83f91dba0fc41a38ec30b5e3b94433832b081e0ddc16083b91d221a943de432b90ce0abc66380f107f210441948879108e101444183f70cc20fa20c3c785198e03c419581f3030e1e9a3e4c48d185d0cae195866111ce16e465186ee8657155c2dc879d0e2a39043778931080a0caa3ded02110ce211c1fb88830b4216d43cd879d0eaa1c545d288770736217a31ac1f10c6a3b0a3d8cdc91a4d1e9e02f85b90f3a1c544cb86ef1aa224523d1c3f90b5e331c3bd82df1e623b747df8ec303a91e1646288991aa223aa2bbc0fb0aed1d362028ef286570cac15785a101f633ec3a6874b0ae21e145b744bf9ac635c2218c4bf103d08de64483db046e0414084813708611e662a68e368efb1e143be8c510b611e5648889048f0303ec5e48b6e8ef700643b6c59911b6208c11246698b4219a22cec3f705d2416438a819b0f3a08ec2ce88288e773c947204517887210dc28b4739946e012c467460f8cce183c29647378046232a39ac8cb02c6287a17cc2f9142d1cc62c785b51cf2168450c47299196151451046c78aae1b1a393c5430a9a24f2390c109203a107c84747198b3e3df2326cf511b821ae40e5864c8e2f1e5433a45c998d2380406880c50b911c2e2c789268e0b198435690868df3150c37946f58a7638d2377c9fb1c8224ea073c0e705bd08e60be8e011ca20374065857b0fda08e47c582068d9b00dc018813a83331efc0cc83f08d830e941d5840b07e20c6c74846bd9bda0c8c32b8bb6897b0d242028fc909791a1e2048dc28cbb307c3ae8fc08b27165478f42a387e6164c15183e71f7118be2ae8e6686470ff44c3427b949209ec1a18323026a2764503824f0c5d0c8e1a183230682288a317cb411bf220b21dccd170b7e3252191ca0714f6374c4c541b183620ee2149c42b169a124c25b87d30df10a1e1438aa3178a0a4c5d7429f881e2ef2148c009000a076213dc40f04f6397416f8343211a195c7e28cc713b20a446c98d2320a10a4630d865d1dc616fc130428785220a1c14f8ab085232f941428ad884f70d0c1a0862f04f634f41918b4085071a1c148829d05062f8a148cbc305222eb2343cc09177a0a1c5ed427b868609ec6c9840f0cae3f141a090510c163b8c3148d0f08ba179c012427b881e0d0c7e286570682276432e826104be16fc002827b0c37186c337c66f0522))))) (q (q (q (ReplayFast.packedGroup 6 0x240a121ce290dc508e601f8a0c846f023c0a1422f82a603f20f8c53b0a96284205dc17d07b60fe41a680e905b2355201fc03f000202ea0ccc2f7042102ee4ad85a307b602ec29c85430aaa15345108a15143e436c7408185142e248c83587e50d8a276a05dc95b0332168c1ed83f908222694194834313b607c449183f70176163c3f281850b6a285c3cd879d0b2a314c38a873d206602ac07e83e5080e283c1a68d55049a17dc7599079059102ee1ed83f908220d0c4ed89a503e2248c1fb85a3143e02ec6f7879b0f3a314c38a82f920660864055815301fa101c50790690a6a13920f8c3db07f210441a18c6902fa416c197857b1fb204e4836419992b6168c43785b90f36314c0cc89231c6e276c3628e85141e0fe44d285210c4221bc50d811901f22bf20ccc17d20b602ac3ab8a1718d216242dc87a10e0e1e7439e83db21220ca4098806f040e066c78b8ad507ca0f7c50782cb069a0b3c4ed40fd87b60fe41178231033603c41038575010602241f787c5049503b630f8f010cee18fc322865f06961d8a061c4cd0342153c2c585a30b661e6c3ce8c530f1a1bfc2188dae807f283400088cb004600fc6f6895b0aae168c24d811f1246163c82285b5141e1e6c3ce8c530e2a03b415e858f1012286c31a8dc114422fbc6d783df01fe03f410c821b02aa057c36f80c281db155c01f802312b6168c6f689230b1e16d43cf876b0f3a1c543cd878d18a6411450789db07ee40cc10c80bf0162054c0aa90690d1a0f541a683f90bea202450d80e7144206846d780ff0dce03b438081151ef503b635287690a361464367862d088e134c30e876281cf0f542d586b905f900fe39b88cb12b6039c01f80210e521b140d085b90f3e116c43780ed134900fe01f88ca81cf039c01086c51caa3ae4394859f0176054c2da879b0f3a314c214895b1d0a283c05d81990d1a0b320cccc73143d039e465895b0b46039c13481a110de3af450d40e78aae256c0738a0f1c523402073cec31b82352c64f40bb8b16287a000c199017600045068c89068608dc0da81af07b638ec1fc8f11198e03d409a8e5d02361224082901d07e20bdc10883030bee12142368a14817700040cc8a0d03e232241948e3b0de60f6c07382391da23b3c2fd89230b3e16bc66380f110de16dc23387a100de1c1c836812d0176266a0f8cc89065238ec37983db1dc21d5c4918cc701e23b3c2d7859f0b1e21bc4d2826f08cd066600081f1141a1cdc1fc80d90b5e0b7c0cd8199068609646cb841109123b3c1df825b111a22b44648719118e1ca42c7824284b71ca449187310f361e7c3c6845b0ed607bc0f6806f02c601344e58999133e0dbc4d042438c421ab42d881c99bb61b4a0ccc8cb13b60364491858f0486036449183f70b1e331c1fc82e92066086450f80ab02a616540e48199069a1edc6cb8eb31a3a12e20e4c595198e04142d78cd10392124c21c8cab0fa612da121c7150f3a311450d41f18002283400088cb00460fe412d82690f4600fc2a2859f0b5e0fe4491858f155a1e6c3ce879f0f1a10a422d876b04da0dbc507834d04863be434d81f120090dbe2ca892918f6190c26581530d1a0b6e1f4858684db287c39a8f4118f61a341218a0e84b700843b6803f90de276c491904919463902000c00104b616bc1368cc705be3cc408281af0fda022401f82db06861bec0a14041808210d216dccc701e23b8451f8a37145a0b6c4f142fb865a3bca01fc26d04b600042d78f311c76046c16f81af198e04143f68089055a178c0cd80f11dc2249c2c78a3f148e28b451986610a861ab401f8668855b16bc6638721085e39b4242426d80021ce400088cf0002096c66380f105be37b42d7836f06860fec1c489270b1e104406d810504da1fcc1d583a91d221ec4156859508720bec62283730f42123464684bb0c761d044d742fb884e26a2156c1930ace3a4c5888f47135509b6000825b198e03c416f819b1bda0dbc1a18389124e3b3c301826d0ace3a4c71f8b1116a20bec5208a39144e1ab4156438987f61d9a1b7c25b1bda331c08280f105be0004493836f119e0e242ca826d0fe6035421c858f13c628fc523832d0cc20dcc2a2903f091a41e2136c59505be16bc3018a59060e124c136839b8b963e4a1c4c8cf0326159c5888a4486df000412d85af05be066c66380f1119e37b44938e450b1e0dbc668848d147e0dce2d08661188a1dfc263436f9bda1672156c2ad0a8a00fa183c5af0b2a0fa452c425b860e096c00083fb016b3b8403ec2df035e16bc7988cc71dba3dac1f884e7211101162c7859f0b6e1e8464683330a861c1c3cd8ca901f619843b08bb50f02244433b8675098e300405a804500fa176424886f70f5e192a183c001060e21ca1abc58f1ce10c1e12d8001060e38ec7708cc705be1bcc078819b0b3e0ccc493858f0f4a16dc4ef89dd0f3619842a186ad0aed0c1e2d7825b0002317c16f81af07fa03d41f8905f06ad0976344835684b70004467825d0002096c2d786c5055a20dc4d74305815618ec3e442ad955a249a12dc8cf1896096a12ec00110e6097400089e3124e38cc51f425d8002233c2d78001204e096a02cc0fb00b105364938e3713c501fe03d8d3d154900062d7807f000217247888e3b198e0b7c7988ecf01e204143f682f701120fe41ed8c890422) (q (ReplayFast.packedGroup 6 0x8542b386f316e608c41a68521046a20ac688805d00d61acc35b87f7092108c62b380ab0652074c2b28b29046238942bb423185360a9c5a18eaf17210856087835900b216ac1298231042a430442a8879208a20fa10ac32906b20164712806f20da0c341c08c3116e1061e2518215030d094e6e0831304a50db61b983f90822017c86181f3066a043c452842311ce1664728854f01f20db41bd8af319ae2cf402d8bca86e7043c6cb8b6104620cec8608855066e0dca2c4c33b16c115de42a81a10d0515962cf8af10b6a1e6c629853512a23a142b281a1116108c608785b90f36314c4a885a30a6a15dc1188407136d15de07c89ce8acb168c56a89b301f208b22a7c5990cb2201a29ac83310b21e44424451f987200cc66e44ff8b1e1634448438b8bee13fc1c5451b9f1a1e72287c6310a1d145e3ee8eb48a070fbc1f68f1c89cb234441c888f1c6622fa248c565170e2dc45c28a93054e26f21dacac90a8223b21bec83f11321c5472088c482ff05fc7b6425787ee163c10c4235869a0fe466283b4838b1c54810849b108d04463f384d909c9043e0e2851306b20164663810f02220df4187823508021fd43fd87b71bee3d7a11accc706b201641be8311046a043401180f1081e0cf412b81e719ba362461c437d838a144c1be879709e50df611a835900b2331c0868023022203c40e2851306fa0f5425c82df20621c2455a825686fb071411a802306b20164663810d0d5e150c0c343079bee0b7a12bc491111508d616f81c50a260d6402c8235198e043c088830f04ad08d61ac8059198e043411a425787f21ff47618df6846b0d6402c8cc70222095c11a83f9038a144c2088d9719a61efc6fb87091a22140c25c830717061a6c1be87d3191e39ac160804d132d140e0e2851309e7159c84144e58dae1a2c3f344c9976639aa24dd03310cd07161ac8059211a071437986c506b201646c184c9021e044424d864d09962d5c04b8629097211b40f389c08997135c2ca8acb0926145a264c0f107f21dec21185b90f3a1c540c384cb0992128a265c84710ce0ba444244c98b721e8438380128937156c7c281a30935061e0c3883e89770ce448e44b9863a3c345ad44a3884616e43ce849f8e2a218448a8e41132d126e0bc801c892320cc1ab88aa88cf0cfc15883ff1cad046e035811a888f0adc3e24423a18607cc4738e330d8d068e26b8ea080b3068c000804b084608e4223844f00b21c7481c444f8b1e226202cc2390346000402c4447886a0f541fc85131bda1e5c48090e91152159c74985210cae102478b819b052a1b5c78944359b621e6c62988a91d1220fa211c1a3009600041f3c8a911ae0d567568e848347012c11c80010a8a068c2048e291ce5090e121893a859b0f2c13741a383460f541fc852112a20f4c67041a38a26074c4b781a3079609bc198895084df2c8c2078b20845f1234211405991521b8c475404b8472000402c822f0d8a0d0c644804b13120b3421a8ec107cd08be02c822f0936195c4e18a048097126c02588f4845f000411c805913120d5453984351d8219cc4fb86f3086a3b041ed84090b4609bc11785b50a7240542a6808f18c229fa1aac001047201641aa8988886b37b43794355859a0d542c783e78ce629e21aac6f31bda09be48d8dd31271096e85389808147211c6d590d11109016611c825b0b1a01646b785a30936028c1ed85ab0f1e09bc1f38c891f220d0c180c4090b46163473f8ff70f3a1e8438a8c8d060236ac4f58f09132d0c0624d8657123a191c1aa830116a90f9e0108d41074f1c544238dab10cd09be12d80590472163424d80a307b609bc1f383a6865f126c2ee4269828204fc041841e84b7096c02c8239065e0f6c1f38269201a19cc537426987b60f9c13483f908220d0c3c790090ce60f6c49d843514a6428c4e444358ce610242d18def13f608be3ce87150f36314c1fb9033043202ac11743e79aca05f470080c501a20ebc8588083040d0cbe12d805904720f9c197900d0a3d0cbe02c825b047216ac010832f09ae16542ae81850a1610d465984930a0510c66b7884687cf008463487570b120e9e32b8d6f0945096e02c825b074e08e21d4c5a3201216d43ce8715208a295c4f582e912610e9e00c8ded075200642d5840907ce135c2ca8e4f086a14e4218810111d624ec2c783a6886b135c2d5904f15d6183c7bf44318b4638aa1f3c40920123fdc08088e711d60e9e78b904503360e9a1d4c3a90b1e24ec6e9891c87530ea433989fa875310241bc85571e2e3884822819b02020e9e6858a5486f3374c475425b8472000408c825b15f10dd67c283751eed0dce41a904510c90cbe20485a304b608c4629879b1bde29dc6e98a0080b308e4000832f00b10dbe1e48950869702241bc432f8f1e3224181c96f12a218841e4826b093d0bfe42a89550e76240a02cc2390002016400c8ded04960bfc4518661188a1e84646891111350bfe00c85ab1bda092c4c08c45106e254217cc981188a18cc4c240598042016416cc955059f21544818e331301016601085ab00b222742ab85b9106e251a02cc79710aa26044c2832d00b10b3601188e2859715344fa42c98a9a155452f426f9cf61b12136c2ff0df909a62d58d6509ae16540c2855d196642e41d0844e84b7040407b888284b304044fd424b8b1e) (ReplayFast.packedGroup 6 0x48463141f399fa3d241b88cc483cf081c0bf82911581068e2cf8af10b6a1e6c62989511d0a26da0cac02d069a3d0c1fc8c890a4227c43c782f7040e35542fb81910ac21ea423689c1198a3d220c8c34d07f21a0476d8d43186d06367bd82631c35062e7008757205a3ac40ec417f99fa3d2403481d908f600246b3417989fa0e2a00dcbd9036a06bc21085830036043404487ed196e05fa095c9cf122a265c7198860822307ec16f410f937a216c4c78e371215042e2c58255099a34da04ac09517da0a8456840cf805a0f6c6448acf005a37ac71d86f307f20f6c6448811198e0c5418783111d22206c7538607019e310c6538f60819f00b41ed80cf03ce2452067c0cf0a3e2182067c59f1c62147c4cb402d805a0d6402c8c6f005a040c1ac80590826033c227810f0192006438c85b70f36314c47a810b1151040e01686c5019e0d6402c82b1021e0cf4637867b1d9636c436b879b171e314c081810b9d0a235a081c6ad1141033e016835900b231bc06740c99dda0ffc5c183ff05620cfc06d80c908ce0bc42f881790039033e016835900b23bb401182b1021e1abc19e81950cf6036c07080cf04921b14010801d0dae19942a281d31e8a040c60d81110bae14aa081c1910ace3fc2016c02d004643a4087805f20721e6c62988a91d0a235c1ea810308020d343c6801906b201643db82b7031614840d185670d021a943f887f51bbe066c6c5806b18e2121c1da88d8820700b401190e9021e017c81c879d11521e6c6298e8511ae0d6402c906506f9017e011801911e90146095848b0c4e179c2f28eba805b00b41ac805920ca01441ac8059005a0324087834100be074c643810b020615a4314818d17221a6c7538609172d032615b8107092a0324054418d8682074c64381110ade042c2b486290831042e30881410286042c20f417982160d4202fc05109ae1654016835900b20d04627805f05361a6c21b8629195606340bc837b0bf22b2c24a84ab0dd200720f7c9431d0a24c20c3c59f12f9017e04b818718360852028c02d06b20164832802d00a21cb4749853906b2016404b805f03de10b40f985111e42120a0f9c0510e5a0d6402c802d1d26017c0f781f3068216ac29c8217010a0a342f585e5194a0b04099841f064a137c36b852c842f2ad402f41ef812e0d042d58e6b030e094c1398f7e81b318542994051805a0d6402c9065005a0d6402c805101b2159c1a085b91c7e1e7438a81ef042e08c42df8b5b1e420502118cd0f17220a641528b431b0e2a5210bcb511e8e14241408d89168507be4e98915117a0ba44cb41a3869a0fe44dc4051805a043c1ac805901b20d046cb8097046a00b41ac80590682365c118842d034618642f585e70bca12dc05581ef08fe1714652813316c62dec5a88b4317262dfc0288afa83df0d6402c802d0682313c1df80971b2e0fe406c900902820ae45ad8f7f1d6a1a9455c81530a3a1c5410b83a31229068e118842d021e00b406c835900b20d046278d97012e17042e183bf201207bc7bf8eb5053a03c418b82f900de04cc483883113a624540d18e2107be101c38788b085f31fdc291848a83df043c01680d906b201641a08c4f1b2e0efc1fc85ab0dae09cc15c808b010a07bc083831b0ff907be042808b00de0d04804813f170a05fc055847709be14dc0cd82f90b463c5c2da83df080e1e743cf871508b6086c0f7888e85f3079c0d1d0090346245215cc1410286041c085831b01aa1ff211ac6290ad608d45b18b911e8e0a947908a9484630d6402c8097005a0d046cb80d9201216ac0878e6b030e3dfc139825304610a760a08f21064909ce18e83191e460502129c8311b0e013211ad009046324540d183a91179068e44d82f9128d061e36b86b10a2d025e33286b51efd00b61ac8059030e00b429c86f909ae16ac0d1904f04c639ac118840f046a025c607423587f2135c82783751eee1a643f38f7f0d6a1f7a118c02d0a72061c2ca8c4f0a861bcc26b85ab209e0e0c735829b0bbe22ca016c02d0de6167c0c38797021e0d6402c83f90462103c79d82530a420a7411a81d104e601747a4429d95e2127c5af42538652074c2b28253053a0f4c1374231830e00b43798797021e365c0e9823116520a7612981a105fd0a5e75386528463043c0168d9703a6313c0c386f30f2e159412982ff03422c84118837b163a0a6414b828116562a242e28b1e8463043c0c38797005a1bcc6cb82530ad210ac1ac80590b2a08c47b387d9096a12dc34d8fcc84a736c43cd8c5311523a1427242318de615940e9882f0462094c6b182ff03422a2414b8b1c84a70bfc0d08a89054a2caa118c6f30aca15a42158595000a3f947b682b904622fcc2e680ef09661b7469583e8846301342888484805b0d6402c81870f2e1654271810f09ae16ac1188253081e0dcc827838316e639ac5a1836d17220a7422e842b005a2dea1b9c55b06db18a404b8b710b722e1c549879b0f3a0a9c6298715122a25444e085a310ae390429a4231830e043c6278d9704620a6e7bb837f1f0908c631480970b722e1c5498b610f360a9462989511382168c42b83390a6908563f38f7e830f043c1ac805906da0ca40c388a51d26430c21188e707f2094c2cc8225015636442ab88d6830f043c1b6835900b20fe420781870b323944112854f0156))) (q (q (ReplayFast.packedGroup 6 0x5c600082df03363b840b6c59f14ae287c1a484050a860f1435685b118460e720adc53b091e16c43cd8ca90f1a131c7828c70821f167c2d8879b0f1a31c4356893081cb0f147e0401b9c763b84072801b0a9a331c07880ed94b628143f58a788037006c00082df198e04143f680891c76046c0d78ee1000614ec35082ad0ac603b452a8a4d0d2a111461240fd8b3e1c12072c01b000238ec2d78cc705be3cc408287ed0112287c07285390c2607c2072ca210b3e03f2067c91d055e039449d894312621984196853b080a033a00dc01b17b204341a081b5035e107c09d40fda08e375a076c349078a1182072c59f1fa9033e3de83088147126476f4095918a22f401f88e4809703946f7403f8c8e07342d84003812a033c1ac80030096000401f802d012a061428983f907b603f41a68d551206028c294857501da25d207ec359005a02540c283db01fa14a4001804b000200fc12590390f3e1dac4b789750d5a0dbc22a40fd86b2000c000803f1206028e1ac8003000200fc051804a81cb40f433c40cf9cea00b201fc3590006012c2a18359005a0f6c1fc80951d020614001804b0a2600fc067858f01360d346aa80e50a5215d480f80ed9cee17dc3d4852108d903962c7840902e24082067c359005a0f6c1fc80951d02000c01f8409030a012c2cf8e210b6a3c5c080879b033606b462980cf00ca15d41a68fd9082204e418080fd149d033e1ac8003007e102471081011fea220a04ac359000600040168095019e240c3ab832f12f1033e1ac80030096150c0678359005a043c001803f081202547108f170202066c1ac804b0a2603940be893a819f0d64016810f0006012c07680ce821f3bec80440ed8a261be2067c359005a0f6c001803f081202540258e211fea3c5c0808847035a05f403281a310e902561ac80030096144c0008095130639e43ce87150b1e25548178153019e00b41fc83db01ca03b41a690690d023fe477183b681db0d640168003000202541ed83f9007e0c0c208409586b2000c0258543012a0d64001803f0812033c2c7804b0a2600b473c8f170f3a066c38a902f02a6039204ac3590006012c2898095007e10242c782591c4103961ed820a819f0d64001804b0b3e144c00080cf1306039471b885481cb0d64001800112a9033e2c783590006012c289803f005a1024067834d07ae039437c8e791e2e1e740cd8715205e054c1fc81de81cb163c28980951fea219a067c4090b1e144c06786f91e2e06b443c40cf8b1e150c7fa40a38426150c17f409b92620d544a14065842201941034003805a37ac00140958a861a9a03cc79d0e2a40cc05f902f02b602c40d486e70f4232340768095066e01e204ac79d0e2a40cc05f80b1205e056c37387a1191a1ddc30f80ed08e642642604025a13219c2001c0030f2e0252001c0250006033c0169021012a061404d80a30de621542d188470aaa21ec7c2909b10fd028e2a18002813700944334095804a43140014025804a1e5c01280030136043c04a85430de6168c0168e3121a6028c86d900c814724ec83d89308137026c04a80a30b1e2472051c9fb20f627aa04dc0cf12a900960018539004a033c016809b080205f40d183db18d21d5c82d86cb1cee15f42bd8cf5005e062c4e883ef031a0c9c7c486d717f9026e001809b012a028c2a6900914ee039471984071259028e80480a3080e039416540a38a9a279a04ac02d012a009204dc17f00070604001802d0eae2522001c181004a033c1ac802d03b6408400184e3030a21542d185b50f3a1c541fc83db1cee0d343f18867108e21e424d8257080e02c405f8f171c42069404d816c80070604810802505ea00b41fc83db0322168c42385b50f3a1e8438a8c8d093602ac3f18867110a028c12b80b1017e056c43f81531cee0fbc1a6834f10f2101c78b8e210352000c07886e71e46111c1948a9701da21ea0c8c0cf10aa06060c88797005a06440c2802507f20f6c73b834d0302168c0ca8e371262101c0b8419593d6101c71689fa832300940ca802d02fa01bc644905b065206420d1c17d08020d341eb8e76832b06542d18025005a40242da879b18a6068c0f38e370f1e168c80485b50f36314c4988e9b1275079e0ca85a3004a40242da879b18a6068c01683db07f2265c0f38e770402313c66290070b5613220f3c1950b4640242da879b18a61e7438a834d13d63a6c37741a38b4600b43798e85012a07bc71b89ea812b0f6c1fc8094832b009403780cf030200b40be895112aa0cd482d8191815638920c0c0cf05fd02561a680951ced05fe06784a682e338b449d410f819e0b62012c02d07b60092072c0f91fed036628880d908f502561a68f4313e20bda012c02d004a08440be818102e2318410780cf07f2025409580e50b56025c0de847b20d903960ec817f00d212fa04ac521005a1e3c379859f069a3d0c4f882f71aaa17dc609802503223fe4657848708ca043c04a8b70804b0654067802d004a1d5c0be8e011d6240b410381d90a4e157c5c786290d8500960ca8539019e00b401281850aba158410386f30c5205fc0d1402587f200b46448195019e04ac01285ab012e157c836847b0c520c340de8cfd0702081a012c02d0ac611740f3818103ee07cc21f8d631ae20c4c1888d0f1a26182c2f38ea708f6009436e80e501de) (ReplayFast.packedGroup 6 0x3fcc4e9803f14e106560018695032a065c07483d91b820ca40e6865b03dd065e528803f136d065634a85b5078a1e743cf874f0ed6065c67186d4827b26144bc81a50d2a191c5e3404f80ae000c02783d9037e370435c8e0907760fac6ad87ad0f9a07c2027c0570036000c03c86a1027a06542af8b970d2a25044e9882114ee18840278a56832b402431488450f3a07ec0db81e713a6299c1a08623032907ee38a89311f36295a0f3c407069206dc7e48a1e836f1a5438a874f1f36065c48a413d930a04f44b783d9037e11340db8974827b1a540f3895080f32594522858b0b4604f449383f703e601e40a98a2d07b206fc6e086b91c12081c1dd83eb0f9a356a09ecded03c901e6203858b0b46203408f83f70b6a38843ce80f10e2a086c055813d146601e451f41f38b46146c2da41b7920626140db895083cb079451b41f19fd6081a0f7c6470e2d079e0cb8de1208506de0b581ac80cb093c5e3405780ca015c2d181e7036e16340f881ef007e274a0f8c58d007e275a0f7c5a30b1a16c43ce84290f36191c1f98003099a07bc1a0803f0d2a2694274849d0cfd07be1fe8d5b0372042c4db41b9849e0cdc35e4057836e006c0dc805683cf06dc00d800312ca168c0f2c58d007e26ba0dcc59f131106de0328ded036e29cc6f6800303721a845388ded00061a540858a5107b207360ef89c6837337b451b41b780ca37b400d897880cb000c3509009003606dc1f981cd0b4607942da814d0f3a1c5412b821b02a602ac53f8dcf14ae0f640dc8a1f081201940478d3d0ac60d720f2c9411286006c00181b7039a1a84085893107b21a54001891503bf0f3c1278621177e364c60541cd930a240c4c4869502d6375c3c5875306d225420dbd00912ca168c49383f7148e16d41aa879d0e2a095c10d815301561a848048a2d07b206dc0dcc3d9068208dc2b186290c5506de11c84091e2e01940cd808f063d057634a84d102ba37a20d6c695079e188c2f0836882171a541e2865c812309543ce8429099a000c08584eb06be0d84048419787e6093c0cb41ab803625520acc58d02b228fa0d4c54d0aaa29920d2c965049e25420d1c55f0411065e1e08364832b0cdc5b24191841e081c2b0819682db168c0b641598ce608e205fc621079e1b4c36a86a905123eb431e8670809f163c2d185b50f3a1c5412b8159206602c405f879f0ed61e84646840715aa0f147fb804f072a1b4c0b486e70d261a4435582890ec618fc33840ff81fe06ac435418d983e1d7407a4183811e1052053c00313c501e62d180790b69023619b83cf0cee31f4369407995aa101c03c8e208087010c6c9846c803f10cc2868da50085006e00f8e3b0de6064400d801f0b5e331c0468ea5014e0b7c0008f0303ee13c45c68b0f06be2dc2046c2df035e007c71d818d00363a040758ee10b5e000c40881830346252409381111fce02340ca8f648347331c2068315061e33c474841959dc220447538035186a14320c8c5431709063616f81af0b5e3cc46638ee11c76006c00f818d000606440bf8585032a20446478c2f07723a442dd8296832b16140c184390a1a32d47aa419185be006c2ca85af003e07dc0c88ed31dca161c27884ef0fb1064616f81f70b5e3c0c00d81111c76007c6638ee1031a16540018811087206442dd8ea7186a194c28741919d220c7418a8aa902550636694908b1dc9062e77e8cb2830306dc7c7417f8b2a161c24a859282db3a342db40fd9f5635fc65940f5878a1ab422a40ed89b61f5a00fc01b01ea331c0788ee1003e03f40c0901501d903f600d80f5003e423451040f5803635640b68ee101ea05fc49889eb0a861d9452840f5a11a006c6ac8cc705be05b4000819b01e205fc80680f501f905fe00d8d59211a05b40bf89da83030b7c66381050fda022400f811b211a3b842b0848910e105fe2fd859f142e248c50d85430c8e0304812416d803616bc79882df035e000c66381050e061fb4044810f8872107c7ed804281fb27ec2a180fc81eb0f1435684bc803f38f408481050e0606e42ae8ed7003d02766da875a803f135c0f2401b82fe006c71d81810de6043c07a8ee1003e0b7c0cd816c803f05fc00d8e3b03021bcc08780f505be066c66380f11dc2204400f859f1fe622144108a0114ee29c452b80bd091e0d242a186ad078a16c43cd879d19521d543c68779098a0e7428c8de507ca134c26a86410c92027413c417f81ea000c522416d9fe605b207ac01b1dc205fc07a818105be16bc0018ee507fa416c1f88749076217420c0c01b05be06bc663901d02f616bc79883af20b505fe2c5801b021e0b7c0cd8cc71c76000c84688110de605ec2cf853b0d420ff432b89870b622d043cd878d18e21a947488315212207f458d8c2b1a3e30b20b8cc631875043e16f81af0b5e3cc406f40538b621e2438d401b821e280400d80531c761bca029c01b021e22142cf8053128105367cd87150f3a15342b982e4821f38ec00d800302e2043c379859f0a7609543ce87151f360532087c58b0b5e006c3938ee104761bcc0cd810e81cb1a5407241718036000c44382550f3a1c544238f9b10e5006e71d801b02fe29fc2c7908d02e105fe00d8940819f1d0c17d401ba11a000471d858b019e3e6c38a879d04aa006c53c877314e5033e66380f1211a38ec77080cf1245)) (q (ReplayFast.packedGroup 6 0x24740803f0096000c48e89e31cfe1e7438a903702a641ac10483d903362b544f540a7804e000c0048e81007e012c00d89550b46024473f879b18a61e7438a8657171217544fd86e3123a27bc4ed8ae10c3e0d040558b872056311c0a14091801200fc4f940538f960822025c58f0b1a246201fc03f0b1e009c00480030096014c3ce871513c601e62b0842b206e2b840a980ab00f23a5c2f6818a80a7163c029404b809600244f74053988a27ea025c04b007e163c013801b0012014c37989550b4636a42aa85b50f36314c43389fb1d3627aa029c03f0096009c2ca801b0012255457187a10eee1e7438a879b1952000c2a0858f10ce278c4fd8ae101f2111430f80ab16d208bc238404b804e014c00489ef0096009c0048a050aaa15745c2404b804e014c00489ef0a26009c0298043007e163c00489fb0c3e19cc22289db068205943644043801206aa01fc009004e3a0448e4009804e3a0400485a30086012c01f858f1c6216dc3ce8715074e090203cc5611d2e3e0c26c869e807f00fc013842b00960024021858f0ac2168c74080031c6216dc3ce8715038a095c0558153031632d474b404b8012010c2d187e50006009c01f80530cae0024021858f14de374c6228a170f3a0d0438a903300960afa029c08f0ac2014621580508087009c7408053108e010c32b80eb10c624da021c0271d02014c42384bb0006249c01f800912763a0442383f30ac2117403c8da91f0a3ddc49881530d1a010a03cc84701f20fcc3f785a303b61bcc04d85431d7a36c41ec8e2d1c4e2b1c0cd81a70f3a0f8c05b80ad00de16f4106874f049e0f3c7d94053807e009c74080030ac2002449d80530cae24dc32382d312460d0449387f90e562452029c0271d02023c2b080030856060c1498e430906122c06a800f18ea01ac0c8840f04d1010e1e283491f8e3a6a01fc629001200fc2d180030fca010c519805317762702029c027000633e46fc8c671b2a36946c28a62808700242c785a3004e000c2db879d0f3e1c543b5903304ae02ac0a980790086187c2aa8052808733e412f82611a7a1fe402180050b7e396a03cc4b1135d00fe0138e810006249c31489150012168c0138e810006434c5dd8cf91bf2319c6ca8da51b0a403401f893680a72d141ad8ebe8013009c740801b059e009c00d800300a6002202bc24b120626040a2821880a71584047801f12ca1f444a840098036000c314800900a625745dd894c80a7187c0d28b448013009c740801b000633e46fc825f04c234f46ca8da5001200142df88af0a1a14e42ae845908da23ec82b8970803f097c6338d95003d013e2aa859f1bba03d2025cc671a7a050a023ccf91ca637e46338fd0804f009c500854d008e009c02586950b4637bc3cf876b20e2265a025c027014d011e00d8955004f000c0138047148a0ff44c387d113a5011e00d804f004e011c02585a31c622502025c04f004e2212023c85111fe38cc4bd402780061a840668057009604f4013855f104e157c2d1854d06722d8c20790ad00f20792013c00300ae033409e804f0de614ec12a87a10e0e052402580530cae09543cd8c531d0a14ec2d183fd0b16000c4c3802707b2065a013c2550f421c1c3ce84290a76162c0ed8091004e02f480183cf138d009e19c845d026204b4013804701e61f443ff815d0dc1014e29d80528293168c19c81e5193e02ac6728a3e827b000c35080570096013c43990c50de204f42af81490cae318c620414987fa1664111815310d2218209ec04f00061bc486288730d42015c0a486f300a70ff42cc822302a6014a066c0030d42015c027801b10aa259419c869512ca0ff44c38951034a077c2078bb880f3088464f80cd14c1015e02b85a300f204f40a680570b4601e409e858b21ae16dc34a879f0ed641c448a413d80061e6449340798006013c439814d108d015e027801b000625941f98903094e015a025c01b000604f402586a10a9a25d42d18def146638445cb8563067238140b8404b827a01e400186a1032a168c02586951719012e1fe8003130e18a42c5854b0b621e8438389af0672187c0258cc91c45065600186a100f2006c4b28695032a054c46d905b0b3210ec60c842512f106560d6895082e31e843cf8c8d0ed619dc85a86ce80a7162c2cf8052827b013c43d80030d42013c03c88730de204f40a4c65702e104f61fe85990446054c0d6886080f3153400d8079027a25d42d18e37126504f603c858b0292006c001813d0b46249c2d8879f0c3e1dac4fe83cf122904f60a4890280f3013c00d8003108e0fdc42a88730b1605ac0f940578b1605ac0f982fe809f015c001807906460efc6f6804f0cae1534522819513a6093c09e829e832b274c6f681b9027b191c5384079809e14e40ca808f00ae0ff47018ded0006195c03c83230a8629fc0f489d3027a29c20cac0571bda013c00182c90c8e195c2a681b703520efc1918195049e0a7c0dc41a9809e000c02b8ded0592191c32b854d0a8606a41fe85391c060c8c31481e9050606520dbc555145d04f6323905080af013c02b813d00f2435c2d180030fca274c81d8a70832b15544dd413d8036261403cc54d009d015e02780030a9a2912027c0030036015c03c86a1009e37b47f98657064604f42d181b70d2a06542af8c411782093c32389c6836f) (ReplayFast.packedGroup 6 0x8e450f853b0b6226943cf86951b4502ee7408c4b1fe602ec6b7898504b625e205dce8118963fcc00b80210de6167c42a86f910c216d41aa879f10f21dac05d88730de241c2079c0f3002e21bc08c90c915f103ce00b80cf00421bcc15e812f01e6163c6b78045130103ce481893b01e610c2097c88310aa408433940cf825e00042d780090006033c06680519ec6159c3508e9300a22e5a067c009089e04bc00088c5119622640ac883f00be0b7c66388f511d6072c0788c4511ae1e6c20280ce82b30abc1f983571c623904078859f0e261f5447a875f0396235a097c13f02b2002409741598012232a0a7cded0059053644c814d11e104fe00488a8825f0de44624109947e2e044b240b394ee28040598940820f03e409740c198ce3654113405d80ba074205fc59f0dea3e6a05bcdd3110502ce07c8356814f1d4481b409d923a249c127891480bf005c2a1859f198e423407888cb11d619843be87bb05ad014e2cf88290b161a543c4853e80830d54454402d802e008c00c88f50046005c4728017005a008c4678053002e008c020854300aa40e43cf876b0f4232343ce87150fd222645709037016623ac07f8169017e22f2029c0170046015402085a30a8616c43cf876b117a02548388fed00a31a544784041802e02dc84680410b5e3d8c04e4041802e008c0208051014e014c02f40518686005c011813511ca195c01188990fc22bb40608050813b005c04e80b7804622a204ec0170046006466382df01e2066c04e88f4814f423400b801900461c6466382df01e20414084819b014e02dc04e88c9112a0aa44748501118502de1fd8ef90f7e1042053c59b0b5e12640518a590b22114c270409d8046006438c80b7013a008c472409d91d6056c4784053802e008c47280170046006438c805305be066c66380f1014e0fec20883bf013a23ac46b876106921014356839e813b331c084810501e216bc16f8453038202743f940a78032008c38c889900a21404475409d802e029c00c80230e32012c1fd86fb08221efc1d58ef91cde199c2df8d4d0d3e0bbc8668d5f0a1a14e42d8879b05c623aa029c0170e6d014601188c48083012c000889e802f0274028800900820ac419f801704260fec02c8af7210a060c849805301d616ac2af80971f6a3ad409f86630dae041c29880a32162034c84e40eb945a0d5452340538012005c047818300b2014404e814d00a629c40a685a30b1e39fc3ce8a570e2a0d5456a903714fe066c0a981a280a702741fa80090082421400b818307f60ac419f909315ee01442d1858f0ac242740558e2f043501460048041210a0e144b2800900820e1457b83bf00b20274029898100a216841a4815d1309014e0048041210a005c0c183fb05620cfc849838515ee0efc02c8561213a034c063896f01d625e44a8898100a62622075c5ab012e42c4300862480a325ac4b4894b0d2a153485790a880830144020801700120d0c0c18c8902b228da029c621029d014604e8041002e002402880590306014c53784090b460fd42c78e7f1fee1e743d089cf14aa3234488834904d9014e2c7867280a3005c020809d029a023c004805900a2286c02985610abe2872029c58f188a1e7438a903702a6014c507405186aa283a020c009002e060c1a1809d0b1e01040b6818b00a226040b28b6f01d625da0c5c009002e01044ad41838686036c11b40eb894e03aa028c017011e158402889890b5625e44c080090b42198424781830ec2130c078844302760f1c6dd418399521ecc488895082db167c2a185b112b605964c0824512a101061a183fb082201640478cc705be38ec08284890fda046c0fe848701a610bc020415d9bde43841c34017802e00240ae90851466002419f805902ca02742c7814d02da00241588a4d14ce29ac56a85ab012e157426b819b1d6a05c636b853082cb00241c2897482bb059400b862900120d0c02c8a1502da29ac6e6815c82db0d545264165802e00241a180590c5205944ab8427129905967678a1502bb29342ed89c0802f18a400b41498ac2112204ec0090686027437680d7028502760048059126205940b6858d02ba0524004805907f60d0c48a83310c4209ac0b88903013a250c2d58dcd179e39ac6e485eb071e24ec3308bd282e338ec7678489179d05b60048059126205940a4800900b20fec1a18411126e245406d83310c4209ac11b862921a62fdc5e782051c1a04ea0b2c1491245057600483431912249a0a4c00900b2105c498815d0b1a05242d1800907f6016420b908505620d0c49d848f013639fc56a80971f6a1e6c0cd8eb5195209f20aec009082e24dc1fd8059082e4214158834301b6304411b83e105d618a45628fa91abe11b449941498012105c0a4414f8a861ab40e480ea81e719842b880f282930e14481409d8b46150c04e8c1e827f0cfc2d58dd5027e1b5c06980c7216214c20a2c5a1065504f62a4892882630fe429040f586861072079c5a909d903ae2c68b6e81ab12e470640cd87fa1dea05ec0d308cd02de26e88f6814f008c27f409187fa1db202cc3fb0ba5015687488f680970d6402c4043829e0972011c1db004500fe1f78054804f162c388401b8b3e3af2004c009004e006c740803f0096010c0488003123a2554433816d13c5010e04880430b46009c0538561011e)))) (q (q (q (ReplayFast.packedGroup 6 0x848488543008a2e1433286d703fa08145c78b271e6e145469a8b7c8037004c43988cf00120084379859f00261c2c2db879d0e2a00044938965147e150c0758e2d07be011417386650dae02d451b40098026002400d800313c641243d08e8b135d006e00188728013002400cc003119d004e009801b0046012400c803f0d8a008c02480011b8a15142dc879f0ed6116c3d087770f361e3419e82b11e1e167c1e88053016e250449985950856009c4988057122a02ac039833b1c4901266638599103a0b7a01fc01b0032155c3e185b90f4224747458914804f190c63d813d0d1a054c5ef401b802616bc000801b07f600840138775213e13ca013c01b0d8a004c0108019007e403481c879d0e2a0d640008543004e026a01fc001067a0ac478783fb170616bc1ac85431b621e7438a8027089e22640a6903715c216540a980ab0be2015c7dd804305b5009e1fd8b83067a16bc16f8af7030207f41d890b30d0a09c200dc019002616bc004801b0de6033444c8009118a38cc475401b80120d64289859f00a201e200cc013003216bc09740198002004c00c83fb17061b141ac883f1dc20b7c43c83b11cf90066004883e8027000400c80130046009c3628dc505620cf41fd83590036240c02980e31d0e26140c482ea8037371401181a11896006c49d402780461b1442a854500be3ae42dc83d102a6055c3cf4013804e1bcc01f80190026255482480bb0f41004e824879b18a6340400989eb101e295419c83f320921e84383879d0e9e1e6c62983d10aae168c07c8e2d020e339411683e303ba01c402480ad033a0d8c1b386eb058a0a2481f4013a0921e843838dc10cb6012c4fd899701f2004a025d0490f423234383879d0e9e0f442ab83f306723a2c33a89cf15e203e4716810719ca405c1f181dd058a0d8a013c03f003215142dc879f08b61e8401380cf00320f44011859920ea248201fc019007e1bcc2d588670aae41243d0879f191a1dac43080418c42023201fc0190046009c2cc83fd0a8a21542dc81a10f361e743cf8c530e7a116c73983e507be219c43083d1066e093c0f68f87058d009e00c805f05b2168c01183590256009c0598fd31bfe1f4448e401980321b142cf80c1009600fc02a85b70f423234383883f0002010446b81e301e222f419d8dbd1e6a04b201fc001015e0ac419e83fd06b241540749093150e010c7658d790db62e342c3821d161e0d845a08265007e13d466f401980960304004805500321bcc2cf804f0b2e3a4c04a40c18096312c0258599009f012c1fe83590182002446287d11179012e027900d00960064379859f0b6e1e7438a883f0137226469f88e4809740341ac800100120fec01086c5067a40e43ce87a10e2a323402581451206026c1ec80f3067618846de83cf1fae2fa20a2c715000200248068ae10156304431d8dbd01e5012e00486c50a86012a027c3590002013c22781450d8a167c44c85b70f3a1c5457080410156235c02b86650089051602788a9009e168c03cc83f113238c4462404f86b20024362859f029e092c2db879d0f3e1c543b5814512de03940278903130a01e44ba4145829e092c00486c50b3e16dc3d08c8d10aa0e440a2414f80121b142a180090d8a012c2dc879b0f42314c6468e85028b00040048359008a196c33286d7016a3bbc4db40b587b206ec0d8883b00af0ac41fd90e51821012e00480010d8a167c1ac90210b6a1e743d08715191a011432d902110c2211c3108ae11e6a19c2022c2b1067a0aaa000c04503b6012c05a8057000208e40118ded0e1625943398a3e80af053c0228023016a37b40ed804b0052250c491855700ae39141c48cc7127624c448e80f10fd5015e0118ded0aae0512014c58f004637b402b82df0336155c014405782c217fc1fa8056829f01146e28023016a37b449180231bda37140a7893b0a8a19842cf8cc701e21df43dd89111229053e2a281458486240a05ac045004602d42d79027029e00040ed804b028a1b142bc89230976155c1e8815903261a844a081670d2a2c5c2078b1882b3056448e4145808a008c05a85af204e053c0008dc50a8a248c1e880530b7225043cd87a10f3e165465487070eee323422d876b016e24cc215893b066619845da81450cea02ac246863b1dfa161a0acc5b90f421c1c3cd8ca9066624ec3308bb50f4e0c140a2414f816a00042d78045025f008c09786f3012215e4423412f9b8a014c4238f63110902d605a8239008a076c02588731c0e259205ac0b5008a00843798dc50a8a008c09785b90f361e7c629845b029e240c75c81531eb225420a7cdc50b9e248c1e886e51d7104be01086f31b8a2154437884708123ae41e881531f7902d605a804520921e8409789db1d162692097c04520921e6c62987a10b9e033e4aa80bb9d16254205bc0750ab2187c5538454816b219c42a80b710dd017e42a85ff108d011606780bb00020d6405a804500be0e2447a4045816a02ec00085af019e0084379859f008a312c7b180551d2616c43cf876b11e21a5483888bc808b033c01080b5057a04bc37988cb11320114475412f907e02d605d800106b2033c1fd8017016903ce48a8d3f138d02ee05d88cb019e03cc0a780210de602ec21a40f38176113c46588a90ce623aa05dc0cf002e0084379859f01e63a046258ff30176) (ReplayFast.packedGroup 6 0x24401bc14d0cae2e2200bc031005e416a005c00b0de6006c052801705be3a8c7b44017814a0ff401b8af70562031406e816d20261a3c3da8016806f00dc052800b0de6006c66382df00c60c3c0b681d4806f02941fe9091006e0312068c53d0205031611281810af63cc201bc0d1006e03140ba8c84818b0314068c0a500161bcc00d88db1ebe16646d340c580161bcc00d80371ee233dc16f40a585be331c00586f3003607040e380df017e204c052905b0d1e33d42b381d707aa05c2052c1c71026002c379801b017e0ff40b880a50fe9002e0a38cc70016243408680d1018a4074168816c80170ff410f82250af608f411d8105001605ec6fb414787fa38e40c3821f044a15ec62f823d047604140a387f5006205640a1418781a203144b04181843e0894669880082e3159c234814f1f3105b61fe8cb107fa15ec39788da814b02943db415f8162068404d405f87fe0fc43fe83ad01a6057a014c02900bd05a60ab800d02d22a6c4128bab05162a7a0b4c0af013602b40c6809482cf1194006408782ae053c5fd405f80be0cc4043416584ca11ba0afc3eb1e4d05765a48a8f009a0a1473585eb16790006000893e82b700042a94159800209ea0abc00118b50556000896c829f0004763414d80023f120a2c00111a904fe0008f06827b0004453412f80022562096c001144504ae0008a748247000453e410b800228aa084c0011495041e0008a5c8207000447740ff80022a02079c001140503ae0008a6881d3000454140e5800225ca071c00112c5033e00089e0819b000446640c38002290a060c001112d02fe00088f6817700044f440b78002281a05ac00113f102ce00089fe8163000445d40af80022752056c0011359029e00089a2813b00044ca409b8002253a04ac001136902360008924810f00044df407980022732038c00112fd01a6000898a80cb00045364061800228c202fc00114250016002800f05e6312202bc2b11f86320a02ac0a90c21014e5e88abb051e2faa028c00113b1012e00089448093019c6734045811e18a2020c177028100360008a8b137d002682a801b0de638ec201800d056200247da8a87019642c402880450b5605c201fc9d30d2a26ba014cc27183a117c61f400d80020144020905500361bcc74086b900961a847638029081e100c8568a61001a139a014c01b0de61ae42d58f9120aa100c36b804909ce00fc0b781b30a5e082423c80288093000402480870b8e2762028c01b0de63a042af804b80021a84763804a809f06f41008061044615f440140418002415400d86f31c763a043508ec70096157c707804102de007408c90a48097000462d86291739012622880871829010682a84030446087c85d8d68807f100c2be84df17ae3ed2016c00110da214c574888080532e745b5866d1745006e0008e470002006c52440238002292200dc02d0052008c01f908b003500fe00083fd130e3a044ec8a070cae3f1476386a100c900b60148023213e006e0008e8100362a02014c02307b2205c740800113b2281c76386a103bd009e00081228047008c0008a49004b000472340238002288c01180011dc20b7c6638a5d033606d4409840506920f14356839d15021d543e380e480470d6400c80011d0204644c58ec70d422f345834021800229ea00dc00114ba042c4c540198002222200bc0692129004e06d8c1080130cf407440038d5a378c3c980e4800300040048017005a42346f6800301b6032400980190e16233c516841b12c900660008009211a00b46f68003003215e406d801306820fec15883f1068e24c44819049078608ac3cd4019801200b46f680171132002400b802d1bda00040018341211a036c15883fb05e2004c1f383f1019217c47dd8043068e0bac12688f50b560e8446b83c507ea113c053815320fe0532009c0570cca09d2001c009002e00b400080130032000c6f6870b211a249c4b289e307ee155c82481f3208a1e743d0815302c628b438a8c8d148a006c5238dc11f0a196c519861f004a358200dc009005a37b4493870b20921e7438a903301621e7c3b587a1191a155c000908d12ca0fdc0f9815502be058c51f880d01fe1b7c3e089af0aae0f4c70b86210c8a3fbc36a867d0d2d004e00d80130b5600240168ded005224742ab90490f421e7c646876b0082245200dc009005a0004846813f0b4637b400b844f0b6e1e7c3b587a1191a1e7438a80130b560534462889904ae054c7c288dd0aaa187c04688bc8027002401680011bda423400b818700263b042db879d0e2a23d4726894280270004004908d005a000c6f680131b8a24ec48180c3128202747e98b408027000c004802d1bda005c44c844f017e23c446288bd1fa61f42004c0010012008400d85af002631bc8428eed047a0c1c3da40138012008437980130002006c2d783fb004e008c3ba84f28047000400980090036008437980270b3e1c2c43985b70f421e7c46787070eee116c3b580230a8a0fec5c18927007e010c51683cb18f6190c05b815302c61a345198a45085641fa01fc2b1067a3c3c02b89af01563152013c3fb17060ac419e8f0f0b5e3b8416f8af719b60ec40fc90b3009a2e3c35689a680370024000801b210a040a00dc01300120084379801b021221ca00dc0130012008437988730036233c0008009067a)) (q (ReplayFast.packedGroup 6 0x3200ece650951004e66a80a48003000406080cd02d6040a000c00100620232006c051079e008a004c02900260144006800900320cec016801d025a18845b2878718ca041a00ec33b003a3c2a016c019014a103c19e8069004604fc08380f707821cfa014c01300a20034004801907b2205c01480a500d2008c07b83cf1dcd00a600c833b00d2008c09680f7079e2c0200ec33d07f63e9c6a485e50169004e7708013067a003400483fb00f9004e028800900320fec6ad84110b5e331c7f380d5067602a2006c02500130d0c644801706860024006808903fe0814047862902ae01440098d5f0132099428685bf029e021c22b802880270034047862900b2002474f834310610036004800300b20d0c1fd80130082050406d80c706860474007800d1b320bb2006c0c7023a019c64e8e0d01b6034c1df834301420034692801d00863e7c2f484830ac2157c0a785c70059010e1a18bf0803b18a45f8400d803a3e7c3508c35001a40a42998168803b0efc00e8d150c520b8470780ad005a171c0a786bf0ac22a72016c095014e01e40ad809b046602ba00ec02d003901061a181428027002400180590686004c09d800700a23e8c6c0804c8027002402c8d81068613dc02680508013000c02c834300120fec158804f00b6020400982f101a609942df8eb50dae1b6c7d383430562034c13285bf1d6a17040638d5f0082003c5c18f6d0086052c0518d090292012423680e500c204246e780ea80830d0c02040818686099c0a1405b85620d0c17582ed018e036c6cd8d4d1d6a02045c186db0cc634cc02180a319be17bc0b9850d001e15842ae847b02d1013e1588059068602ea016d029001a10f40b3401d829e11041438250801b1584006843d08d900261fd8c4b20aa00241a18da10dda105c06b80591cf615f42bd821f027605bc00e820303ea31dc15a86d900ce14bc0b28d251d4e1b7200ec9010013415400583fb0012006c0be8e0107b6421437980cb1aca42c4530801d0d96081c027805b0dae18a40ab802d00e22c0a054c40f02b9017e1ff8343017a03241588eed02ee02a402f8f4506860502062c2df00c6331a038cbcd025e03ec03840c383b6084c0b08b0a803f0bd405285af01860b7c00f86c108220fac1f68df08187348416f40bb9e4602240998a86816b343c27c40ad974230f43358bf480ff01fc1e883cf016101fe05683d30199014e071809b079a04f2023d0650682008c0288047009637b41fe8935130e195c0a6872b016d011e02983d9017e41941a08047016e0fec03f404780a2008c1df82bd066e093c26782a301fe04ac02388fc81673e7c5b5407f8562371c5c18c371a720d4c43e832080f7064c35080011625014e1a0906515ee014c02880b7049e0cdc2564053a0ca008a01ac1cb21bd00c60b180c28007000c02840178686322a001c175198e0b7c84685af026a056400b801f00060fec06e8411023600c47488aff07560f74244810f011e30340bc4031826a05642d782df198e007c001801702ea423469282e102f20994019804c803f0ecc6ae86dc8007000c00b813502b205d41988cc7020a0b7c03f8629003e07043908611029a014a00fc003026a05640ba833102da3ca405d4003826a05640ba833105be066c663908d08161b0473084fb02da0f740798489019e02ec05a810f011e07f42d280031536007c0594017826a056416f908d0b5e00c42258017077237e47718e91006a39b403d4035998e0b7c20586c109f61aea018c13502b205d41988cc7020a16bc79882df211a0fec27d84111cc239b406281c10fe60eac1d286fb0dba0b541c790771a9a0e6c308803500621f6404340c5a11a16bc1ee810f0306031209ac175066216bc09a816d016e0d0c0bd86211cda2d920bdd08d02ea04d40b680b706860cc406e84891e1505e61a1846b20ed04d61fc8cc7020a0b7c84685af0fe6365c3db83d502620d0c09a8e5d05760c6c68e850305fa170431b889304fe329c617814d0cdd05d6846812c82db423409682bd198e03c416f819b211a16bc0108107080a0bec3a3875902da0fe4028813f07923d3c1cc86a5068e35dc36e416d8042331c0788107080a0bec3a2802306923f22054c2b3018e02a424b901082230f447de40dd998e041406e880a821f05b403285af198e0b7c5ab8e3b02223cc47818105035e07dc7fd817502b210442b183fb021e053432b814318422b4c01d8463182d05d60b685af1e06044471d8ee116ae42340328c890912158c1a1817908d905b603285af198e0b7c7988105035e0d2c0b683db033105b60ac8b5705be06bc663810506963fec71d8ee1211a1224232803b0285051e198832d0139043673b821081bb0d0c1fd860d09f503166a68d171d2216ec7538650814b04b419e80c500a202dc01380a501b9037e01380dd8fa2008a062c0c502590296207833d014a0314206898701ba02dc0288d3d1b2a364c6338023029a012c7e980b901fe05ac56e8adb054e2a1206ec33d014a37e469e8d9300a22a645bb82a7173103161a08018814b0d0401240919f023e5a00bc5bf1ee5002e00585ad0476070c7988d83012208fc80e83af02b2005c0a140918032002c2d6823b014a0ff404890bd043e047c0e18e3b1e62360c7b580271085029600585ad0476024485e8eff067a005c09340918016) (ReplayFast.packedGroup 6 0x74c01b83dd164500a6014801b07fa0094013811f003a1bcc0ed85a7034205c403f859711b6054c7ae81eb08121c340968c531b5e03c479b81e31e5a010c59040298016009401a401d803a00a403440358b12026a00ec003001600c41ac8037005e16b408f801d025a0ccc01a840f16e100d60ed800b198e08ec5848f6b0d45007608f800b00620d642d682f5014a00745b08339016e0fec5c18cc7047600e401a83b10dba170c699401d823e0072014c0290452047c6e0803d014a103c731803101ee0f4457a403d8452047c01e8119179a3164096403d80521ae46e085ab023e009c11481db007a00fc0218b60807f0ff462590e703c6015c7f2806300bd00f608f80270452076c01e4029823e076c1148027005200f6017802101f22be45878fe509ea063a014c1db004e247c012c0290026002408f8025014a0bd4207832900360ff4005819b1e5a2a4402980f70812363c02a403787a20f2c085401b823e00dc00d803e806f00dc01e855f007f014403980be807b010408f802500b201940358009002600fc350803c808300dc740855b00b100de01b807300a100de01b806f023e010405f4037801601f402d8009006d016e037811f017e016c036807109ea04647ad833d15ee01d40938ce908a2367a038c06f1e6e0cf40388af880db004c05f806f023e049c8168eb1039e33a4036407d80fa009c1ee8c4b00264242036c06f20c20784036407d98963a043ab806b029e1a840098b6a80db2bbc0928b208083006c1ec8d1a807b18a40ab8bfa80530b7c20780a505ea00b400c8329068a0094004807f017e09bc014806901ee068457a86f3217e35746e04013805a004a006c06b001a2f9a00fc1bf19ed000e00180190b5e002c0258ee1017e009400f803100fe00f4207823d00da0b7a01ec0030032002c77080bf004a007c0968333005e331c01e840b05be031458481c10d823dac421403d804a00f200fc5af003e08f201ec051004600640ed802f00e60f3419d8ab301222c5201dc46901a223ca017c04b02c200c2015c003005301a40cf8106803b009400c8e3b017e00c401585af1e62331c02f802f01c200ec772809705be2a3404f800b0082135c00e8f8516ae3174014402b9c76006400582df0b5e3cc4012807d0002165466884951da6132c01e84b7024e34b40498cab167600ac748407d85be070c7228cc7014a103417a8e1f20be00d201ece3b001616bc01e8cd1004a000201ec4931c76009417a80a51dfe10bc722800b00023ddc7c2855b01fa00f403087d3058202da000c6a10002064c0a78b1280f3000c00c4075867a0ac41fd84a51d963f9464182eb06ee36fa036cf6b0185006e00d86f280d70024021405f813e33a477f811680bb017c00c405980ca016c0584055801604a4055905b20a626c40898120809f15c42b68ef6805b0d0c05b802d000604ac0348059014900b601681590686013c0018069068202941ed805100aa041c09f8397079203a46e68b4a80ab02dc028800300d204c431080210cc201d43a587250d0e066c14a86d71735013e05f8343016e00b40ac8ded00a2012c00183f700d2103c310848107a6013c5ba402d81fe02940ac834307f201541ed81850a5218a402e834d0c5e01f473b85750f5200b202ec2f502b201541ed81850a5218a41a183f91e763f64028805d09ae15742d58c6121d6043409b813901120d2c0bf83ef0afe406202ecbdd0686056479d8185000617dc02e820703b201ac016405d86863cec0c281370272361c1a589071cee1a6c6668fa080ab103c17a805d00060d0c194806d00f202043c3862900aa10ac2fb8c47029a195c828408186860ca400182f500ba01b403c8dcd010101e6001809d0136374c03c4081828a2f747a4834302720b74483814d0a49015626b834302b20fe479d805d0f0e18a42ad85ab1cd61a6c5d985eb209e179428383ef00a20534828813702720152036c15503a601b40a2826e80db074c0aa8095059a02c202ec15907f2000c1a1813107aa3cec03e808100da3ccc30b805d005901b60ac800306860fe41ea8f3b00fa02044ce813100da354c016408181ce056203ec34d0bee14146aa407b87b201de102805100ee0064047800907b634f40ac808701061a840a7807b00fa30fc2e2808c80fb020403e8122810701dc00c83db02b2002404780510142020c31480a2810707fc102850d0106022404782771eae3c842df856f087a03b41a540a39a7a056441840a180a200241ed8d3d00ee00641cd8f2102b2023c6488830810f01dc00c83db02b2002469e8083011e01440fc820503fe036431480a1010e0e6c0518cbb1e95028e1cd8c0508ea14ca050c6a1029e2f5416182468133143426b87d7188d02365e08be105022fe2043c4d70a1615ec32a40158686005203bc0090086047c1ed80091a7a01440ff840f00ee033c3108b4116122d941b080b280ef00641ed80091a7a037c028406580ee0192040c55100c901f62a3806480f7188c03240058806001203ac32d1c15019e08a86a280c7018c70c406185620fec1f8405b80ea019202cc2d30041001e1a1803d000e1b3200ac6fb0725003e00a800f0239001e1a180d3199e001a024c049016d013e0988106809300846e9812c80870ce419d809c8083053c03d4031804e008a016c485005311b4032400d804e))) (q (q (ReplayFast.packedGroup 4 0xb400b86290bfa0f7423c808b010a005400e85ab09be39b4297852d197a12bc6d6401d801602fc0aa81d31652321c2344001803a006c0128d890016000c00c802d0c52021423f802703a632fc65e85ab1cd6179c04c802907ba4244000402987f20e32013c027003618a423f847d08f23dd400e80251b12002c01480ef1d0639ac29785e702aa3aec01d8b34805302fc0a6802916622cbc14080508053000c0158018804f006c314847f08fa11e47ba801d004a000c00c802d004e05345b340278c52002c0018019005a03bc7418e6b0a5e179c0aa80bf1d7611a459940258006011400c401d8016000c00c8047009201a200dc73300a1004e0168140801b0f7400b400b80f2000e00180bf0012004c00583d90019002e0048013001202dc005804b020e01ac01880b900420f146c88b5d00d201ec2d78cc700a20354054400b80d600c41ac802500363a040a786a1157a01dc8484003803a00a400583390666076c034812d000602dc0308307190a052c16f400b8052002c0178027003a076c01a8b0900d2000c30182de806b00a4013800b0062012c00e81db081e01a400182df006e37dc061402983b6002c08f8229003a1bcc0d08027006200bc0148035014a102408840359642019c584402986760142005c027003a00a400581db02aa) (ReplayFast.packedGroup 3 0x4b2000c001000600640168b648023003c001805c801f02dc02880010006006401684a0801302fc0018019005a322400480b70046003c0018019005a23f4028400f800600640078047001200040168051206a34f4026400f800604b40048147003200040168f0b00a1000600180190002003c7ce85c50025003e0018019005a00043058047209a33640a040018002006c0058003003200b4007830b006617ac1ff80091b2e005c68a862905c239ac1b58d731efe02142c081d302a20fc2007c01b00060064000801d0c52022c1fd8085002a011c016812d0016003c0088605071d0076000800907f6006c00580030032)) (q (ReplayFast.packedGroup 2 0x13c68240018002008a002c00d0002003c00481db0016000c00c802d0806035c023909120b604b407a80051fda36cc1f780110d7237043d583bd000e007a008c0030002053c00481db001600640168bff0ace11a45fc8b390662057c057400d8012076c00780010006003400c40018022014431080010662) (ReplayFast.packedGroup 1 0x5001a000c00c8009008e04b4025800b000201a401086e302021c7c39187150f06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25984 : (runProg 6 (evenMask 217) (s25984,get4 s25984 0) p25984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h62 h64 h80 h84 h96 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s25984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z606,(R (R Z5492 u62 62) u126 126),Z606,Z606⟩,⟨(R u93 Z1532 93),(R (R Z7707 u40 40) u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2590 49)⟩,⟨⟨Z167,(R (R Z4878 u103 103) u112 112),Z167,Z167⟩,⟨Z990,(R (R (R Z5845 u62 62) u112 112) u126 126),Z990,Z990⟩,(R Z1865 u104 104),(R u113 Z2921 113)⟩,⟨⟨Z320,Z5067,Z320,Z320⟩,⟨Z1167,Z7107,Z1167,Z1167⟩,Z2178,Z3372⟩,⟨⟨Z499,(R (R (R Z5290 u62 62) u103 103) u126 126),Z499,Z499⟩,⟨Z1350,(R (R Z7455 u16 16) u80 80),Z1350,Z1350⟩,(R u109 Z2318 109),Z3683⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4665 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z5575 u62 62) u126 126),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7771 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u65 Z226 65),Z4925,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1006,Z6801,Z1006,Z1006⟩,(R Z1947 u40 40),(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z354,Z5109,Z354,Z354⟩,⟨(R Z1196 u95 95),(R (R Z7295 u16 16) u80 80),(R Z1196 u95 95),(R Z1196 u95 95)⟩,Z2222,Z3463⟩,⟨⟨Z519,(R Z5334 u84 84),Z519,Z519⟩,⟨Z1385,(R (R Z7481 u16 16) u80 80),Z1385,Z1385⟩,(R u45 Z2384 45),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4753,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5632,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,Z7824,Z1763,Z1763⟩,Z2744⟩,⟨⟨Z267,Z4959,Z267,Z267⟩,⟨Z1108,Z6833,Z1108,Z1108⟩,Z1996,(R u60 Z3060 60)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z5176 u62 62) u126 126),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1235 96),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2247,Z3533⟩,⟨⟨Z550,(R (R (R Z5380 u62 62) u84 84) u126 126),Z550,Z550⟩,⟨Z1415,Z7549,Z1415,Z1415⟩,(R u113 Z2507 113),Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4797 u62 62) u84 84) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z931 u84 84),Z5755,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1821,(R u56 Z2797 56)⟩,⟨⟨Z292,Z5022,Z292,Z292⟩,⟨Z1136,(R (R Z6933 u16 16) u80 80),Z1136,Z1136⟩,Z2133,Z3319⟩,⟨⟨Z471,Z5241,Z471,Z471⟩,⟨Z1327,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u104 104),Z1327,Z1327⟩,Z2283,Z3591⟩,⟨⟨Z574,(R Z5438 u112 112),Z574,Z574⟩,⟨(R u29 Z1469 29),Z7615,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2531 49),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4413 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z613 u80 80),Z5515,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),Z7718,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2604 113)⟩,⟨⟨Z178,(R (R (R Z4896 u62 62) u112 112) u126 126),Z178,Z178⟩,⟨Z994,(R (R Z6764 u16 16) u80 80),Z994,Z994⟩,(R Z1869 u104 104),(R u113 Z2939 113)⟩,⟨⟨Z331,(R Z5076 u84 84),Z331,Z331⟩,⟨Z1172,(R (R Z7190 u16 16) u80 80),Z1172,Z1172⟩,Z2184,Z3399⟩,⟨⟨Z503,(R (R Z5301 u62 62) u126 126),Z503,Z503⟩,⟨Z1356,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z1356,Z1356⟩,Z2329,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4688 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z724,Z5592,Z724,Z724⟩,⟨Z1736,(R (R Z7797 u40 40) u104 104),Z1736,Z1736⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z244 u77 77),(R (R Z4935 u62 62) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1014,(R (R Z6810 u40 40) u104 104),Z1014,Z1014⟩,Z1957,(R u60 Z3007 60)⟩,⟨⟨(R Z374 u16 16),Z5129,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1201,(R (R Z7300 u16 16) u80 80),Z1201,Z1201⟩,Z2230,Z3488⟩,⟨⟨Z529,(R (R Z5344 u84 84) u103 103),Z529,Z529⟩,⟨Z1394,Z7494,Z1394,Z1394⟩,(R u45 Z2397 45),Z3771⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4768 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5645 u62 62) u112 112) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1783,Z2753⟩,⟨⟨Z277,Z4973,Z277,Z277⟩,⟨Z1117,Z6841,Z1117,Z1117⟩,(R Z2002 u40 40),(R u60 Z3067 60)⟩,⟨⟨(R u65 Z440 65),(R Z5194 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R (R Z7411 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 Z2252 60),Z3540⟩,⟨⟨Z556,(R (R Z5390 u84 84) u103 103),Z556,Z556⟩,⟨(R u60 Z1422 60),Z7567,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2511 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4814,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,(R Z5774 u112 112),Z936,Z936⟩,Z1828,(R u56 Z2841 56)⟩,⟨⟨Z296,(R Z5030 u103 103),Z296,Z296⟩,⟨Z1141,(R (R Z6941 u16 16) u80 80),Z1141,Z1141⟩,Z2157,Z3326⟩,⟨⟨Z476,(R Z5250 u103 103),Z476,Z476⟩,⟨Z1333,(R (R Z7430 u16 16) u80 80),Z1333,Z1333⟩,(R (R Z2293 u112 112) u124 124),Z3632⟩,⟨⟨Z585,(R Z5449 u112 112),Z585,Z585⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7637,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2551 113),(R (R Z4113 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4508 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),Z5545,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z7735,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z188 u84 84),Z4912,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z998,(R (R Z6782 u16 16) u80 80),Z998,Z998⟩,(R u45 Z1885 45),(R u60 Z2950 60)⟩,⟨⟨Z343,(R Z5081 u84 84),Z343,Z343⟩,⟨Z1180,(R (R Z7195 u16 16) u80 80),Z1180,Z1180⟩,Z2188,Z3434⟩,⟨⟨Z507,(R Z5318 u84 84),Z507,Z507⟩,⟨Z1360,(R (R Z7468 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2336 45),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4734,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z5612 u112 112),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1752,(R (R Z7803 u40 40) u104 104),Z1752,Z1752⟩,(R u113 Z2714 113)⟩,⟨⟨Z255,(R Z4940 u84 84),Z255,Z255⟩,⟨(R u93 Z1070 93),Z6815,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1970,(R u127 Z3037 127)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5136 u62 62) u126 126),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u56 Z1208 56),Z7327,(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2238,Z3498⟩,⟨⟨Z541,(R Z5353 u84 84),Z541,Z541⟩,⟨Z1402,Z7501,Z1402,Z1402⟩,(R (R Z2456 u40 40) u64 64),Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4777,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z905,(R (R Z5678 u62 62) u126 126),Z905,Z905⟩,Z1800,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z284,(R Z4994 u103 103),Z284,Z284⟩,⟨Z1125,(R (R Z6857 u40 40) u104 104),Z1125,Z1125⟩,(R u45 Z2090 45),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z455 u77 77),(R (R (R Z5206 u62 62) u84 84) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1287 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 Z2256 60),Z3566⟩,⟨⟨Z560,(R Z5397 u84 84),Z560,Z560⟩,⟨(R u60 Z1429 60),Z7573,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2515 113),Z3863⟩⟩,⟨⟨⟨Z152,Z4831,Z152,Z152⟩,⟨Z962,(R (R Z5800 u62 62) u126 126),Z962,Z962⟩,(R Z1839 u40 40),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z300,(R (R Z5040 u62 62) u126 126),Z300,Z300⟩,⟨Z1145,(R (R Z7069 u16 16) u80 80),Z1145,Z1145⟩,Z2165,Z3335⟩,⟨⟨Z488,Z5268,Z488,Z488⟩,⟨Z1341,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z1341,Z1341⟩,(R u45 Z2299 45),Z3644⟩,⟨⟨(R Z591 u16 16),(R Z5473 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z7663 u40 40) u104 104),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,(R u113 Z2555 113),(R (R Z4183 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4615 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R Z5560 u103 103),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7745 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2628⟩,⟨⟨(R Z193 u84 84),(R (R Z4919 u62 62) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1002,(R (R Z6788 u16 16) u80 80),Z1002,Z1002⟩,(R Z1920 u103 103),Z2982⟩,⟨⟨(R Z350 u103 103),Z5093,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1187,Z7245,Z1187,Z1187⟩,Z2212,Z3455⟩,⟨⟨Z511,(R Z5328 u84 84),Z511,Z511⟩,⟨Z1381,(R (R Z7474 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2364 109),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z5625 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1756,(R (R Z7808 u40 40) u104 104),Z1756,Z1756⟩,(R Z2731 u125 125)⟩,⟨⟨Z261,(R Z4946 u84 84),Z261,Z261⟩,⟨(R u93 Z1083 93),Z6823,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z1974 u104 104),(R u127 Z3044 127)⟩,⟨⟨Z391,(R Z5166 u103 103),Z391,Z391⟩,⟨(R u56 Z1217 56),Z7380,(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2242,Z3512⟩,⟨⟨Z545,(R (R Z5374 u84 84) u103 103),Z545,Z545⟩,⟨(R Z1409 u95 95),Z7509,(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4787 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z926,(R Z5693 u112 112),Z926,Z926⟩,Z1815,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z288,Z5014,Z288,Z288⟩,⟨Z1132,Z6871,Z1132,Z1132⟩,(R u109 Z2115 109),(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z465,(R Z5230 u112 112),Z465,Z465⟩,⟨Z1307,(R (R Z7420 u16 16) u80 80),Z1307,Z1307⟩,(R u60 Z2262 60),Z3575⟩,⟨⟨Z564,(R (R (R (R Z5410 u62 62) u84 84) u112 112) u126 126),Z564,Z564⟩,⟨(R u96 Z1445 96),Z7582,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u49 Z2523 49),Z3875⟩⟩,⟨⟨⟨Z162,(R (R Z4847 u62 62) u126 126),Z162,Z162⟩,⟨(R Z984 u84 84),(R (R (R Z5826 u62 62) u103 103) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,Z1854,(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,⟨⟨Z309,Z5058,Z309,Z309⟩,⟨Z1154,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z1154,Z1154⟩,Z2174,Z3357⟩,⟨⟨Z495,(R (R Z5283 u62 62) u126 126),Z495,Z495⟩,⟨Z1345,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z1345,Z1345⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3672⟩,⟨⟨Z599,(R (R Z5483 u103 103) u112 112),Z599,Z599⟩,⟨(R u96 (R u93 Z1527 93) 96),Z7670,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,Z2574,(R (R Z4247 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z607,(R Z5494 u112 112),Z607,Z607⟩,⟨(R u93 Z1534 93),(R (R Z7708 u40 40) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2591 49)⟩,⟨⟨Z172,(R (R (R Z4881 u62 62) u103 103) u126 126),Z172,Z172⟩,⟨Z991,(R (R (R Z5855 u62 62) u112 112) u126 126),Z991,Z991⟩,(R Z1866 u104 104),(R u113 Z2927 113)⟩,⟨⟨Z323,(R (R Z5071 u62 62) u126 126),Z323,Z323⟩,⟨Z1169,(R (R Z7146 u40 40) u104 104),Z1169,Z1169⟩,Z2179,Z3385⟩,⟨⟨Z500,Z5292,Z500,Z500⟩,⟨Z1353,(R (R Z7459 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2319 109),Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4667 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R (R Z5579 u62 62) u112 112) u126 126),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1712,Z7776,Z1712,Z1712⟩,(R u60 Z2648 60)⟩,⟨⟨(R u65 Z227 65),(R Z4929 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1007,Z6803,Z1007,Z1007⟩,(R Z1948 u40 40),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z356,(R (R Z5113 u62 62) u126 126),Z356,Z356⟩,⟨(R Z1198 u95 95),(R (R Z7296 u16 16) u80 80),(R Z1198 u95 95),(R Z1198 u95 95)⟩,Z2223,Z3464⟩,⟨⟨Z522,(R (R Z5335 u84 84) u112 112),Z522,Z522⟩,⟨Z1388,(R (R Z7483 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2386 45),Z3762⟩⟩,⟨⟨⟨Z87,Z4755,Z87,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5633 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1765,(R u56 Z2746 56)⟩,⟨⟨Z270,Z4960,Z270,Z270⟩,⟨Z1111,Z6834,Z1111,Z1111⟩,(R Z1998 u40 40),(R u60 Z3061 60)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z5181 u62 62) u126 126),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1241 96),(R (R Z7404 u16 16) u80 80),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u60 Z2248 60),Z3536⟩,⟨⟨Z551,(R Z5384 u84 84),Z551,Z551⟩,⟨Z1416,Z7552,Z1416,Z1416⟩,(R u113 Z2508 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),(R (R Z5759 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1822,(R u127 Z2828 127)⟩,⟨⟨Z293,Z5023,Z293,Z293⟩,⟨Z1137,(R (R Z6934 u16 16) u80 80),Z1137,Z1137⟩,Z2136,Z3320⟩,⟨⟨Z472,(R Z5242 u112 112),Z472,Z472⟩,⟨Z1328,(R (R Z7427 u16 16) u80 80),Z1328,Z1328⟩,(R (R Z2289 u112 112) u124 124),Z3594⟩,⟨⟨Z579,(R (R Z5441 u62 62) u126 126),Z579,Z579⟩,⟨(R u29 Z1473 29),Z7618,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2532 49),(R (R Z4041 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4416 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),(R Z5516 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7720,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u113 Z2605 113)⟩,⟨⟨Z180,(R Z4905 u84 84),Z180,Z180⟩,⟨Z995,(R (R Z6779 u16 16) u80 80),Z995,Z995⟩,(R Z1870 u104 104),(R Z2942 u125 125)⟩,⟨⟨Z332,(R Z5078 u84 84),Z332,Z332⟩,⟨Z1173,(R (R Z7191 u16 16) u80 80),Z1173,Z1173⟩,Z2185,Z3412⟩,⟨⟨Z504,(R (R (R Z5305 u62 62) u112 112) u126 126),Z504,Z504⟩,⟨Z1357,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z1357,Z1357⟩,(R u45 Z2330 45),Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4703 u62 62) u112 112) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z5593 u112 112),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1749,(R (R Z7798 u40 40) u104 104),Z1749,Z1749⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z247,(R Z4937 u84 84),Z247,Z247⟩,⟨Z1015,Z6811,Z1015,Z1015⟩,Z1960,(R u60 Z3008 60)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5130 u103 103),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1204,(R (R Z7301 u16 16) u80 80),Z1204,Z1204⟩,Z2235,Z3489⟩,⟨⟨Z530,(R Z5345 u84 84),Z530,Z530⟩,⟨Z1396,Z7495,Z1396,Z1396⟩,(R u127 (R u109 Z2420 109) 127),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4770,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5667 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1788,(R Z2759 u62 62)⟩,⟨⟨Z281,(R (R Z4977 u62 62) u126 126),Z281,Z281⟩,⟨Z1119,Z6842,Z1119,Z1119⟩,Z2083,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z446 65),(R Z5196 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2253,Z3542⟩,⟨⟨Z557,(R (R Z5391 u84 84) u103 103),Z557,Z557⟩,⟨(R u60 Z1423 60),(R (R Z7570 u40 40) u104 104),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2512 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4820,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z941,(R (R Z5777 u62 62) u126 126),Z941,Z941⟩,Z1833,(R u56 Z2844 56)⟩,⟨⟨Z297,(R (R (R Z5034 u62 62) u103 103) u126 126),Z297,Z297⟩,⟨Z1142,(R (R Z7009 u40 40) u104 104),Z1142,Z1142⟩,Z2158,Z3327⟩,⟨⟨Z478,Z5251,Z478,Z478⟩,⟨Z1335,(R (R Z7431 u16 16) u80 80),Z1335,Z1335⟩,(R (R Z2294 u112 112) u124 124),Z3639⟩,⟨⟨(R Z586 u16 16),(R (R Z5452 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1485 93),Z7638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2552 113),(R (R Z4115 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4556,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z671,(R Z5546 u112 112),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7741 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2615 113)⟩,⟨⟨Z189,Z4914,Z189,Z189⟩,⟨Z999,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z999,Z999⟩,(R u109 Z1905 109),(R u60 Z2961 60)⟩,⟨⟨Z347,(R Z5082 u84 84),Z347,Z347⟩,⟨Z1181,(R (R Z7199 u16 16) u80 80),Z1181,Z1181⟩,Z2189,Z3451⟩,⟨⟨Z508,(R Z5321 u84 84),Z508,Z508⟩,⟨Z1369,(R (R Z7469 u16 16) u80 80),Z1369,Z1369⟩,(R u45 Z2338 45),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4735 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z750 u13 13),(R (R Z5615 u62 62) u126 126),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1753,(R (R Z7804 u40 40) u104 104),Z1753,Z1753⟩,(R u113 Z2719 113)⟩,⟨⟨Z256,(R Z4942 u84 84),Z256,Z256⟩,⟨(R u93 Z1076 93),Z6818,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1971 u104 104),(R u127 Z3038 127)⟩,⟨⟨Z380,(R (R Z5155 u62 62) u126 126),Z380,Z380⟩,⟨(R u56 Z1211 56),Z7336,(R u56 Z1211 56),(R u56 Z1211 56)⟩,Z2239,Z3503⟩,⟨⟨Z542,(R (R Z5355 u84 84) u103 103),Z542,Z542⟩,⟨Z1406,Z7505,Z1406,Z1406⟩,(R (R Z2457 u16 16) u40 40),Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4779 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z906,(R Z5680 u103 103),Z906,Z906⟩,(R Z1812 u103 103),(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z285,Z4996,Z285,Z285⟩,⟨Z1127,(R (R Z6858 u40 40) u104 104),Z1127,Z1127⟩,(R u45 Z2095 45),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z459,Z5209,Z459,Z459⟩,⟨(R u93 Z1292 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 Z2258 60),Z3570⟩,⟨⟨Z561,(R (R (R Z5401 u62 62) u84 84) u126 126),Z561,Z561⟩,⟨(R u60 Z1433 60),Z7574,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2516 113),Z3864⟩⟩,⟨⟨⟨Z158,(R (R Z4836 u62 62) u126 126),Z158,Z158⟩,⟨Z979,(R (R Z5805 u62 62) u126 126),Z979,Z979⟩,(R Z1843 u40 40),(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z302,(R Z5042 u112 112),Z302,Z302⟩,⟨Z1147,(R (R Z7070 u16 16) u80 80),Z1147,Z1147⟩,Z2166,Z3339⟩,⟨⟨Z489,(R Z5272 u112 112),Z489,Z489⟩,⟨Z1342,(R (R Z7437 u16 16) u80 80),Z1342,Z1342⟩,(R u45 Z2302 45),Z3649⟩,⟨⟨Z593,(R (R Z5479 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1505 29),(R (R Z7664 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2556 113),(R (R Z4184 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4616 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R (R (R Z5564 u62 62) u103 103) u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7748,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u1 Z195 1),(R Z4921 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1003,Z6794,Z1003,Z1003⟩,Z1924,Z2992⟩,⟨⟨(R Z351 u103 103),Z5096,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1190,(R (R Z7265 u40 40) u104 104),Z1190,Z1190⟩,Z2214,Z3458⟩,⟨⟨Z512,(R Z5331 u84 84),Z512,Z512⟩,⟨Z1382,(R (R Z7475 u16 16) u80 80),Z1382,Z1382⟩,(R (R Z2381 u112 112) u126 126),Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4744,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R Z5626 u103 103),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨Z1760,(R (R Z7809 u40 40) u104 104),Z1760,Z1760⟩,Z2734⟩,⟨⟨Z262,(R (R Z4947 u84 84) u112 112),Z262,Z262⟩,⟨Z1091,Z6824,Z1091,Z1091⟩,Z1975,(R Z3049 u124 124)⟩,⟨⟨(R Z400 u80 80),(R (R (R Z5170 u62 62) u103 103) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1220 56),(R (R Z7398 u16 16) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,Z2243,Z3527⟩,⟨⟨Z546,(R Z5375 u84 84),Z546,Z546⟩,⟨(R Z1411 u95 95),Z7516,(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4789 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R (R Z5696 u62 62) u126 126),Z927,Z927⟩,(R Z1817 u103 103),Z2787⟩,⟨⟨Z289,Z5015,Z289,Z289⟩,⟨Z1133,Z6906,Z1133,Z1133⟩,(R u109 Z2116 109),(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z466,(R (R Z5233 u62 62) u126 126),Z466,Z466⟩,⟨Z1321,(R (R Z7421 u16 16) u80 80),Z1321,Z1321⟩,Z2270,Z3578⟩,⟨⟨Z565,(R (R Z5429 u62 62) u126 126),Z565,Z565⟩,⟨(R u96 Z1451 96),Z7583,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u49 Z2526 49),Z3881⟩⟩,⟨⟨⟨Z164,(R (R Z4866 u62 62) u126 126),Z164,Z164⟩,⟨(R Z985 u84 84),(R (R (R (R Z5830 u62 62) u103 103) u112 112) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1858,Z2893⟩,⟨⟨Z310,Z5063,Z310,Z310⟩,⟨Z1155,(R (R Z7075 u16 16) u80 80),Z1155,Z1155⟩,Z2175,Z3359⟩,⟨⟨Z496,(R Z5285 u103 103),Z496,Z496⟩,⟨Z1347,(R (R Z7446 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2313 109),Z3675⟩,⟨⟨Z600,(R (R (R Z5486 u62 62) u103 103) u126 126),Z600,Z600⟩,⟨(R u96 (R u93 Z1528 93) 96),Z7675,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u49 Z2579 49),(R (R Z4248 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z611,(R (R Z5497 u62 62) u126 126),Z611,Z611⟩,⟨(R u29 Z1564 29),(R (R Z7709 u40 40) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2602 113)⟩,⟨⟨Z174,(R (R Z4887 u62 62) u126 126),Z174,Z174⟩,⟨Z992,Z6714,Z992,Z992⟩,(R Z1867 u104 104),(R u113 Z2928 113)⟩,⟨⟨Z328,(R Z5073 u84 84),Z328,Z328⟩,⟨Z1170,(R (R Z7148 u40 40) u104 104),Z1170,Z1170⟩,Z2182,Z3393⟩,⟨⟨Z501,(R (R Z5296 u62 62) u126 126),Z501,Z501⟩,⟨Z1354,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z1354,Z1354⟩,(R u109 Z2322 109),Z3686⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4668 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z5589,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1723,Z7779,Z1723,Z1723⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z232 65),Z4930,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1008,Z6806,Z1008,Z1008⟩,(R Z1950 u40 40),Z2999⟩,⟨⟨Z359,(R Z5122 u112 112),Z359,Z359⟩,⟨(R Z1199 u95 95),(R (R Z7298 u16 16) u80 80),(R Z1199 u95 95),(R Z1199 u95 95)⟩,Z2224,Z3465⟩,⟨⟨Z524,(R (R (R Z5338 u62 62) u84 84) u126 126),Z524,Z524⟩,⟨Z1389,Z7489,Z1389,Z1389⟩,(R u45 Z2393 45),Z3763⟩⟩,⟨⟨⟨Z88,Z4761,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5636 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1770,(R u56 Z2747 56)⟩,⟨⟨Z275,(R (R Z4964 u62 62) u126 126),Z275,Z275⟩,⟨Z1114,Z6839,Z1114,Z1114⟩,(R Z1999 u40 40),(R u60 Z3062 60)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5185 u62 62) u112 112) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z7405 u16 16) u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,Z2249,Z3538⟩,⟨⟨Z554,(R (R Z5385 u84 84) u112 112),Z554,Z554⟩,⟨(R u60 Z1417 60),Z7554,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2509 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4801,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),Z5768,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1826,(R u127 Z2831 127)⟩,⟨⟨Z294,(R (R Z5027 u62 62) u126 126),Z294,Z294⟩,⟨Z1139,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z1139,Z1139⟩,Z2150,Z3321⟩,⟨⟨Z473,(R (R Z5245 u62 62) u126 126),Z473,Z473⟩,⟨Z1329,(R (R Z7428 u16 16) u80 80),Z1329,Z1329⟩,(R Z2290 u112 112),Z3613⟩,⟨⟨Z580,Z5445,Z580,Z580⟩,⟨(R u29 Z1474 29),Z7620,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2549 113),(R (R Z4043 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4461 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z615,(R (R Z5519 u62 62) u126 126),Z615,Z615⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z7733 u40 40) u104 104),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u113 Z2612 113)⟩,⟨⟨Z182,Z4907,Z182,Z182⟩,⟨Z996,(R (R Z6780 u16 16) u80 80),Z996,Z996⟩,Z1871,Z2946⟩,⟨⟨Z334,(R Z5079 u84 84),Z334,Z334⟩,⟨Z1175,(R (R Z7193 u16 16) u80 80),Z1175,Z1175⟩,Z2186,Z3432⟩,⟨⟨Z505,(R Z5313 u84 84),Z505,Z505⟩,⟨Z1358,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z1358,Z1358⟩,(R u45 Z2331 45),Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4704 u62 62) u112 112) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z5596 u62 62) u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1750,(R (R Z7800 u40 40) u104 104),Z1750,Z1750⟩,Z2681⟩,⟨⟨Z250,(R Z4938 u84 84),Z250,Z250⟩,⟨Z1042,Z6812,Z1042,Z1042⟩,Z1967,(R u60 Z3009 60)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5131,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u56 Z1205 56),(R (R Z7302 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2236,Z3495⟩,⟨⟨Z531,(R (R Z5347 u84 84) u112 112),Z531,Z531⟩,⟨Z1400,Z7496,Z1400,Z1400⟩,(R u109 Z2421 109),Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4772,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,(R (R Z5670 u62 62) u126 126),Z883,Z883⟩,Z1789,Z2770⟩,⟨⟨Z282,(R Z4986 u112 112),Z282,Z282⟩,⟨Z1122,(R (R Z6848 u40 40) u104 104),Z1122,Z1122⟩,(R u45 Z2084 45),(R u60 Z3072 60)⟩,⟨⟨(R u65 Z447 65),(R Z5198 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 Z2254 60),Z3543⟩,⟨⟨Z558,(R (R (R Z5392 u84 84) u103 103) u112 112),Z558,Z558⟩,⟨Z1427,Z7571,Z1427,Z1427⟩,(R u113 Z2513 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4821 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z959,(R (R (R Z5781 u62 62) u112 112) u126 126),Z959,Z959⟩,Z1834,(R u56 Z2847 56)⟩,⟨⟨Z298,Z5036,Z298,Z298⟩,⟨Z1143,(R (R Z7011 u40 40) u104 104),Z1143,Z1143⟩,Z2159,Z3328⟩,⟨⟨Z483,(R Z5253 u112 112),Z483,Z483⟩,⟨Z1336,(R (R Z7434 u16 16) u80 80),Z1336,Z1336⟩,(R u45 Z2297 45),Z3641⟩,⟨⟨(R Z588 u16 16),Z5467,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z7661 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2553 113),(R (R Z4116 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4583 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z5549 u62 62) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7742 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z190 u84 84),Z4915,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1000,(R (R Z6786 u16 16) u80 80),Z1000,Z1000⟩,(R u109 Z1906 109),(R u60 Z2962 60)⟩,⟨⟨(R Z348 u103 103),(R (R (R Z5086 u62 62) u84 84) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1184,Z7227,Z1184,Z1184⟩,Z2209,Z3452⟩,⟨⟨Z509,(R (R Z5322 u84 84) u112 112),Z509,Z509⟩,⟨Z1370,(R (R Z7470 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2360 109),Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4736,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z768,(R Z5620 u112 112),Z768,Z768⟩,⟨Z1754,(R (R Z7805 u40 40) u104 104),Z1754,Z1754⟩,(R u113 Z2720 113)⟩,⟨⟨Z258,(R (R Z4944 u84 84) u103 103),Z258,Z258⟩,⟨(R u93 Z1077 93),(R (R Z6821 u40 40) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z1972 u104 104),(R u127 Z3042 127)⟩,⟨⟨Z382,(R Z5157 u103 103),Z382,Z382⟩,⟨Z1213,(R (R Z7370 u40 40) u104 104),Z1213,Z1213⟩,Z2240,Z3505⟩,⟨⟨Z543,(R (R Z5358 u84 84) u112 112),Z543,Z543⟩,⟨(R Z1407 u95 95),Z7506,(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R (R Z2458 u16 16) u64 64),Z3828⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4782 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z907,(R (R (R Z5685 u62 62) u103 103) u126 126),Z907,Z907⟩,(R Z1813 u103 103),(R Z2783 u120 120)⟩,⟨⟨Z286,(R Z4997 u112 112),Z286,Z286⟩,⟨Z1128,Z6863,Z1128,Z1128⟩,(R u45 Z2096 45),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z460,(R (R Z5220 u62 62) u126 126),Z460,Z460⟩,⟨(R u93 Z1293 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 Z2259 60),Z3572⟩,⟨⟨Z562,(R (R Z5403 u84 84) u112 112),Z562,Z562⟩,⟨(R u96 Z1440 96),Z7575,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2518 113),Z3866⟩⟩,⟨⟨⟨Z159,(R Z4841 u103 103),Z159,Z159⟩,⟨Z980,(R (R (R Z5809 u62 62) u112 112) u126 126),Z980,Z980⟩,Z1848,(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨⟨Z304,(R (R Z5045 u62 62) u126 126),Z304,Z304⟩,⟨Z1148,(R (R Z7071 u16 16) u80 80),Z1148,Z1148⟩,Z2170,Z3351⟩,⟨⟨Z491,(R (R Z5275 u62 62) u126 126),Z491,Z491⟩,⟨Z1343,(R (R Z7438 u16 16) u80 80),Z1343,Z1343⟩,(R u45 Z2303 45),Z3651⟩,⟨⟨Z594,(R Z5481 u103 103),Z594,Z594⟩,⟨(R u29 Z1506 29),(R (R Z7665 u40 40) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2557 113),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4643 u62 62) u103 103) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z715,Z5566,Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7756,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R Z218 u13 13),Z4922,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1004,Z6799,Z1004,Z1004⟩,Z1931,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z352 u103 103),(R (R Z5100 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1193,(R (R Z7293 u16 16) u80 80),Z1193,Z1193⟩,Z2218,Z3460⟩,⟨⟨Z513,(R (R Z5332 u84 84) u103 103),Z513,Z513⟩,⟨Z1383,(R (R Z7476 u16 16) u80 80),Z1383,Z1383⟩,Z2382,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4745,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R (R Z5627 u103 103) u112 112),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1761,(R (R Z7813 u40 40) u104 104),Z1761,Z1761⟩,(R u56 Z2737 56)⟩,⟨⟨Z263,(R (R (R Z4950 u62 62) u84 84) u126 126),Z263,Z263⟩,⟨Z1095,Z6826,Z1095,Z1095⟩,(R Z1976 u104 104),(R u60 Z3054 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5172,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1229 96),(R (R Z7399 u16 16) u80 80),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u60 Z2245 60),Z3528⟩,⟨⟨Z547,(R Z5376 u84 84),Z547,Z547⟩,⟨(R Z1412 u95 95),Z7517,(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u49 Z2505 49),Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4791 u84 84) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z929,(R (R (R Z5700 u62 62) u112 112) u126 126),Z929,Z929⟩,Z1818,(R u56 Z2790 56)⟩,⟨⟨Z290,(R (R Z5019 u62 62) u126 126),Z290,Z290⟩,⟨Z1134,Z6911,Z1134,Z1134⟩,(R u109 Z2121 109),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z469,Z5237,Z469,Z469⟩,⟨Z1322,(R (R Z7423 u16 16) u80 80),Z1322,Z1322⟩,Z2272,Z3579⟩,⟨⟨Z567,Z5431,Z567,Z567⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z7606 u40 40) u104 104),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u49 Z2529 49),Z3984⟩⟩,⟨⟨⟨Z165,(R Z4868 u103 103),Z165,Z165⟩,⟨(R Z986 u84 84),(R Z5838 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1860,(R u49 Z2895 49)⟩,⟨⟨Z315,Z5064,Z315,Z315⟩,⟨Z1158,(R (R Z7076 u16 16) u80 80),Z1158,Z1158⟩,Z2176,Z3361⟩,⟨⟨Z497,(R Z5286 u103 103),Z497,Z497⟩,⟨Z1348,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z1348,Z1348⟩,(R u109 Z2314 109),Z3677⟩,⟨⟨Z601,Z5488,Z601,Z601⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z7705 u40 40) u104 104),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u49 Z2587 49),(R Z4276 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4364 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z612 u80 80),(R (R (R Z5501 u62 62) u112 112) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z7710 u40 40) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2603 113)⟩,⟨⟨Z176,(R (R Z4892 u62 62) u126 126),Z176,Z176⟩,⟨Z993,(R (R Z6749 u16 16) u80 80),Z993,Z993⟩,Z1868,(R u113 Z2934 113)⟩,⟨⟨Z329,(R Z5075 u84 84),Z329,Z329⟩,⟨Z1171,(R (R Z7149 u40 40) u104 104),Z1171,Z1171⟩,Z2183,Z3395⟩,⟨⟨Z502,(R Z5298 u112 112),Z502,Z502⟩,⟨Z1355,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z1355,Z1355⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4687 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z722 u77 77),Z5591,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1735,Z7784,Z1735,Z1735⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R u65 Z233 65),(R Z4932 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1009,Z6807,Z1009,Z1009⟩,Z1956,(R u60 Z3003 60)⟩,⟨⟨Z365,(R (R Z5125 u62 62) u126 126),Z365,Z365⟩,⟨(R Z1200 u95 95),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R Z1200 u95 95),(R Z1200 u95 95)⟩,Z2225,Z3467⟩,⟨⟨Z525,(R Z5340 u84 84),Z525,Z525⟩,⟨Z1390,Z7490,Z1390,Z1390⟩,(R u45 Z2395 45),Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4766 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5641 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1782,(R u56 Z2750 56)⟩,⟨⟨Z276,Z4967,Z276,Z276⟩,⟨Z1116,(R (R Z6840 u40 40) u104 104),Z1116,Z1116⟩,(R Z2001 u40 40),(R u60 Z3066 60)⟩,⟨⟨(R u65 Z434 65),(R Z5193 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R (R Z7406 u16 16) u80 80),Z1254,Z1254⟩,(R u60 Z2250 60),Z3539⟩,⟨⟨Z555,(R (R (R Z5388 u62 62) u84 84) u126 126),Z555,Z555⟩,⟨Z1421,Z7558,Z1421,Z1421⟩,(R u113 Z2510 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4811 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,(R (R Z5772 u62 62) u126 126),Z934,Z934⟩,Z1827,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z295,(R Z5029 u103 103),Z295,Z295⟩,⟨Z1140,(R (R Z6939 u16 16) u80 80),Z1140,Z1140⟩,Z2156,Z3325⟩,⟨⟨Z475,Z5249,Z475,Z475⟩,⟨Z1330,(R (R Z7429 u16 16) u80 80),Z1330,Z1330⟩,(R (R Z2291 u112 112) u124 124),Z3620⟩,⟨⟨Z581,Z5447,Z581,Z581⟩,⟨(R u29 Z1477 29),(R (R Z7635 u40 40) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2550 113),(R (R Z4044 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4505 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),(R (R Z5530 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7734,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u113 Z2613 113)⟩,⟨⟨Z185,Z4909,Z185,Z185⟩,⟨Z997,(R (R Z6781 u16 16) u80 80),Z997,Z997⟩,(R u45 Z1873 45),(R u60 Z2949 60)⟩,⟨⟨Z340,(R (R Z5080 u84 84) u103 103),Z340,Z340⟩,⟨Z1177,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z1177,Z1177⟩,Z2187,Z3433⟩,⟨⟨Z506,(R Z5317 u84 84),Z506,Z506⟩,⟨Z1359,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z1359,Z1359⟩,(R u45 Z2333 45),Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z5610,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1751,(R (R Z7801 u40 40) u104 104),Z1751,Z1751⟩,(R u113 Z2708 113)⟩,⟨⟨Z251,(R Z4939 u84 84),Z251,Z251⟩,⟨(R u29 Z1044 29),Z6813,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1969,(R Z3025 u63 63)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5132,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1207,Z7315,Z1207,Z1207⟩,Z2237,Z3496⟩,⟨⟨Z539,(R (R (R Z5350 u62 62) u84 84) u126 126),Z539,Z539⟩,⟨Z1401,Z7498,Z1401,Z1401⟩,(R u127 (R u109 Z2424 109) 127),Z3811⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4776 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z894,(R Z5672 u103 103),Z894,Z894⟩,Z1799,Z2779⟩,⟨⟨Z283,(R (R Z4989 u62 62) u126 126),Z283,Z283⟩,⟨Z1124,Z6849,Z1124,Z1124⟩,(R u45 Z2089 45),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u65 Z452 65),(R (R Z5203 u84 84) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2255,Z3564⟩,⟨⟨Z559,(R (R (R (R Z5395 u62 62) u84 84) u103 103) u126 126),Z559,Z559⟩,⟨(R u60 Z1428 60),Z7572,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2514 113),Z3862⟩⟩,⟨⟨⟨Z141,(R (R Z4824 u62 62) u126 126),Z141,Z141⟩,⟨Z960,(R (R (R Z5794 u62 62) u103 103) u126 126),Z960,Z960⟩,Z1838,(R u56 Z2853 56)⟩,⟨⟨Z299,(R Z5037 u112 112),Z299,Z299⟩,⟨Z1144,(R (R Z7053 u16 16) u80 80),Z1144,Z1144⟩,Z2164,Z3333⟩,⟨⟨Z486,(R (R Z5256 u62 62) u126 126),Z486,Z486⟩,⟨Z1337,(R (R Z7435 u16 16) u80 80),Z1337,Z1337⟩,(R u45 Z2298 45),Z3642⟩,⟨⟨(R Z590 u16 16),(R (R Z5471 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z7662 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2554 113),(R (R Z4181 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4584 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z693 u13 13) u16 16),(R (R Z5557 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7743 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z192 u84 84),(R Z4916 u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1001,(R (R Z6787 u16 16) u80 80),Z1001,Z1001⟩,(R u109 Z1917 109),(R Z2971 u62 62)⟩,⟨⟨(R Z349 u103 103),Z5090,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1186,Z7235,Z1186,Z1186⟩,Z2211,Z3454⟩,⟨⟨Z510,(R (R (R Z5325 u62 62) u84 84) u126 126),Z510,Z510⟩,⟨Z1380,(R (R Z7471 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2362 109),Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z771 u77 77) u80 80) u95 95),(R (R Z5623 u62 62) u126 126),(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨Z1755,(R (R Z7806 u40 40) u104 104),Z1755,Z1755⟩,(R u113 Z2726 113)⟩,⟨⟨Z259,(R Z4945 u84 84),Z259,Z259⟩,⟨(R u93 Z1082 93),Z6822,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z1973 u104 104),(R u127 Z3043 127)⟩,⟨⟨Z385,(R (R Z5163 u62 62) u126 126),Z385,Z385⟩,⟨(R u56 Z1214 56),(R (R Z7372 u40 40) u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2241,Z3506⟩,⟨⟨Z544,(R (R (R Z5361 u62 62) u84 84) u126 126),Z544,Z544⟩,⟨(R Z1408 u95 95),Z7507,(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4784 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z908,(R (R Z5691 u62 62) u126 126),Z908,Z908⟩,(R Z1814 u103 103),(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z287,(R (R Z5000 u62 62) u126 126),Z287,Z287⟩,⟨Z1131,Z6869,Z1131,Z1131⟩,(R u109 Z2110 109),(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z462,Z5225,Z462,Z462⟩,⟨Z1304,(R (R Z7419 u16 16) u80 80),Z1304,Z1304⟩,(R u60 Z2261 60),Z3574⟩,⟨⟨Z563,(R (R (R Z5406 u62 62) u84 84) u126 126),Z563,Z563⟩,⟨Z1442,(R (R Z7580 u40 40) u104 104),Z1442,Z1442⟩,(R u113 Z2521 113),Z3868⟩⟩,⟨⟨⟨Z160,Z4842,Z160,Z160⟩,⟨(R Z983 u84 84),(R (R (R Z5821 u62 62) u103 103) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,Z1853,(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨⟨Z308,(R (R (R Z5049 u62 62) u112 112) u126 126),Z308,Z308⟩,⟨Z1153,(R (R Z7073 u16 16) u80 80),Z1153,Z1153⟩,Z2173,Z3352⟩,⟨⟨Z492,Z5278,Z492,Z492⟩,⟨Z1344,(R (R Z7439 u16 16) u80 80),Z1344,Z1344⟩,(R u45 Z2306 45),Z3656⟩,⟨⟨Z595,(R Z5482 u103 103),Z595,Z595⟩,⟨(R u29 Z1508 29),Z7667,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2558 113),(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4644 u62 62) u103 103) u126 126),Z35,Z35⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z5570 u62 62) u126 126),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7770 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R u65 Z221 65),Z4924,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1005,Z6800,Z1005,Z1005⟩,Z1943,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z353,Z5106,Z353,Z353⟩,⟨(R Z1195 u95 95),(R (R Z7294 u16 16) u80 80),(R Z1195 u95 95),(R Z1195 u95 95)⟩,Z2219,Z3462⟩,⟨⟨Z518,(R Z5333 u84 84),Z518,Z518⟩,⟨Z1384,(R (R Z7480 u16 16) u80 80),Z1384,Z1384⟩,(R u45 Z2383 45),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4749 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z776 u77 77) u95 95),(R (R (R Z5630 u62 62) u103 103) u126 126),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1762,Z7820,Z1762,Z1762⟩,(R u56 Z2738 56)⟩,⟨⟨Z264,Z4954,Z264,Z264⟩,⟨Z1107,(R (R Z6831 u40 40) u104 104),Z1107,Z1107⟩,Z1990,(R u60 Z3055 60)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z5173 u112 112),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1230,(R (R Z7400 u16 16) u80 80),Z1230,Z1230⟩,Z2246,Z3531⟩,⟨⟨Z548,(R (R Z5377 u84 84) u112 112),Z548,Z548⟩,⟨Z1413,Z7519,Z1413,Z1413⟩,(R u113 Z2506 113),Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4792 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z930 u84 84),Z5754,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1820,(R u56 Z2793 56)⟩,⟨⟨Z291,(R Z5021 u103 103),Z291,Z291⟩,⟨Z1135,(R (R Z6932 u16 16) u80 80),Z1135,Z1135⟩,(R u109 Z2122 109),Z3317⟩,⟨⟨Z470,Z5238,Z470,Z470⟩,⟨Z1323,(R (R Z7425 u16 16) u80 80),Z1323,Z1323⟩,Z2277,Z3589⟩,⟨⟨Z573,(R Z5435 u103 103),Z573,Z573⟩,⟨(R u29 Z1468 29),(R (R Z7607 u40 40) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2530 49),Z3996⟩⟩,⟨⟨⟨Z166,(R (R Z4874 u62 62) u126 126),Z166,Z166⟩,⟨Z988,(R (R Z5841 u62 62) u126 126),Z988,Z988⟩,Z1864,(R Z2916 u61 61)⟩,⟨⟨Z318,Z5066,Z318,Z318⟩,⟨Z1164,(R (R Z7078 u16 16) u80 80),Z1164,Z1164⟩,Z2177,Z3370⟩,⟨⟨Z498,(R (R Z5287 u103 103) u112 112),Z498,Z498⟩,⟨Z1349,(R (R Z7454 u16 16) u80 80),Z1349,Z1349⟩,(R u109 Z2315 109),Z3680⟩,⟨⟨Z605,(R Z5489 u112 112),Z605,Z605⟩,⟨(R u93 Z1531 93),(R (R Z7706 u40 40) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2589 49),(R (R (R Z4305 u62 62) u84 84) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25984 ok25984)
