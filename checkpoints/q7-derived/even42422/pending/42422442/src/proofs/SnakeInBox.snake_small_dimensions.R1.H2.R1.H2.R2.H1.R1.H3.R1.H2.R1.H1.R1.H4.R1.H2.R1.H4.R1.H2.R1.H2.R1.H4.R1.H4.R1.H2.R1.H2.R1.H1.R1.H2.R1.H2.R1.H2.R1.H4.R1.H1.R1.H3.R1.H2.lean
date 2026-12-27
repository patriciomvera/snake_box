import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s24865 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008922871206674499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622097) (lf 1008905279020580916) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223377) (lf 7674737344151785357360) (lf 6510223377) (lf 6510223377)) (lf 17249050849)) (node (node (lf 112711552868493) (lf 8265006115321614434320) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388647) (lf 9298167929425630068808) (lf 12282388647) (lf 12282388647)) (node (lf 794717) (lf 9076734941847163109446) (lf 794717) (lf 794717)) (lf 3522881)) (node (node (lf 1761463) (lf 7822320290746845429784) (lf 1761463) (lf 1761463)) (node (lf 106115557171377) (lf 8560226073697495678984) (lf 106115557171377) (lf 106115557171377)) (lf 16577798375) (lf 3539325)) (node (node (lf 12416589961) (lf 7379508373079091216430) (lf 12416589961) (lf 12416589961)) (node (lf 1044949476249747652) (lf 9002839851673342902292) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662515) (lf 819750800632234030))) (node (node (node (lf 9463472261) (lf 7526956208386795044880) (lf 9463472261) (lf 9463472261)) (node (lf 12953460881) (lf 7822320307239519846454) (lf 12953460881) (lf 12953460881)) (node (lf 8929188018558074372242) (lf 135251742343216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3227913)) (node (node (lf 5435957261) (lf 7896161305839299887120) (lf 5435957261) (lf 5435957261)) (node (lf 12416639157) (lf 792708309462679560) (lf 12416639157) (lf 12416639157)) (node (lf 6376054863) (lf 8781713142954398154832) (lf 6376054863) (lf 6376054863)) (lf 3408207)) (node (node (lf 794649) (lf 6715398563727063498796) (lf 794649) (lf 794649)) (node (lf 1728707) (lf 1153055654153191432) (lf 1728707) (lf 1728707)) (lf 16040960235) (lf 79170072240144)) (node (node (lf 15772000427) (lf 864786791201767470) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 135249863294996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 134705544077493) (lf 954862087988478004))) (node (node (node (lf 9739988966106397196292) (lf 9297933711458680799248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325255864357) (lf 9298167919530025418806) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 1153035866164822072) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326245)) (node (node (lf 12013707411) (lf 6641611576436974796824) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 7231790284410349322248) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 1153055660595642472) (lf 1892547) (lf 1892547)) (lf 3473755)) (node (node (lf 10773348923200854310916) (lf 9297969755648862617644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 8707691942095406694412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127590605) (lf 819744752580083736)) (node (node (lf 130304007577771) (lf 1008901980485697582) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 129753378816036) (lf 121509793800333) (lf 121509793800333)) (lf 1112522164304265398) (lf 105564055650368))) (node (node (node (lf 1400971) (lf 7896017190651223769104) (lf 1400971) (lf 1400971)) (node (lf 9002857885867424759972) (lf 7896161332227578953792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 8781587035567761784900) (lf 1007709) (lf 1007709)) (lf 3424565)) (node (node (lf 99516071190661) (lf 8264952076524132401176) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107757) (lf 9002803816279254106120) (lf 8389107757) (lf 8389107757)) (lf 6778560549) (lf 3506545)) (node (node (lf 12282355879) (lf 8265042159511796252716) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 9003074034455920082956) (lf 40136939708425) (lf 40136939708425)) (lf 7449976913) (lf 1008913529116033048)) (node (node (lf 61026049810471) (lf 864790089736650804) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 8781713119864653971494) (lf 1712209) (lf 1712209)) (lf 14020088513050138345532) (lf 954873085252239432)))) (node (node (node (node (lf 1597573) (lf 1008923970718318659) (lf 1597573) (lf 1597573)) (node (lf 4362477613) (lf 8265105214304626065460) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 1153030368069730352) (lf 123709085524113) (lf 123709085524113)) (lf 141304157438144)) (node (node (lf 7527046280383705464964) (lf 7896107262643771342864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515577) (lf 9298113888429124780108) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 130855172161606) (lf 8389369933) (lf 8389369933)) (lf 3293509)) (node (node (lf 3825410069) (lf 7822338305145354944536) (lf 3825410069) (lf 3825410069)) (node (lf 106115490054320) (lf 9076734907762302648328) (lf 106115490054320) (lf 106115490054320)) (lf 16040911047) (lf 774708755769425936)) (node (node (lf 828759099600830600) (lf 8264952088618760306734) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1044949476249747592) (lf 7674728321559367811092) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1108019665060905138) (lf 963865983540813870))) (node (node (node (lf 10000375941) (lf 8264825971336519286800) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 7822338321638029361206) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 8781713125362212110384) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3424531)) (node (node (lf 10035389090457605734408) (lf 9298122862643030704144) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12416639129) (lf 882802292242808880) (lf 12416639129) (lf 12416639129)) (node (lf 15101296848) (lf 130857453863016) (lf 15101296848) (lf 15101296848)) (lf 3539279)) (node (node (lf 4362280977) (lf 783720898397323308) (lf 4362280977) (lf 4362280977)) (node (lf 97926681115941660810297348) (lf 8707601870102859120652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943787) (lf 963859940119330832)) (node (node (lf 26941055131685) (lf 9298023799943902789678) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 9076897043945958047764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1103514964915290292) (lf 1008913530995081268))) (node (node (node (lf 110510650499205) (lf 7379481334988652527632) (lf 110510650499205) (lf 110510650499205)) (node (lf 93091568025198314593337380) (lf 7896107289032050409536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1540282755446358086) (lf 134152767569976) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3391789)) (node (node (lf 1220629) (lf 7527055291976643887128) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 8707529810309797806088) (lf 1548459) (lf 1548459)) (lf 1925283) (lf 3408225)) (node (node (lf 11611185285) (lf 7822239236948668891180) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 108861046964236) (lf 56630687899719) (lf 56630687899719)) (lf 1135037413930598604) (lf 878307490654584856)) (node (node (lf 103915460010125) (lf 9298113871936450363438) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 96768163708966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852597305) (lf 963875884313002048))) (node (node (node (lf 3020005387) (lf 7379517363785671557136) (lf 3020005387) (lf 3020005387)) (node (lf 9002857885867424645268) (lf 9298122889031309770816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 127556503011396) (lf 680011) (lf 680011)) (lf 3424567)) (node (node (lf 810731505810817156) (lf 7527091320773662916632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980123837) (lf 7305793433487435923464) (lf 16980123837) (lf 16980123837)) (lf 15638241445) (lf 3408249)) (node (node (lf 1035927981531652258) (lf 8265060173910305767468) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 9002749779680795328532) (lf 57729796874309) (lf 57729796874309)) (lf 7449747505) (lf 783720904101576748)) (node (node (lf 11142328850567662002214) (lf 9298023803242437673012) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 44535523155985) (lf 101166881374256) (lf 44535523155985) (lf 44535523155985)) (lf 141304224653533) (lf 112155421147203)))) (node (node (node (node (lf 1335443) (lf 1135030259721961539) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 7527136373262611120182) (lf 11879702701) (lf 11879702701)) (node (lf 123159329702032) (lf 8781587024572645507120) (lf 123159329702032) (lf 123159329702032)) (lf 3416479)) (node (node (lf 1187979) (lf 7822338300747308433424) (lf 1187979) (lf 1187979)) (node (lf 35737953558553) (lf 963886874261880910) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305037) (lf 1153052359779008582) (lf 15101305037) (lf 15101305037)) (lf 3424585)) (node (node (lf 12416393365) (lf 963853888912998424) (lf 12416393365) (lf 12416393365)) (node (lf 140750441873584) (lf 130851011411976) (lf 140750441873584) (lf 140750441873584)) (lf 15503777959) (lf 878300893047848976)) (node (node (lf 1044936280432230536) (lf 7527091332868290822190) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15772262603) (lf 108861583835156) (lf 15772262603) (lf 15772262603)) (lf 8389566517) (lf 1135002771931029550))) (node (node (node (lf 13221666949) (lf 6715389541134645952528) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 954863182198456374) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509764628) (lf 1153055656837546032) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3473693)) (node (node (lf 11879456905) (lf 7084324427007554584600) (lf 11879456905) (lf 11879456905)) (node (lf 12953526425) (lf 15570264168) (lf 12953526425) (lf 12953526425)) (node (lf 106994141370981130044981282) (lf 130857722298476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539285)) (node (node (lf 303139) (lf 9297942734051098345516) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 96766418878476) (lf 117111478853765) (lf 117111478853765)) (lf 7315693613) (lf 1134996725959720976)) (node (node (lf 59926672416781) (lf 9298059828740921819182) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 8707691955289546227748) (lf 130305886871749) (lf 130305886871749)) (lf 7986896951) (lf 1008906378532118582))) (node (node (node (lf 10268844169) (lf 8264925050528321617936) (lf 10268844169) (lf 10268844169)) (node (lf 101716973740181) (lf 7822338327135587500096) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672326) (lf 7674737355146901635140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359023)) (node (node (lf 5704458261) (lf 8264925054926368129048) (lf 5704458261) (lf 5704458261)) (node (lf 4362575925) (lf 91268592222216) (lf 4362575925) (lf 4362575925)) (lf 8929278100447367282850) (lf 3539297)) (node (node (lf 125905692565637) (lf 7379562415175108132908) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575462789314) (lf 8781587004781436207116) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9298226494919463764140) (lf 89620398850072)) (node (node (lf 8707655931444491223180) (lf 7084369478396991160372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 108862791794726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 206715971502136) (lf 1008913531800387648))) (node (node (node (lf 3020005381) (lf 7896026197850478526480) (lf 3020005381) (lf 3020005381)) (node (lf 11437260579666835947558) (lf 9298077857433082495048) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1810643) (lf 135253084520516) (lf 1810643) (lf 1810643)) (lf 3359035)) (node (node (lf 954862087250813060) (lf 7379562404179991855128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1135012671898681516) (lf 8707745983091911983112) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16443547845) (lf 3187075)) (node (node (lf 12416508041) (lf 1135001672419491884) (lf 12416508041) (lf 12416508041)) (node (lf 12101532530700077023300) (lf 96766955749396) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 7047094321) (lf 864785690951942188)) (node (node (lf 11745452199) (lf 9298059832039456702516) (lf 11745452199) (lf 11745452199)) (node (lf 6510223439) (lf 9076626843361478115376) (lf 6510223439) (lf 6510223439)) (lf 1153060609204125884) (lf 1008918473160097859)))) (node (node (node (node (lf 2483101701) (lf 6641512492847125954576) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783057) (lf 8265006136212335362102) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150867) (lf 127555160834096) (lf 14430150867) (lf 14430150867)) (lf 3547567)) (node (node (lf 1187857) (lf 954842291477528592) (lf 1187857) (lf 1187857)) (node (lf 4362543157) (lf 1135030259721961550) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 134154378182736) (lf 16980353229) (lf 16980353229)) (lf 3457357)) (node (node (lf 172045) (lf 9298113859841822457880) (lf 172045) (lf 172045)) (node (lf 680003) (lf 8781713103371979554824) (lf 680003) (lf 680003)) (lf 15638257865) (lf 878307490117713936)) (node (node (lf 3154468875) (lf 8264961095818015064110) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162629) (lf 127553281785876) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576181) (lf 900827139937992756))) (node (node (node (lf 4764803079) (lf 774698305979777040) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 7896161326730020814902) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 108863999754296) (lf 121510330671253) (lf 121510330671253)) (lf 3178789)) (node (node (lf 114910844559497) (lf 7822194189957278826520) (lf 114910844559497) (lf 114910844559497)) (node (lf 499755) (lf 76974940848136) (lf 499755) (lf 499755)) (node (lf 1876163) (lf 134156391448686) (lf 1876163) (lf 1876163)) (lf 3473751)) (node (node (lf 1400995) (lf 810742496161595436) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 9076590794773249785868) (lf 125908377182341) (lf 125908377182341)) (lf 68726792233005) (lf 878296495538143256)) (node (node (lf 90673421184014633310388236) (lf 8265060175009817395246) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 108862657576996) (lf 130306960662733) (lf 130306960662733)) (lf 16577880247) (lf 900827140743299136))) (node (node (node (lf 900803498022609028) (lf 7379508356586416799760) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103916265447573) (lf 954868679756595264) (lf 103916265447573) (lf 103916265447573)) (node (lf 135254360342726) (lf 9002902928456405270596) (lf 135254360342726) (lf 135254360342726)) (lf 3506479)) (node (node (lf 5704687637) (lf 7379508360984463310872) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 7674638242969750470664) (lf 4094074925) (lf 4094074925)) (lf 7315693637) (lf 3408241)) (node (node (lf 56628540203047) (lf 7896071249239915102252) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200121538) (lf 134149814779916) (lf 126458200121538) (lf 126458200121538)) (lf 16040943791) (lf 954870333587488792)) (node (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551622) (lf 9002947947960004640806) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2072701) (lf 918844280247222339))) (node (node (node (lf 112709673787531) (lf 7527136352371890192400) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437512784544503578662) (lf 1135017065582280776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 8560226107782356140102) (lf 1810525) (lf 1810525)) (lf 3375425)) (node (node (lf 1761433) (lf 7896071238244798824472) (lf 1761433) (lf 1761433)) (node (lf 1581121) (lf 8560181037701221892104) (lf 1581121) (lf 1581121)) (lf 7449927719) (lf 3416479)) (node (node (lf 11879620745) (lf 9298122878036193493036) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 101165002326036) (lf 114912455614601) (lf 114912455614601)) (lf 1657385142991847472) (lf 1008900880973979692)) (node (node (lf 1450033) (lf 8265060178308352278580) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 107763951239216) (lf 6510223437) (lf 6510223437)) (lf 17181884654) (lf 116553870327875))))) (node (node (node (node (node (lf 1138821) (lf 1008922877850550356) (lf 1138821) (lf 1138821)) (node (lf 4362477615) (lf 1135006070466002996) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 108863462883376) (lf 123709085556937) (lf 123709085556937)) (lf 17249050817)) (node (node (lf 112711552835717) (lf 9298023783451228373008) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577388723) (lf 1008918473160114252) (lf 16577388723) (lf 16577388723)) (node (lf 6241820749) (lf 1153035867104346182) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 117659959230610) (lf 8265042148516679974936) (lf 117659959230610) (lf 117659959230610)) (node (lf 141300197728441) (lf 8707800026287440527368) (lf 141300197728441) (lf 141300197728441)) (lf 15638257863) (lf 3383707)) (node (node (lf 15637881009) (lf 810743595673223214) (lf 15637881009) (lf 15637881009)) (node (lf 936859236700815496) (lf 9076626827968315326484) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577880275) (lf 864786796906020910))) (node (node (node (lf 10000343173) (lf 684626313432203280) (lf 10000343173) (lf 10000343173)) (node (lf 864788446912544912) (lf 7896107283534492270646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 17181311024) (lf 1744981) (lf 1744981)) (lf 3391755)) (node (node (lf 3288473609) (lf 8265096187314162008080) (lf 3288473609) (lf 3288473609)) (node (lf 101717107974297) (lf 792710508485935116) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 9003074071839315427408) (lf 1843297) (lf 1843297)) (lf 3440975)) (node (node (lf 532497) (lf 7084333445201925619756) (lf 532497) (lf 532497)) (node (lf 1613893) (lf 8707529812508821061644) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 107212048023568)) (node (node (lf 11745452171) (lf 7822284274044454305838) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 9003056024455457079316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135041812513980628) (lf 963869282075697204))) (node (node (node (lf 9740205138888510980100) (lf 6641611572038928285712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864341) (lf 7527172407557188288576) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 127555697705016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407)) (node (node (lf 1466515) (lf 6715398552731947221016) (lf 1466515) (lf 1466515)) (node (lf 1007659) (lf 7305577260705321746440) (lf 1007659) (lf 1007659)) (node (lf 1892515) (lf 1153055660864077932) (lf 1892515) (lf 1892515)) (lf 3490139)) (node (node (lf 10773348927598900822020) (lf 7084369473998944649260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 8781478918390379118604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104127590573) (lf 878301993096364056)) (node (node (lf 95119232770189) (lf 1135002771931119662) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 9003074047650059616292) (lf 130305886822541) (lf 130305886822541)) (lf 7986913385) (lf 105558351306816))) (node (node (node (lf 1663115) (lf 8264952072126085890064) (lf 1663115) (lf 1663115)) (node (lf 9002857885867424759956) (lf 8265096213702441074752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778323) (lf 9002947964452679057476) (lf 778323) (lf 778323)) (lf 3522869)) (node (node (lf 117108257235077) (lf 9297969744653746339864) (lf 117108257235077) (lf 117108257235077)) (node (lf 1024061) (lf 1153018270757289992) (lf 1024061) (lf 1024061)) (lf 15906709733) (lf 3539313)) (node (node (lf 15503581351) (lf 9298059827641410191404) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 1153051256375050252) (lf 57729796874311) (lf 57729796874311)) (lf 7449976881) (lf 1134996726496591896)) (node (node (lf 11142112670088899674150) (lf 7822284277342989189172) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 44535523156041) (lf 9003074048749571244070) (lf 44535523156041) (lf 44535523156041)) (lf 114852565098911132447113276) (lf 1008916274136809539)))) (node (node (node (node (lf 1204363) (lf 1008923977362178134) (lf 1204363) (lf 1204363)) (node (lf 3288702993) (lf 9298122882434240004148) (lf 3288702993) (lf 3288702993)) (node (lf 123159329734856) (lf 114361021104176) (lf 123159329734856) (lf 123159329734856)) (lf 3187075)) (node (node (lf 918828891648401546) (lf 8265042144118633463824) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737953558581) (lf 8265105227498765598796) (lf 35737953558581) (lf 35737953558581)) (node (lf 761933) (lf 134153707094086) (lf 761933) (lf 761933)) (lf 3342661)) (node (node (lf 3825410057) (lf 7896125281440327368728) (lf 3825410057) (lf 3825410057)) (node (lf 1153027620096901296) (lf 1153035862943596552) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16040911015) (lf 774698305241579536)) (node (node (lf 1044936280432230564) (lf 9297969756748374245422) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044949476249731208) (lf 107762072190996) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007157) (lf 1008901984982138926))) (node (node (node (lf 11074117765) (lf 9297843639466133225488) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 7896125297933001785398) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 9003074054247129382960) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424537)) (node (node (lf 9731940489) (lf 9298167898639304491024) (lf 9731940489) (lf 9731940489)) (node (lf 12953526453) (lf 936845487771353136) (lf 12953526453) (lf 12953526453)) (node (lf 17181712604) (lf 134155988795496) (lf 17181712604) (lf 17181712604)) (lf 3375445)) (node (node (lf 6509764625) (lf 7822203208151649861676) (lf 6509764625) (lf 6509764625)) (node (lf 97926681115943859833552900) (lf 9002749775282748817420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15772246187) (lf 1008895936393117712)) (node (node (lf 24741897609229) (lf 7822320302841473335342) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1153055654958497812) (lf 114912724082885) (lf 114912724082885)) (lf 9298262528114529304756) (lf 1135006073083625524))) (node (node (node (lf 10268778629) (lf 7527055287578597376016) (lf 10268778629) (lf 10268778629)) (node (lf 93091568025198314593337364) (lf 8265042170506912530496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1540295950055694418) (lf 135252279214136) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3457325)) (node (node (lf 3556941843) (lf 783709903281045528) (lf 3556941843) (lf 3556941843)) (node (lf 1466539) (lf 9002677715489687502856) (lf 1466539) (lf 1466539)) (lf 1990851) (lf 3440993)) (node (node (lf 15369347237) (lf 7896026213243641315372) (lf 15369347237) (lf 15369347237)) (node (lf 47833655336967) (lf 8707754992490189996044) (lf 47833655336967) (lf 47833655336967)) (lf 1135037413930598572) (lf 900827138058944536)) (node (node (lf 130304812884109) (lf 8265105211006091182126) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 9002803832771928522790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 206716105818216) (lf 963875879145463872))) (node (node (node (lf 3020038157) (lf 7527091316375616405520) (lf 3020038157) (lf 3020038157)) (node (lf 1499191) (lf 9298167925027583557696) (lf 1499191) (lf 1499191)) (node (lf 1007699) (lf 129755526299716) (lf 1007699) (lf 1007699)) (lf 3473719)) (node (node (lf 954846693886673028) (lf 819738700300075032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685058221) (lf 7674728314962298044424) (lf 12685058221) (lf 12685058221)) (lf 16443613413) (lf 3424633)) (node (node (lf 12416508069) (lf 9298077842039919706156) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 1153011674492731412) (lf 44535120437257) (lf 44535120437257)) (lf 7315726417) (lf 810742501865848876)) (node (node (lf 11142328850567594852390) (lf 900818886755680308) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750412361) (lf 8707691961886615994416) (lf 53331750412361) (lf 53331750412361)) (lf 141304224653501) (lf 112163272900684)))) (node (node (node (node (lf 1597587) (lf 1135030264486920288) (lf 1597587) (lf 1597587)) (node (lf 106114751783085) (lf 864791189248278582) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 9002947953457562779696) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3449251)) (node (node (lf 1433745) (lf 7896125277042280857616) (lf 1433745) (lf 1433745)) (node (lf 4362543159) (lf 1135023662652096590) (lf 4362543159) (lf 4362543159)) (node (lf 16980386013) (lf 127557308317776) (lf 16980386013) (lf 16980386013)) (lf 3375437)) (node (node (lf 12416393353) (lf 1008889885857792024) (lf 12416393353) (lf 12416393353)) (node (lf 565315) (lf 134149546344456) (lf 565315) (lf 565315)) (lf 1908841) (lf 819744752043212816)) (node (node (lf 1044936280432214152) (lf 819750794927980590) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13758980235) (lf 114359142055956) (lf 13758980235) (lf 13758980235)) (lf 7852433461) (lf 819754099167117364))) (node (node (node (lf 13221798021) (lf 7084324422609508073488) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 963870381587415094) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 7674728341350577111096) (lf 134704470319301) (lf 134704470319301)) (lf 3490077)) (node (node (lf 14026940553) (lf 7379472332187444281368) (lf 14026940553) (lf 14026940553)) (node (lf 864792845495992472) (lf 2097275) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892581) (lf 134156257230956) (lf 1892581) (lf 1892581)) (lf 3359063)) (node (node (lf 319523) (lf 6715425585324827770924) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 8707655913298387664908) (lf 125907571875973) (lf 125907571875973)) (lf 8389501005) (lf 1134986279256612880)) (node (node (lf 59926403915789) (lf 918829986730311726) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 7305793448880598712356) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679) (lf 1008913531129298998))) (node (node (node (lf 110511187435657) (lf 9297942718657935556624) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517816152213) (lf 7896125303430559924288) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134471) (lf 108864805060676) (lf 14430134471) (lf 14430134471)) (lf 3408175)) (node (node (lf 46732801155093) (lf 9297942723055982067736) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362575917) (lf 6789194527430081380360) (lf 4362575917) (lf 4362575917)) (lf 1876069) (lf 3162467)) (node (node (lf 8412526040113556504708) (lf 7527136367765052981292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117661167575234) (lf 1153035863212032012) (lf 117661167575234) (lf 117661167575234)) (lf 1135037413527748780) (lf 83568118751256)) (node (node (lf 8707709976289488486540) (lf 7379517383576880857140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197556295) (lf 114360350015526) (lf 61028197556295) (lf 61028197556295)) (lf 1024123) (lf 1135012670153392192))) (node (node (node (lf 5167489029) (lf 8264961079325340647440) (lf 5167489029) (lf 5167489029)) (node (lf 11437512784544570728498) (lf 954873077803106376) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1810635) (lf 17181474884) (lf 1810635) (lf 1810635)) (lf 3391803)) (node (node (lf 1253523) (lf 7527136356769936703512) (lf 1253523) (lf 1253523)) (node (lf 4362592311) (lf 9002893888271801679880) (lf 4362592311) (lf 4362592311)) (lf 16443547813) (lf 3219847)) (node (node (lf 15637880999) (lf 7896161321232462676012) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147973) (lf 8707655917696434176020) (lf 128106595147973) (lf 128106595147973)) (lf 1657385143260479568) (lf 900827139401121836)) (node (node (lf 16040452267) (lf 918833285265195060) (lf 16040452267) (lf 16040452267)) (node (lf 5436465169) (lf 1153022671488221232) (lf 5436465169) (lf 5436465169)) (lf 1153060608667254972) (lf 1135019267223158860)))) (node (node (node (node (lf 4630585349) (lf 6715299469142098378768) (lf 4630585349) (lf 4630585349)) (node (lf 12953460909) (lf 9298023804341949300790) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 129754184122416) (lf 16309199059) (lf 16309199059)) (lf 3383707)) (node (node (lf 1140957193) (lf 963849490866487312) (lf 1140957193) (lf 1140957193)) (node (lf 3825639449) (lf 9298122900026426048596) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471756) (lf 135253889826896) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3490125)) (node (node (lf 1279072875734794252) (lf 8265105198911463276568) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1614019) (lf 9003074032256896827400) (lf 1614019) (lf 1614019)) (lf 15638241481) (lf 900827137522073616)) (node (node (lf 7181033515) (lf 9297978763947629002798) (lf 7181033515) (lf 7181033515)) (node (lf 44535388872717) (lf 129752305074196) (lf 44535388872717) (lf 44535388872717)) (lf 139104664461525) (lf 918833290969448500))) (node (node (node (lf 4765048839) (lf 7822194185559232315408) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 9298113876334496874550) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 114361557975096) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195173)) (node (node (lf 936845489248239752) (lf 7895981166252251250712) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 516147) (lf 8559919828922833928200) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 135256305746036) (lf 1876131) (lf 1876131)) (lf 3490135)) (node (node (lf 1466531) (lf 7822230229749414133804) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 1153018271025725452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104127639757) (lf 783715955561054232)) (node (node (lf 90673421238059478307651596) (lf 9298077843139431333934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 8560181053094384680996) (lf 121510062301325) (lf 121510062301325)) (lf 16577781975) (lf 918839888039215168))) (node (node (node (lf 1197998185629450251) (lf 7527082309176361648144) (lf 1197998185629450251) (lf 1197998185629450251)) (node (lf 103915996881045) (lf 963875879145553984) (lf 103915996881045) (lf 103915996881045)) (node (lf 778333) (lf 114362363281476) (lf 778333) (lf 778333)) (lf 3522863)) (node (node (lf 99516071190675) (lf 7527082313574408159256) (lf 99516071190675) (lf 99516071190675)) (node (lf 499765) (lf 96766150443016) (lf 499765) (lf 499765)) (lf 7315693605) (lf 3441009)) (node (node (lf 10846928735012479320070) (lf 8265006130714777223212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 135249326424076) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 963853888912908312)) (node (node (lf 26941189349415) (lf 9297978767246163886132) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879407095882) (lf 9076734924254977064998) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 14020088513050675347548) (lf 918844288233209928))) (node (node (node (lf 112711552835723) (lf 864770298527350800) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639155) (lf 9298113886230101524552) (lf 12416639155) (lf 12416639155)) (node (lf 6510321749) (lf 8707800060372300988486) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 14429905049) (lf 8265006119719660945432) (lf 14429905049) (lf 14429905049)) (node (lf 4362592313) (lf 8707754990291166740488) (lf 4362592313) (lf 4362592313)) (lf 7986798631) (lf 3441021)) (node (node (lf 12416491657) (lf 9298167914032467279916) (lf 12416491657) (lf 12416491657)) (node (lf 128107132035269) (lf 8560117993903508357140) (lf 128107132035269) (lf 128107132035269)) (lf 1657384043480219696) (lf 1008913530458210348)) (node (node (lf 35737416622125) (lf 9298077846437966217268) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448785) (lf 8560172052492199690288) (lf 5436448785) (lf 5436448785)) (lf 2097398) (lf 117653516173379))))) (node (node (node (node (node (lf 1204357) (lf 1135023665269669972) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 7896161325630509187124) (lf 3288719377) (lf 3288719377)) (node (lf 114912724066449) (lf 8560181059691454447664) (lf 114912724066449) (lf 114912724066449)) (lf 17248821441)) (node (node (lf 774698310208405636) (lf 900799095546380304) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16577388711) (lf 1135019264605536332) (lf 16577388711) (lf 16577388711)) (node (lf 8389369941) (lf 127556637229126) (lf 8389369941) (lf 8389369941)) (lf 3178821)) (node (node (lf 1253401) (lf 9298059816646293913624) (lf 1253401) (lf 1253401)) (node (lf 141300197728433) (lf 8781587002582412951560) (lf 141300197728433) (lf 141300197728433)) (lf 15638257831) (lf 734170311808974864)) (node (node (lf 15637815433) (lf 7822230230848925761582) (lf 15637815433) (lf 15637815433)) (node (lf 8560226109437932765320) (lf 1153022669609173012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880243) (lf 900827139535339566))) (node (node (node (lf 11074084997) (lf 7822104113566684741648) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 8265042165009354391606) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 8707908134668730171440) (lf 64327135043605) (lf 64327135043605)) (lf 3408145)) (node (node (lf 5435957257) (lf 9298113855443775946768) (lf 5435957257) (lf 5435957257)) (node (lf 12953526455) (lf 792724802137096230) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457348688) (lf 1153055658985029712) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457359)) (node (node (lf 794641) (lf 7379481350381815316524) (lf 794641) (lf 794641)) (node (lf 46734412161093) (lf 9002677717688710758412) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059) (lf 954842291477438480)) (node (node (lf 8633859947400709554314) (lf 7896071250339426730030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 9003074038853966594068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1135041812513980596) (lf 1008905283517022260))) (node (node (node (lf 84122371432581) (lf 6715398548333900709904) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987297813) (lf 900825483825446976) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 129754720993336) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3309863)) (node (node (lf 1728659) (lf 7084333434206809341976) (lf 1728659) (lf 1728659)) (node (lf 11585104751533025017898) (lf 7674512142180183867400) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1990891) (lf 3318163)) (node (node (lf 88255274414894044026257412) (lf 7379517379178834346028) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 107761535320076) (lf 1630279) (lf 1630279)) (lf 130307497500845) (lf 864780748853870616)) (node (node (lf 130303739125925) (lf 7896161322331974303790) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 1153055656032239652) (lf 130306960629901) (lf 130306960629901)) (lf 7986913337) (lf 954868685058244672))) (node (node (node (lf 13624500363) (lf 9297969740255699828752) (lf 13624500363) (lf 13624500363)) (node (lf 9002839869819446395028) (lf 9298113881832055013440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 9076734940747651481668) (lf 778315) (lf 778315)) (lf 3359031)) (node (node (lf 117110136316053) (lf 7084369463003828371480) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953559221) (lf 7674674271766769500168) (lf 12953559221) (lf 12953559221)) (lf 16443580645) (lf 3252619)) (node (node (lf 15503646887) (lf 7822338316140471222316) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 1153055654421626892) (lf 44535120453641) (lf 44535120453641)) (lf 7449944145) (lf 1134990677303123992)) (node (node (lf 11142328842871013457958) (lf 7896071253637961613364) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 53331750412365) (lf 9003083055948826001446) (lf 53331750412365) (lf 53331750412365)) (lf 141304224719085) (lf 1008916280780783688)))) (node (node (node (node (lf 1335435) (lf 1135024762163740739) (lf 1335435) (lf 1335435)) (node (lf 4362477585) (lf 9298167918430513791028) (lf 4362477585) (lf 4362477585)) (node (lf 114912656949392) (lf 8560226095687728234544) (lf 114912656949392) (lf 114912656949392)) (lf 3293443)) (node (node (lf 918828891447050372) (lf 9298059812248247402512) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772813337) (lf 9298122895628379537484) (lf 31339772813337) (lf 31339772813337)) (node (lf 1024093) (lf 135253218738246) (lf 1024093) (lf 1024093)) (lf 3162439)) (node (node (lf 1261038683667202056) (lf 8265060162915189489688) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 140750441906360) (lf 127552476479496) (lf 140750441906360) (lf 140750441906360)) (lf 16577781959) (lf 878296495001272336)) (node (node (lf 1044931881714614408) (lf 7084369475098456277038) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 9002893894868871446548) (lf 1663051) (lf 1663051)) (lf 7852679253) (lf 1008901980485607470))) (node (node (node (lf 13221601413) (lf 6420241635954756255760) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 8265060179407863906358) (lf 16308936883) (lf 16308936883)) (node (lf 12544308434414017740820) (lf 1153051258790969392) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391773)) (node (node (lf 11879456909) (lf 6420241640352802766872) (lf 11879456909) (lf 11879456909)) (node (lf 106115288703129) (lf 1062946277337956400) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589652176) (lf 135255500439656) (lf 140752589652176) (lf 140752589652176)) (lf 3391829)) (node (node (lf 6510092305) (lf 7895990184446622285868) (lf 6510092305) (lf 6510092305)) (node (lf 117111747322053) (lf 6789194529629104635916) (lf 117111747322053) (lf 117111747322053)) (lf 1071986469458493610) (lf 1008885487811190800)) (node (node (lf 26941055082509) (lf 7896107279136445759534) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 96768029491236) (lf 130306155323595) (lf 130306155323595)) (lf 1135041811574325428) (lf 864791194952532022))) (node (node (node (lf 110511187370117) (lf 7822203192758487072784) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593222676) (lf 9298059838636526469184) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1540295949585891398) (lf 8781713129760258621496) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3506477)) (node (node (lf 5704425491) (lf 7822203197156533583896) (lf 5704425491) (lf 5704425491)) (node (lf 12617924778) (lf 90169080578056) (lf 12617924778) (lf 12617924778)) (lf 1990819) (lf 3490145)) (node (node (lf 12148056197) (lf 8264961094718503436332) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821732469624815622) (lf 114358605185036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1067481769849749676) (lf 918817891968114712)) (node (node (lf 6936768500368374268044) (lf 9298122879135705120814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 7674674288259443916838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 206716105818168) (lf 1008911880586788928))) (node (node (node (lf 5167521805) (lf 819734302253563920) (lf 5167521805) (lf 5167521805)) (node (lf 31339772796967) (lf 918844280381472840) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007691) (lf 130855037943876) (lf 1007691) (lf 1007691)) (lf 3506487)) (node (node (lf 954862087250813074) (lf 8264961083723387158552) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091061) (lf 107761266884616) (lf 16980091061) (lf 16980091061)) (lf 15906676933) (lf 3449251)) (node (node (lf 11879637129) (lf 963864884029276204) (lf 11879637129) (lf 11879637129)) (node (lf 57729259970569) (lf 6494001592850987663380) (lf 57729259970569) (lf 57729259970569)) (lf 7315726385) (lf 819749701120606252)) (node (node (lf 11879702699) (lf 7822320306140008218676) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 8781478938181588418608) (lf 5436465225) (lf 5436465225)) (lf 1153060609204256988) (lf 954875276826345539)))) (node (node (node (node (lf 873787397950750852) (lf 6346364587667236257808) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318524526737) (lf 7822284278442500816950) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 9076734929752535203888) (lf 1728595) (lf 1728595)) (lf 3482023)) (node (node (lf 1433739) (lf 8265060158517142978576) (lf 1433739) (lf 1433739)) (node (lf 3825655833) (lf 1008923970718318670) (lf 3825655833) (lf 3825655833)) (node (lf 14832804045) (lf 129756331606096) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 101715094446217) (lf 1134990677303214104) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 135249057988616) (lf 581699) (lf 581699)) (lf 860261) (lf 864780748316999696)) (node (node (lf 1400875) (lf 7822239238048180518958) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 8707800032884510294036) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 68727329169461) (lf 864790095440904244))) (node (node (node (lf 7231862348606289805445) (lf 7379472327789397770256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 1008906378532208694) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 107764488110136) (lf 117112149942421) (lf 117112149942421)) (lf 3522845)) (node (node (lf 14027202705) (lf 7527046284777389129752) (lf 14027202705) (lf 14027202705)) (node (lf 516157) (lf 6493884492663606050824) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 135255768875116) (lf 1925349) (lf 1925349)) (lf 3408215)) (node (node (lf 1351843) (lf 7379508371979579588652) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 8781442889593360089100) (lf 125908377247941) (lf 125908377247941)) (lf 8389500973) (lf 1135014318145765392)) (node (node (lf 90671650296583557193433100) (lf 7822338317239982850094) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 107763145932836) (lf 130306155323589) (lf 130306155323589)) (lf 7986667575) (lf 900825489529700416))) (node (node (node (lf 13490069641) (lf 6715425569931664982032) (lf 13490069641) (lf 13490069641)) (node (lf 134702322573477) (lf 8265060184905422045248) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650899) (lf 8560181070686570725444) (lf 16577650899) (lf 16577650899)) (lf 3440943)) (node (node (lf 3556941829) (lf 6715425574329711493144) (lf 3556941829) (lf 3556941829)) (node (lf 532541) (lf 7231916385199915925512) (lf 532541) (lf 532541)) (lf 7047258181) (lf 3309923)) (node (node (lf 1368103) (lf 864785691690139692) (lf 1368103) (lf 1368103)) (node (lf 126457260597442) (lf 127552744914956) (lf 126457260597442) (lf 126457260597442)) (lf 1957999) (lf 107212584894488)) (node (node (lf 8707709974640019669132) (lf 819754093462863924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 8707800042780114944038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1007731) (lf 1135012667535679552))) (node (node (node (lf 5167751181) (lf 9297978747454954586128) (lf 5167751181) (lf 5167751181)) (node (lf 11437512781245968695334) (lf 963880277192065096) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1728715) (lf 1153052359644790852) (lf 1728715) (lf 1728715)) (lf 3473723)) (node (node (lf 12282175635) (lf 864774696573861912) (lf 12282175635) (lf 12282175635)) (node (lf 4362592303) (lf 7674737322161552801800) (lf 4362592303) (lf 4362592303)) (lf 15369543845) (lf 3375485)) (node (node (lf 15637733513) (lf 8265096202707324796972) (lf 15637733513) (lf 15637733513)) (node (lf 110514274869385) (lf 9002803822876323872788) (lf 110514274869385) (lf 110514274869385)) (lf 1657385143260479536) (lf 918828892922937388)) (node (node (lf 16040452263) (lf 7822338320538517733428) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 7305793455477668479024) (lf 53331750395977) (lf 53331750395977)) (lf 1139544861982818492) (lf 1135019264605519939)))) (node (node (node (node (lf 4630683653) (lf 7084234350616960499728) (lf 4630683653) (lf 4630683653)) (node (lf 11879686289) (lf 7527172402059630149686) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 130853695766576) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 44531361882121) (lf 1008885487811280912) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543129) (lf 9298167936022699835476) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 8707908152260916215888) (lf 6510338135) (lf 6510338135)) (lf 3539277)) (node (node (lf 204817) (lf 9298122867041077215256) (lf 204817) (lf 204817)) (node (lf 1630403) (lf 1153051256106614792) (lf 1630403) (lf 1630403)) (lf 128108541542600) (lf 918813493921603600)) (node (node (lf 11745468587) (lf 7379562416274619760686) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 130851816718356) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461493) (lf 98966985883700))) (node (node (node (lf 1122313) (lf 7895981161854204739600) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 8265105215404137693238) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 8560226100085774745656) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227941)) (node (node (lf 1234031381231861779) (lf 8264916047727113371672) (lf 1234031381231861779) (lf 1234031381231861779)) (node (lf 516139) (lf 8707493781512778776584) (lf 516139) (lf 516139)) (node (lf 1925351) (lf 8781713156148537688168) (lf 1925351) (lf 1925351)) (lf 3359067)) (node (node (lf 1351717) (lf 7896017206044386557996) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 101164465455116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104127639725) (lf 810737553325326360)) (node (node (lf 90673421238057828838834188) (lf 954858784151945262) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 114360215797796) (lf 130306155323533) (lf 130306155323533)) (lf 16577781943) (lf 918839882200670272))) (node (node (node (lf 1155211) (lf 810727102998806544) (lf 1155211) (lf 1155211)) (node (lf 134702322458773) (lf 1008911876090347584) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 8560226106682844512324) (lf 761939) (lf 761939)) (lf 3244337)) (node (node (lf 117108257235091) (lf 810731501045317656) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107765) (lf 8560081958509419560968) (lf 8389107765) (lf 8389107765)) (lf 7852564549) (lf 3457393)) (node (node (lf 10847144907794593103878) (lf 9298023798844391161900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 8707908114877520871436) (lf 44535120453701) (lf 44535120453701)) (lf 131407344877742) (lf 1008895936929988632)) (node (node (lf 34637904994343) (lf 7379562419573154644020) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879407095878) (lf 1153035864956862502) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 14020088513050675347516) (lf 109956397858883))) (node (node (node (lf 95117487743109) (lf 7822284257551779889168) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416639143) (lf 8265105225299742343240) (lf 12416639143) (lf 12416639143)) (node (lf 6510321741) (lf 8781587036667273412678) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 1499283) (lf 9298023787849274884120) (lf 1499283) (lf 1499283)) (node (lf 4362543153) (lf 9002902895471056437256) (lf 4362543153) (lf 4362543153)) (lf 6912794663) (lf 3473789)) (node (node (lf 15637880997) (lf 6715425586424339398702) (lf 15637880997) (lf 15637880997)) (node (lf 128106595131529) (lf 8707691946493453205524) (lf 128106595131529) (lf 128106595131529)) (lf 16577896691) (lf 1135001675037114412)) (node (node (lf 26941189365777) (lf 954862082686828596) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510223433) (lf 8781532981377116962864) (lf 6510223433) (lf 6510223433)) (lf 2097390) (lf 123151745400899))))) (node (node (node (node (node (lf 1335429) (lf 1135023662652096579) (lf 1335429) (lf 1335429)) (node (lf 35737416605713) (lf 8265096207105371308084) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 8781541988576371720240) (lf 123709085556881) (lf 123709085556881)) (lf 141304224555201)) (node (node (lf 918813498284261508) (lf 7822320286348798918672) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107986675685277862) (lf 7896161338824648720460) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 761941) (lf 129755660517446) (lf 761941) (lf 761941)) (lf 3195205)) (node (node (lf 1677893641) (lf 918817892102406168) (lf 1677893641) (lf 1677893641)) (node (lf 141300197695665) (lf 9002947931467330224136) (lf 141300197695665) (lf 141300197695665)) (lf 16577847527) (lf 878285499884830736)) (node (node (lf 15637880969) (lf 7896017207143898185774) (lf 15637880969) (lf 15637880969)) (node (lf 1044945627757707400) (lf 7305793440084505690132) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16309182643) (lf 95662746656814))) (node (node (node (lf 13221568645) (lf 7895891089861657165840) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 9298059833138968330294) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879364) (lf 8781695110963702595632) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3457297)) (node (node (lf 5436219409) (lf 8265105194513416765456) (lf 5436219409) (lf 5436219409)) (node (lf 106115288719513) (lf 1107976776053604390) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345474257) (lf 129757942218856) (lf 141302345474257) (lf 141302345474257)) (lf 3490127)) (node (node (lf 794689) (lf 7527055302971760164908) (lf 794689) (lf 794689)) (node (lf 97926681079912863791333380) (lf 90169349013516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943819) (lf 954870333050617872)) (node (node (lf 1417261) (lf 8265006131814288850990) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1153051256911921172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135041812513849524) (lf 1008905279020490804))) (node (node (node (lf 9731907717) (lf 7084333429808762830864) (lf 9731907717) (lf 9731907717)) (node (lf 93089501971846011145191444) (lf 7822320312737077985344) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 130854232637496) (lf 1761367) (lf 1761367)) (lf 3375405)) (node (node (lf 14161436819) (lf 7379481339386699038744) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 81372987424776) (lf 1548467) (lf 1548467)) (lf 1925315) (lf 3375457)) (node (node (lf 12148121765) (lf 7527091331768779194412) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 8707745985290935238668) (lf 47834058006599) (lf 47834058006599)) (lf 139104127393965) (lf 864774695835664408)) (node (node (lf 130304007577765) (lf 8265096203806836424750) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 7231916401692590342182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986815033) (lf 954868679756505152))) (node (node (node (lf 1155085) (lf 7084369458605781860368) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8265105220901695832128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007711) (lf 1153035866970128452) (lf 1007711) (lf 1007711)) (lf 3408183)) (node (node (lf 117110136283269) (lf 7379517368183718068248) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 101164197019656) (lf 12953559213) (lf 12953559213)) (lf 15638241477) (lf 3375481)) (node (node (lf 127005875364007) (lf 7896125292435443646508) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8707601874500905631764) (lf 57729259986953) (lf 57729259986953)) (lf 7449944113) (lf 1135014318682636312)) (node (node (lf 11142328850567662002218) (lf 8265006135112823734324) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 5436465229) (lf 7674674293757002055728) (lf 5436465229) (lf 5436465229)) (lf 141304224719069) (lf 1135017070347386952)))) (node (node (node (node (lf 1597579) (lf 1135030262339436640) (lf 1597579) (lf 1597579)) (node (lf 11215908654132681342992) (lf 7379562420672666271798) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159329734800) (lf 8707800048277673082928) (lf 123159329734800) (lf 123159329734800)) (lf 3350935)) (node (node (lf 918828891648401540) (lf 918813494055895056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825655861) (lf 9298167931624653324364) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 17181491270) (lf 15101305045) (lf 15101305045)) (lf 3293511)) (node (node (lf 10268876937) (lf 9298077831044803428376) (lf 10268876937) (lf 10268876937)) (node (lf 140750441906352) (lf 129751499767816) (lf 140750441906352) (lf 140750441906352)) (lf 16577781927) (lf 810737552788455440)) (node (node (lf 1044936279761125512) (lf 7379517380278345973806) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5302231115) (lf 7674737328758622568468) (lf 5302231115) (lf 5302231115)) (lf 8389566549) (lf 1008913530592428078))) (node (node (node (lf 11074183301) (lf 6641602564839673528336) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 9298077847537477845046) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 9076897059339120836656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3440925)) (node (node (lf 14026940557) (lf 6641602569237720039448) (lf 14026940557) (lf 14026940557)) (node (lf 12416622745) (lf 1071953476592713776) (lf 12416622745) (lf 12416622745)) (node (lf 17181712592) (lf 17181769832) (lf 17181712592) (lf 17181712592)) (lf 3424597)) (node (node (lf 1297089473536000016) (lf 8264925065921484406828) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 112713432342661) (lf 7674638245168773726220) (lf 112713432342661) (lf 112713432342661)) (lf 1941613) (lf 1008913528579162128)) (node (node (lf 59926672416805) (lf 8265042160611307880494) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 9002803831672416895012) (lf 114912724082829) (lf 114912724082829)) (lf 2023543) (lf 1008906383028650038))) (node (node (node (lf 13490004101) (lf 7895990169053459496976) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740197) (lf 918839882334961728) (lf 101716973740197) (lf 101716973740197)) (node (lf 1540295950055694406) (lf 1153055657374416952) (lf 1540295950055694406) (lf 1540295950055694406)) (lf 3522861)) (node (node (lf 3556974613) (lf 7895990173451506008088) (lf 3556974613) (lf 3556974613)) (node (lf 1548349) (lf 1153011673687425032) (lf 1548349) (lf 1548349)) (lf 1597603) (lf 3514795)) (node (node (lf 99517413499013) (lf 9297978762848117375020) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 8707800028486463782924) (lf 127008023060679) (lf 127008023060679)) (lf 1135037413930401964) (lf 918841536568459288)) (node (node (lf 8707709976289488486564) (lf 9298167915131978907694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 107763280150566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 206716105719864) (lf 1008911876090257472))) (node (node (node (lf 42334217707533) (lf 7822239221555506102288) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508519) (lf 7822338331533634011208) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696389844770111562) (lf 134153572876356) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3522871)) (node (node (lf 954862087049461892) (lf 9297978751853001097240) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 8560172030501967134728) (lf 16980091053) (lf 16980091053)) (lf 15906676901) (lf 3506553)) (node (node (lf 15637815463) (lf 1008900880974069804) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874249) (lf 9002758786880050085908) (lf 57729796874249) (lf 57729796874249)) (lf 7315529777) (lf 864785697394393132)) (node (node (lf 16040468655) (lf 8265042163909842763828) (lf 16040468655) (lf 16040468655)) (node (lf 44535523123217) (lf 9002839867066505691184) (lf 44535523123217) (lf 44535523123217)) (lf 1153060609204256956) (lf 963882476215304259)))) (node (node (node (node (lf 1089541) (lf 6420151563962208682000) (lf 1089541) (lf 1089541)) (node (lf 12953460911) (lf 7896071254737473241142) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1153035865627951152) (lf 5839167571) (lf 5839167571)) (lf 3514795)) (node (node (lf 11678122122) (lf 9298077826646756917264) (lf 11678122122) (lf 11678122122)) (node (lf 35737953542169) (lf 1135024762163740750) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353237) (lf 130855843250256) (lf 16980353237) (lf 16980353237)) (lf 3440973)) (node (node (lf 101165338624136) (lf 8265096191712208519192) (lf 101165338624136) (lf 101165338624136)) (node (lf 614467) (lf 17180983304) (lf 614467) (lf 614467)) (lf 860233) (lf 864770297789153296)) (node (node (lf 3154485291) (lf 7896026214343152943150) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1153035863748902932) (lf 1679437) (lf 1679437)) (lf 139104664576213) (lf 900818892459933748))) (node (node (node (lf 2617319431) (lf 7527046280379342618640) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579237) (lf 1135007169977630774) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 7674737348549831868472) (lf 134705007206597) (lf 134705007206597)) (lf 3244321)) (node (node (lf 114908697043081) (lf 774702704026288152) (lf 114908697043081) (lf 114908697043081)) (node (lf 499763) (lf 7674476113383164837896) (lf 499763) (lf 499763)) (node (lf 1990885) (lf 17181802604) (lf 1990885) (lf 1990885)) (lf 3424599)) (node (node (lf 1368227) (lf 7527082324569524437036) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 9002803818478277361676) (lf 117111747289221) (lf 117111747289221)) (lf 7315497005) (lf 774708756306296856)) (node (node (lf 90673421238059478307651620) (lf 7896125293534955274286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 8560172045895129923620) (lf 114912724033677) (lf 114912724033677)) (lf 16577880279) (lf 900825483422752832))) (node (node (node (lf 13490135177) (lf 7084360451406527102992) (lf 13490135177) (lf 13490135177)) (node (lf 134702322573461) (lf 9298077853035035983936) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650887) (lf 8707755023276515573828) (lf 16577650887) (lf 16577650887)) (lf 3457327)) (node (node (lf 5704425477) (lf 7084360455804573614104) (lf 5704425477) (lf 5704425477)) (node (lf 8389140541) (lf 7305703361494888349704) (lf 8389140541) (lf 8389140541)) (lf 7047258149) (lf 3375473)) (node (node (lf 30239724199943) (lf 7822284272944942678060) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575462789314) (lf 129751768203276) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449731119) (lf 954852741401444376)) (node (node (lf 8707709976289488437388) (lf 7896026217641687826484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588720623686) (lf 8781587019075087368230) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 1007723) (lf 1135014321366990912))) (node (node (node (lf 95117487743115) (lf 7379562399781945344016) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437512784544570728486) (lf 1008916274136858696) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14765670602) (lf 114362497499206) (lf 14765670602) (lf 14765670602)) (lf 3522875)) (node (node (lf 1499289) (lf 7822284261949826400280) (lf 1499289) (lf 1499289)) (node (lf 4228309039) (lf 108860778528776) (lf 4228309039) (lf 4228309039)) (lf 7449927751) (lf 3391869)) (node (node (lf 12416589989) (lf 8265105209906579554348) (lf 12416589989) (lf 12416589989)) (node (lf 128107132035271) (lf 1153018271562596372) (lf 128107132035271) (lf 128107132035271)) (lf 1657385143260282928) (lf 918841537910636588)) (node (node (lf 1071953480082866342) (lf 7896125296833490157620) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5436448841) (lf 7674728336952530599984) (lf 5436448841) (lf 5436448841)) (lf 17249001711) (lf 1135019269370642508)))) (node (node (node (node (lf 4630814725) (lf 7379382255796850196496) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766673) (lf 900819986267308086) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309215443) (lf 134152230699056) (lf 16309215443) (lf 16309215443)) (lf 3211529)) (node (node (lf 3288473613) (lf 1134986279256702992) (lf 3288473613) (lf 3288473613)) (node (lf 106115288719541) (lf 9298167937122211463254) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338127) (lf 8781695128555888640080) (lf 6510338127) (lf 6510338127)) (lf 3359055)) (node (node (lf 532505) (lf 9298167903037351002136) (lf 532505) (lf 532505)) (node (lf 1663171) (lf 9076897037348888281096) (lf 1663171) (lf 1663171)) (lf 7449976939) (lf 918841536031588368)) (node (node (lf 11611234443) (lf 7527136368864564609070) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 134150351650836) (lf 59928551661581) (lf 59928551661581)) (lf 139104664330421) (lf 98961281540148))) (node (node (node (lf 40133315338245) (lf 8264916043329066860560) (lf 40133315338245) (lf 40133315338245)) (node (lf 31339638464533) (lf 9298122883533751631926) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 8707800052675719594040) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3309861)) (node (node (lf 1220755) (lf 9297933715856727310360) (lf 1220755) (lf 1220755)) (node (lf 1007679) (lf 1152998479547695112) (lf 1007679) (lf 1007679)) (node (lf 1990887) (lf 9003074085033454960744) (lf 1990887) (lf 1990887)) (lf 3391835)) (node (node (lf 10773348927599370608674) (lf 8264952087519248678956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412634141899923931268) (lf 8560117989505461846028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307900154029) (lf 878300893584719896)) (node (node (lf 90673421238059478307602444) (lf 963865983540903982) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 127554355527716) (lf 130306960629957) (lf 130306960629957)) (lf 16577650871) (lf 918841539252813888))) (node (node (node (lf 13624254603) (lf 7822230214356251344912) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 1135012667535769664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 8707800059272789360708) (lf 761931) (lf 761931)) (lf 3391797)) (node (node (lf 117110136283283) (lf 7822230218754297856024) (lf 117110136283283) (lf 117110136283283)) (node (lf 499757) (lf 8781442887394336833544) (lf 499757) (lf 499757)) (lf 7852564517) (lf 3482023)) (node (node (lf 10847144912192639614982) (lf 7822320301741961707564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 8781713105571002810380) (lf 57729259987013) (lf 57729259987013)) (lf 7449976937) (lf 1008889885857701912)) (node (node (lf 61026184060967) (lf 7527136372163099492404) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879339946054) (lf 127554489745446) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 14020088513050675216444) (lf 109964249645128))) (node (node (node (lf 112709673787525) (lf 7896071233846752313360) (lf 112709673787525) (lf 112709673787525)) (node (lf 16577405111) (lf 9298122893429356281928) (lf 16577405111) (lf 16577405111)) (node (lf 8389402717) (lf 9002947965552190685254) (lf 8389402717) (lf 8389402717)) (lf 3473729)) (node (node (lf 1761427) (lf 900803493592891416) (lf 1761427) (lf 1761427)) (node (lf 11806208975238779568176) (lf 114358336749576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040927463) (lf 3506557)) (node (node (lf 15637717129) (lf 7084360467899201519662) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035209) (lf 8781478922788425629716) (lf 128107132035209) (lf 128107132035209)) (lf 16443662547) (lf 1135014320024813612)) (node (node (lf 3288719405) (lf 963869282075787316) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1153029268558086192) (lf 5436416017) (lf 5436416017)) (lf 2015470) (lf 138546787237955))))))
set_option maxRecDepth 524288 in
private def p24865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdec273851c8b5b02fc07445a7891e12a22a9c5ad096e169a2a7c553096a153a6dec6010bf936ee2e9848900de117c29c81bb1b731bf4325c6df0c9536de2c8859314c936d61fd83f3120d193e341864e8def16442ee86f70dfa1be436f86d90c9615dc05081ba9b67065c0f34db189ea054a21ac43508ed36be1f98dad8416116a6d5c1e70dee1be43294da980ba02126d3c57d0b49368e0378b4e967b368c59e4da587e610041fd8a829b472d642e48b549b4333e41668585046530466078c110abe30326cfc0c508ed367630284ae9b37025c0cf805d03a9366610d8d9785ce0c3a33bc2c50d0619da334c6ed0cd135a60928d689b2b01740434c15982a30326c9c139033e00526c8cccd1af109be137815e989732ec2e48c4a9b1f0c5401d834c8de7171462146f18de221942c7885e8de316442c988a48c7718ec346c6f30c3d1976372865c8c3b1a34378861c9b1b109c6c5c6fb0d5f1bb43574cd58ba6335260acc130b8630526c4c4d10b0611da6c3c4a30c11361614a829d141d05160988d2b0289360e17a82fe8dd71bec2e686138c261baa6c0c2d70bb935fe23f85da864f0c4c1934141826205022eec5d30bb935f604d80a501462cba2edc5d30bb535ee27f851c9af30ac40744d778aba35d60ce82cc8aff15fc23b4d738b3e17c2047c0bf01d5022e0458003011d35c624a832d079135be2cd859709a1117e17085390bc10ea630285fb0a0e0ba424985f30a4203c21d2c3a508be0ea223dc47b094935b6244853319a935ae30285fc9ad3047409188fa9acf12642f940f18be217cc2be84eb09a103b6076800501e13596018833c9ac7149c1ca4d6184263432315c6ed0c550d6618e84570a1a0d626afc4e7067510de219843708ed35762be827f0b81356e11882cc9ab312541e64d5784520a1a6aac2ed05de054a6a9c0bf0205354620c84769a9f13d4019833e8d131b143444d4d8afa1702320c50306a9183e307864086a70c741a94355863a0d52288c5090a2207da6a2c31d1a89352e0a480149a931234240897a83e307c41664d479a6a1bd20b4c1690a16143e28785fe9a8b14441aa4d43826e05a26a0c40309511a7e34f87030d8d037606e80e3002934fe26285a49a7b125421e4d3b863a0d6269cc2b105ce086c1844d378c8e34d6381869e8cc715f42d146198c32198a359c6f30d0d1a9638186b28c2b185435246498df21922699ccd10d9134c635987030de91aee36786ba8d6f184c35b4d2f8d761b3c3364d2d8cd21bb43514d2b8d121b1431f4d2985ce33ca317c6610dda18ba693c59105ba177a692c5210a95348e10b8cfa9a43198437686fa9a3f184c33482729a3b06740fb4d1b8a02147268cc4e50b4a12fc28e4d158c2e1bfa689cd070a6a1bf42bb86dd8c2a1b72683c2df1a0d3436173830899d70b6c6754cfb85620c22319c2ad0c6533e609c813b059933ce0ce81d2906b0bbc2a385f487a7101c20184910c0218146798cf907a633ec41a4ce98ba633a230dc61b0cca09ca67dc2d50532048c44688690ba612342c885df0dea186c332881f01f227742da888899d7174c24685910bbd27761798cea906b100c20388350246101c20189dd10b120d667d8123111a14d441a462d8df218b267dc2d50246223443488350ba61234179829304121784523ccff05fd2776175819d0422051c3da83bd039d1ed60a382eb0399197e37c865e8c4b0c7c190847687a733e443b83d314891846113824a87a7283c3dc87b5149a0f8404a811d11e203e40798a49002a16d41e981110052038c0708a4713ba163c1478c4919f615f42d343d381f229242da87b90f6a03cc00a8a4d091a0b8c2e98d0d0bbe1bd437b86fb0dfa186c30886130c2a199435986bd0c4a1b64357864b1a2a25440ce808307a6291c6898d17882e10aa68ac2e3041601ac0548d09007a0af41608117051209ca689c0d111e203e45248d118b6a1284687c41708950f4e52685d3066e111421e841508ea15fc20c83cf149214bc2a285b5094211442d2846f05d6053c1e981cd03f215da686c7b90f6a162c2c78a47087e111420e83370029342e669857a9a1314d40dd4d07891a14d42f04d058452340e0ce82eb059934062e982990b220bfc2ee8cff99a219ea679ccf319f333e443b811d01ee23c222dc5d305c214d42bb86d70db2186c308869f0dee178422d8cce99f303dc40f4cf3812e018c02e806108ee10546798877149a29145078cf901f229242508cff0b6a1bd430d86b3089533fe24682e30ba6177c2f085910a5e14d44ee895105d633f60a381d499f72d6c08c809b1742043c58a4cf9823a23c2679ccf3103f047c091881e99e733dc07c8cf299ef0bd4179898e99e733d41498cf299eb048c4344cf38246221444688491112155c16b820319e12b4e596809b15a533c62da8cef85fe194633c861b0ca21994676c1e7058209ca675c22704e533a624685de99cf0abc672c0e5022d338e15785a499c3139428e4cdf89e20d02369c6390c871bc432146818c321a0232dc6190cb5182e30586d30961195e36f865699bb079c36b8cdb8e06194266cc0bf0029335e20c843e99ab15dc2f08cd38db2334637c86f6999f117c1ed4ccd855618ce17283088c2f185c3194ccb969e2cbc2b18b509993131425e80f901ee1702663c057022d331610185570af1) (q (ReplayFast.packedGroup 6 0x3174580836118f119ce2e986729d8f0b4c0fd8ec688bf11f471d845e9d8f065c0dd4ec5882e19d2761c3d3081919ce33985e09d830b4c10482fe94f716442c98a7a9d7f181475b4eaf89263aba75ec47f0d053aee1748603061d1b3e0cb81fd0d9d3ae62ca824a910b0fc444246479d26079c66d86469d6f0b94156830c9d6b07fc0cb853700ea06ea742ce850df53ace33082489d63180c186465b83ce196c1ed4e9185be387c2ca86350e023a42757c6070be53ab624485e09d57065c6fd4ea98b061082753c2e506193a9603a8e8c9d471bac6744ea18aaa35aa74fc60509593a763388647036d08ee11d811a9a2b345408d4465874e11942524e9b85920b1c0b081f70bee0a1a74cc227051e092274bc53505c21afc0358e958dfa192c749c19703fe06ea748c5390912178a747c48908bd3a361c783a69d170144744c2af022d3a1e2c785cc9d0b1abc21544b18b6a09ca000c00109613a0e2038e0e9d030a941844e7f8d7a1bba73ec227051e394273bc2eb1ced39ee2038e79892212a273ac07d1ce939de114814704bd39d603b80149ce708740a381889ce308a41314e6f84060bfa736c051022d19ce33986fe9cd716d43604a47948e177a734c24b1ccf18643584e658b2a394270ac4850b9a38542ef4e6385fe33fc2f04e5989263962730c5e11cbf384c1d04e5d810202ea72dc38f0741396630084aa9caf089c728c2dd1ca139561f38cc49ca718042574e518496198437d85de9c9f342c2ed4e4d8bca073a725c14704c139261738213061d391e1c783da9c8b03941314e43881a12ba720c3fb0dbd38fe2c7859113d938f61738e289c771bfc35e84a49c7302040e94e37890a1a0a71ac58f0bb538ce28682689c630b9c10f8e289c5f089c16e85910d06033c690cd21049514ae668868280cb074c032852b072938b613382cb039d38ae033811a9c5318141874e27890a163c2ef4dd18b1e33a26e3cdc70a0e3742318c0750c6138961a3844e9c471a9c1ed4e21844e19c2318c3251c3e18c41d24e1f85b2120c03a8e1d81b2046a70dc48f0955386615882210621385e1d386310235196e32d86a89c2b184c37d46318d3218c2709c69b0dfd384637d86130ba1383e1ca84769c1b1bf434c83a69c1713b4704c1cd1c0f06842a44e05887e10ec701c0310dc93806153830c9af713a46bd4dff89fa0572162c1e70cae0b125d9c425176537f630a846e9bf719c432381ba9be312fc6e844f589ea37c2697cd2f089516062c082329bf313d401983429bef017c6b14df58a5206926f9c4c5096a16a26f8c033068137be1d584768d8b0edc6ca44f9805a1b120efc4f903bd37b61208dec86ef140c1bb4ded89be050a296c3910a590dde1bb83549bd7007411f81429bd312cc1aa4de781020f2a695c68b0c1e050a194c4e1028234ac1944de383de025a6e6c1ef1b990f46333827287970f2c23983d09b7707d42858d429adb12f42a44d2789fe3722689c4930bd9342613d81029a0f142469d4bbb891e10f25dbc491078d2ece26e832893bb139c19f470389ce35ea37cc85d053221ea376c475079119163768bbb06d22eca311c6450c451bce271851c8ddb0d8c1ae8bb68dcb13b419f44398c4a10e236fc5d31ad91b562e98d128d9f0b846dd4169826e05a2366c2e11a111b1618d8de28d87170c379445f8ba6117a1d4c3a91ad5178e2e985e2827f04c409f41438262050a195c31306551b0614589dc82b704cc0ad434d862a0d320aec13302b91afe2e98d068d07174c69345df8ba6177a2f0c5d30bc119be341866e8c6b1a0c31a46738d9e19ca35ec6cf0d991a9e36786a68d371b3c34d40018d8a000234cc6df0d31189e36f8626817b1bb405e46918dda1a42330c6ed0cc118a637c86288c1b1be4306405b8df2016a34ac6f90d2919d638186748ccb1c0c33246378dca18da258c6d5096111be360846e8ceb1af423746738d8611ba314c6bf08dd0b1633a82c48c1b19cc16240bd8c5202f2000c60d000137162f284eb1b893796262854a8c4700ec3114db1826a36c26b1c31f1ac5359618d8d649aab04d46aa4d5f8636357a0d2c13903490e5618f839482a704d40a9433d86360cf21a1c31b068508ce09d823288430c842104ce985c633a219fc31b067d0cee18d833a86af14341ab41c1827207026a7c31b1a9d20d624c88349bc70edc19f4de1883211620ebc0f3002907460e882c903ad377e28483549bbb14842a4425989da09626edc023011d3766283852109a11ab618282cc8a4b1be435644398afe11dc0628420886b10e421a432986260ca20afc13302bd070629281c083bf04cc0ef4dd78a4611da6eac031011d0d5e18e845706ad1416282851c8ce31c0c33882c49ba7157426285c09ba313142ae444580460162220c44108e211121a0c31b0681373e25a855c878311d422c4259863600b41e0425184b20944166426f826609ba347c58505991916322868e87830f0c19f41ed87820ecc23b41c183da070403081a49b9b0174056809684df13ec1374dcb8626006c1944dc98a4215726a9c1111aa5370e03380ba8d1b370c2a446878d1a1a1a311c13309fa057a02dc62300b5371e2e085071ad51916362864483bf077c0ae4dc58a96370e26285a299bf17ac16643518636337a134c31d06a1099613482c704c9370620185a69b7f) (ReplayFast.packedGroup 6 0x17f428382dd0132123403580970aba37247a18003096a2d040a98b29048208fc68a90028def35a4806900f0a6a082c80a90130dee402c7df8c2c8def17f42aa81970a6a082c17086f69c3b0b6c2438e1ca02b0aac7535013823a2382616c5911859404637a86bea01f047445e500d823a247a805c11d11a130b66188d3f185919de16c81ab048208dc33b45dd8a6a17727ffc2f91ffd4026168824aa00f262414589989a4334848015005832e0b6430645dd8b221772801c2dd0bc540061588310847b1924306823d036d3cae7958a8f0a6e25ea795c5331e550efe17783be9fff3f7414e88e09ffb0bbc1664ffb85de18227fac495079e3fd41e64ff9839a148427785489fef16d42e64f8f99f23e3c2f9400b8016025a7fac32d08213fce14682729f1f14f47c743b3892a11dc1d984429c430bdc7104fd79fe63f5c4f34ff385320a3c50c423184620a1a7f8c22704913fbe10881611a3902765718b3b013a305a7f6c00b000a021a7f5c595090a034c7284fe9851a091a7f3c21b1d013f9616e8eac9fc704d409b818a8c5f03643174fe18292020c0e84fdf8042021a7eec299053623ea7edc0d90b26092a7ecc55707b53f5e14989d882bb13ec0ae4fd583de088a6fac2cd03e707cc6fa4bef97de34fc5f54fd38bfa17ec79eccc91dd119de33b87010bb934fe2758d3e83d33cf437e41e583d20af40f24fd189d2074275cc0d91d71399624680d91cc93f3e25985a49f9b03cc1194fcb89ca1692317c62f04953f262468e509e1715647854fa385a606ea131c263005e0982597cfa30132103c6d28b2e9f8f106c23b4fc5801e00240424fc385da167c24b85f49f833efc1874d3d866e039c69e4fbf83de17f27bfcfbf1e763dfa7dfcf3b14313ef622e844a9f7713a427282649f730834105895a9f6f131425e85c09f6b10647d9c32d1a793ec6275854a9f5f04e409b81f69f5b36e42ee41bd9b7206f27d5c4bd0a953ea607e80149f4f10640814fa5892a35427d1c06b00da25a26fac0611be93e8630985ca9ed31bd4713420784520b320acc20702b2269a100c325084e11a41d04159840207f44ad415781c23da2000c15902ae00027aac1b501923d527cfc4a11a6a1a941ed846908953e7624380d108613e6e2ab845a9f3317042ff4f97892a0f1a7cac06b12f53b8627f8ee09f27067410881ce9f230b2c12a81ce9f1f17ec2fe850701e13e36004801301d51676175859d0a8617ba57ac35f15e93e2e15081689f130fec1d34f87859607327c2c02100b13e0e28b85789f03108423b425384a60b327bfc29511f53df610d8ccc983b307460c855f18353dee01182649ef3040448d4f778596099a676c5fd0bf615542d78cec9eeb0b5c2ef4f7384523dc67a082cc9edf03941324f6d8ab615647934f6b8a2e1742078c62501e13da60a682648a1f156c28781f69ecf18947984f658b163d227b1c59f1e193d862aa8f5f8b5e17fa7aec34718053d6e28b857a9eb30e3c1a38ef49eaf11c423a83ce9eab04f41324f5382763ca27a8c1a105993d3e29a8197036d3d3611286709e9708ac681427983c60b0413c4f49829e03841324e158b1e38527a3ce8f1c2601ba7a2c66f0e013d0e02e80969e83018404b4f3f8b46099279ec06d0d323c1279dc29d052623b2037c4890a7201ba79cc521039d3cde1c980969b9f12cc6e74f35859a06842ae4f3385960b241304f31812a0052797cd9f0205162611685889e5b1b7433f4f2b8a6a25a2794c22b00293c9e1758d0319f208b42684f078b7a3c1a792c39107260692103c201040e24ba790c2f51e413c8e0a3818c9e430bcc4cc4f1f845a0b3278ec4b70966170277fceff04cd3c6e1668cf903421342127c2eb049d3c6601683429e2f002c0814f159dd217ea789c06103493c462fd8ee90bf93c3e0a781d09e1b0cb4220424f839e093c1664f0b8ab61342784c24f03a93c1e2dc84d080df01bc782c3e91d1914b60d0852c9e070fcc2bb4f0188ea0f1a756c5331d593bfe16581d49d9b051c0c94eb181f23bfa757c49d1a1d392e1f28ecc9bff0bac7254de3816a378a194c01f065134260618d0882c708440b14d01807637fa625c2e91d61171e16b8d0084af312c2e185c71891030612b80c09b630ba47574033806636c26ecc5fd1bb217ea77fc5fd0bf603dc28385c082c7156c0b18d1c9dfb18242fe4efb8406360a77cc21f061d3bde16582c7028e073a6b3c2d71c4d0efe2a38d6687630ec41df847684ef04046dd427584ee0aec13a4ef58942105c35cc6b9089103060608580817f02fc08781028d1b13ac3464ef3856206225d9c4e1003e2eca695c0810a912ece5d982451a553bc600f84e1028137ae2708dea9ddf03640688818864f13541934eed876a353a775c50b1b913ba6283855c8da71b4c0a04ee780520212021c03700853b9624682e30bc13b8e2848dc89dc314042ff4edf9dbe080c0ff88329a7f34fc2a54edf905a0824423434d80720d3276ec31b063a0e1a76dc149006918ee31d80409db313fc6df4375864e1a1c021437386ea0dcc0c64d73892e0bb46b94ed789da13ac21d4ed58cd219f2769c0ff00293b4620c843c9d9f05940c64ecd88fa3a322ccc5990b3a1342765c4bf096616a2764c38b070631e62818d3a8d730f5c0dfc6150d7106e60df82b90371317609287149603))) (q (ReplayFast.packedGroup 6 0x12443ef85fd0fb615241f390670a66325239fc73f0012181425783110eee02d46ca84ab061a124c83182e70fc21fdc39a877f00da32fe29b8b568fc31d0c65b47998c0a12aa3bbc60520851d0e29985350eed1cfe26784c709720c74265831b0e7e0e042578607060e1f9c254848f09221f842d187db0a92163c2998ca3185615c465f473f8e7e0c1c3cc87430132133c00484ab0926124483187e71b2a1f6c2998dcb80da2d8a3ccc73f099e1d0c05a871a8e870c7418d8181070d1cfe14484b9063a004c18d8321001e1e641c3840905620aac1528add08b2025c72285af1b4e18147e08dcb059e1cfc08e87351c2a1c9a39fc73f0e861d9c3ac8f67844e39923ccc2b1099e1d2c009800905561e6407480cf1ece3f243f08593173d418e26384b9077241b27b3c31b06422eea267c31b1ece133c831906ea0eb06bc7784ab783ea025a267cab701660d6c267507382322e627b3c31d0a2e418c64244cf899e004c004800f0822103404b84911ecd41c60d68b56a0df41bc62d835f192541be1b1835d18d13e465fc836118052ade18d831d1f22418c55b4145803e05127c8c31b063a0d6c26084b91f221474586506d89261522835c4c1099641a607c8f98a0cf0c7c1909065894e11da831c35b20c3130425c851c95eb0db457a4f7785d6051c7bb87b49cbf123472f8ee4a0bf1b742b9505d843a051c0e85059863e3fd439190590e4d416e2c78d32a0b3163c24f8d32a0af0b8c756504187e20fe43f54dcb86360c848204687884a0caa26ac4d506da1a1c6e54add8226040a56acadd15a90a8e2cf82a2a0ab0b8429a847f0bc1413627585e51b4d0d46013835094db0fe41f88a6c89b7136c826503d892640f2829c3d309551a1e3438042a0a31cd4299871e9b0b35a48098829023e2202311cd8511ce0a4c478460b8c46182a827c4f5080637e281ec2e9207941360d78140964f06bc5934abf9676028c55f504b81d63adc07750498a6e14d444b4f3589fe142c0c646ed8dda110a0a2c4e10289363e1758d031e69182e27e8d8e89ef13dc30550478482318a822c0930ab9410e24884aaa083123c21d447388ea11cc21d4ca5892a10ea0a2c145065531065de8ca50482310281fc2e90bdd40f630385f099af123c66b4eff85d6051c77f4f0985d60b2c7844d33891a12946998ce8a0773b5c6eb85489c8b0ba4303830e854708a41518e44a0731bac7ba503181e63cc280cc28b05fd1bbe35d86ee9d0b15042cd85f497eb38dc2ca8e8495bb2b741b6836717e93d8e0728f62980b0b546024157855e055a78cc019177919ce16b86729afb2bb41b48b0c980b0b7c8184bfb829e40621e1c3c31e312b765fd836118092b5e55b8aed1afa2c3256acadd15aa0d7c56b503788ea11cc21f503585da17d2819c58b04c540b609a902ca0630b8c4ae502f86da316a55bcab718d20d84642502d8272073a7c8cab715da35f61af8af6956f0d9c1b68c52956b0bac7c843c7956e35f405080a7156908b624c83c6845708ac1168f80a0570abc0728cc6a03f04d480f502980fe0052813c4bb09921542812c47f08fa225a811c127024a21da810c3570bfd3c6e1758f1aa03f04dc0c4501d98ee324c1b38afe9c5b0bac716501b89da0cea78cc4ed1e3108c62dc8230a033038401a46639e3a198a80bc12510cd404e25181271ad2048440e500f85960b241334f2999f23ca4166500d897e12cc2d14b31966206cc5d6500b8526206a7ffc29510cd34c66988eae9fbb0fdc7ad4fc9899612e42d44b3f967e04645bd4ef985ce3be27decfbd0d053ee62c88fc89f2b15742fe4d8989e616925a9c2a5055608ca37bc2830599191e13f82b285070a0c37b40a59fba3ffc4f3403396a6191c6168ad31ad203cc07b85fd1b7603e42fd85070066026466485c11aaa12dc0a4804b20060634088851d1b123b2401680a49b13103c6df808300692ade6be8ab7013e2b625a9c6471ad217ec2fe8fbf1e7902960528b0b01422afa052c0a501362d4a616c1230f992b4e09187d08c8f366401945ed8006025a2c2c6251b1102762c88ea2806702646168f950bfa35a407b8dbb01e603e42fd850703e63ee43238cc90b8212dc26584cd0b0a0b341768fd715a6044c6aa85ed005600cc0be809d1a762cbe1c384108bdb30b42fd85fd1ad203cc664850701ee03e42e084cb099a35543238fb91b7602647ca84b703e6161416682ed1fae2b4c08981110afa063428e8d3b0bda00d41978b2e8bdb022c016849907060ef42f64d559e623ba2569d0031aaa012c0158ad2a007062c0c480570a393e567df82229a2b0ac46254c2d8c8e0ba42fd85fd189609fc0f982cd202a1bde0618c4e8c8f30b437b85fb0bfa03dc07981f31a2a3e548018647024629aa801c12312b53e5607980f70bfa36ec7df8da102461f443e68f309b430abc0a6804b0311191e29a82e10bfa15547dc812300d6286432389a69a2b0bc46d04c4f8b0a08ca616c6f71d6e30b449f8a0d041614d417085fd00d6155407b82b113b20c4410b89890c8f065c17b8646985b1bdc616897b1f2a082c2fd85fd0b5e155407b8a41036a273c7df9000836b089c16d819705ee079c16286530caa118431686490cd2046c0da823f04e530b637b82b1185a17ec07b894d1d6215f42c8828f189d30b637b853505620c4410b8eb70bf6) (q (ReplayFast.packedGroup 6 0x75a3aac0091e151d3e0048f308e9700247b6474980123c9a39cc0091e0d1c6e0048dd88e1b002476940dd801203722ccc0090b311c1e0048e748c8b00246c94625801235ba1d4c0090751134600484d0802b002400a44f7862a13da2a6c2f50cae19fc17f44c7903e23c408e8876877312145fa433d804e0cf21cec39d0a6a14cc49b439d93f614dc4a040b7816e3e121cdc023021e01621ccca7b1c7e27c218fc41908750c7600481d3039e01746a542cb85960b2412f431b8c8a2ef203cc00900f240a2118c3fd14d9069600482311e15004e00981a5169a0e645a241a5873a0e7c62d4013992a2d5c1cd8c6a8013004c004406f8d5e1a5a004c06f034a002409381210e91002618e831b00120b9c18f821f1b2e0c2430186250ef6131c76e8383015e0ee40be81d0898f0c7c02a877a89730b8c08d43b9898e12e41dc8548863f202c0d28013063d133e1098d1c89970b9c6914009901606940098009063d130630185fc863f048426040098026202c0d2800902421ce43aa831f0026202c0d2848102421d54265873900120f842a686c90d2a133c3a584050e9e14dc752454d8026202c0d281210eb21d5424f800907c211ea18fc1a5024212041f0831f0d7e14d437e8699099e1c342028ea50e9d132e24b862487eb3424166401380261ea42ff43c58b2234ca044ce3b20a9003e37a8f4d0599002600487070012022418e831b001e02ac1c1431f82421d9a044c625099e1dcc004800f1016069400983c509321f7c38387e707e214d465080930aae1e12007c31f06360f2426583ca8013202c0d287f707ea2d4c26384b90a9a2ba43fb8013063a0c6c63d8ca118be32741af800904422b4a004c7db0ee6002400780891b461c6a574c7f7099e2ba25a9c7f720c12ba63b985370fb51fde18d831d0fee0e02569c567181d1fde3fb831b063a0e0c26384b90a9a06140098abf992a291e6058563192d204e11080ba8fef1fdc405c0131ad5200e1b1836f15d1034e242841701a62fd23f5c58f16c10fd640187eb07ea1f7a401c3e507d61f6a14fc2e5053d1fde82081a48997131c25c84cb0a991cd65a982cc8e47180c1df4707898e12e418f831b1f8a0f241e584cb8932152a260c1250e0d004e03781a50fee1dec2608625093212e426584950b461c8c00983bb0772049482c87348027133c18e801300120c6c1c1838100ae03ac0bf8c9918b62e4c5d98bbc8983131c26090448fef1dec03784c709821fdc2ae8093081d1fde18e831b07060e0402b8185030e0154312806f034a004c00484cb0636404c6258ccd093603a47e584408ef7133c03781a50e1a04943bd871a8fa30b5c756472387e2100439147bf86ce2baa3dccf9f0d8e12921eac34707a91ece34f84a48f5303dc3df452b894a14ac364472f8bf609fc188471987ce0e3c70641a58e3206943e8471985f21c64569872f0ef7131c26080f70126157483547618aae335238cc11f0ec10c8624385931a2d0c2e1198df484970f9c74641a58982131c3bd82890e3206943d482db06161ee419082a50f66089c12586610df633ac40986031f291ee600980091af11e3e0d6811a86430c6c190858b0b22164c40987b910051dee3bd88130c061e3c01987f68f1f1dec409860306211dee0d284b9099617642d287a90b22123438c878f05b60c2c26386830dfe185c08d880b06120b9c3bd854b03fe14d4615480b9016086c3bd480b80d61fde110872e8e3306943d482db06161c643018813091a33ac37f86170236164425c84cb0b4a024c397811d00d6027c3b0877b01f203dc6b082131aa62dd238cc09300661cba0d2c7e505560b94263800f0e5e1c643b08d2319f61e3c0fc821b0ef6069416f806b032e312c10382cd10261ecc11285d30a6a0bdc6fd4719823a1cba185c7190ec2033c18587a90ec2047c3e887e584423332185c72f0e3204743b0429f853e0c2a3ebc55d0bfd1efe26084cb01f217021d2cead0a661bf434c83a48f73125c221477f8b1e1c7a3a1c60300651c7e16b8a468e331c7c38c87428e3f032438f88030efe03643d4477f855e1d0a38cc0c90972132c18d87191006338c220471981f212e426584230b4603dc38c4743899e1f9439fc0c9198d1c9e02981168e3f0c6c190849708791c663d984c109960c6c40585c10b6a32ec5d0842518e1117e1f2845e8e1b1d2c09087e4817f1b24252406f80de124c312406f817e131c26084b9063a0024265831b001e1c3425784a90b4e1814248851d0b4615241c18055030a061c0bf8057010e07447c682650e321c7c3a1806e8e3f048c3eb47198e6a4144037470d817e130425c870d0e32102428e4719898e12e42a4871920ce32da38cc0bf081a0dfc83390510012003c0438719001e025c7df8abe8e334144007809b013e025c7df8ae28e23084c694470d898202fc25c84030a3901be77286fd0dfe1a6430b806f0e3e1c9c3868e1f0e2101be08e87550e9e01bc39c40bf899e1dfc05f871b0e7e048c3dc40bf8efe1cfc26384b9063a002418d800f070e0e042018e590a9202fc38c87bf0fae14cc83380871b951c6620184c70972152409180bf87c21c6438f87350e464144244838f05ae3ab437e8699074e419c08f81190e0e2e9c07c80f7017d1dfe18e831b0efe1f8620483808eff396426787e7098e130425c8625208a) (ReplayFast.packedGroup 6 0xbe4121825f02020a4212fc2eb19f1090e39d87370e521c3c121825f05e6047c0808740848712ec0038011099a16940748cd70486178a39dc72905f238343b147378e521c3c17c84c30976133409d811f02461d8c382810101260acc3a0873b05e61e140d687510f561e02394c0f90e1f1c3c09187370f42132425d854b0986133407b85c10f1e1c4c38487290b6a14d465a470f8e6e048c3d084c3099a33e407b82eb0b821e3c38987291cea1c3c2da8ce91e8a1b0239ec4c3097604dc09a821120051cde3d08cf9023e1d5c14c873d05d61cdc09182fd05f61c14049873b0ea21eae0cb85571b561afa3abc11f0f421324261801102461c1408180930f1e1cec3a885af04fe1e4c3ab90450406155c5f680b50b4d1e960fc81cc8bc7178c5c047a18986133408f81230ec61cc407b85c10f1d1e762ab865a8f37378c257425f891a0b5409c813b026a0bac130825f0b1603242ef871f0dfe07e430b8e2b03991e5e264800d091e106474185a68f2712142c790388f1f132426180930fad1e0608f87368efb015428e4775824e1e92389c1230e251d7670f81270eb91db617982f501261e023b4c2271fd5178e2f18e3f0ead178e06880cf0f410df61be820d04121c221bec71504161dba148c2910f261eb414b8740835b06b43b482090f0506b60ff82030edd045620485a6811b391425d84cd011a06b41be85e319f20b9418187750b4a04543b68d791756033c6ec476d9b46090c29a876d091e047439880b309591dd6158837c8bc704e409d85e305ca0b322f1c37d035a023409c813b0bc60b3208ac0070022045407445e3860612ec26685a51b9630c42b6818719810df60d6808d0a5e130c25d8007001a178c3be8fe30a660df43ba476d8242203a2f1c1ad011a14d42f1476b8536033c5c045e39fc614bc26184bb000e003429b87f306fb147402a837d06fe02141e545518aa206cc0d88bae8aa32cac0d78b36835b02340d685e306220b9425d80070022133409a8edd1b2216942a88dcb1b461dac5b581af16ed1dae3b581af020e2b3a3b5c10715c5154609a8c31178a15445d545e3835a0c3a2a8c1af1b2506b609c813b035a0b32121c8050b2235ba046ccf91da6090c04681ad8606407a046cedd05ca1e3c008800701d20c4414482cf054a1e5c046876d035a1d8c6d18741091a178c11386fb0cc23ae470d8756835b132425d854b019e12ec26685a5000e00345d28b731cea2d040d68b64811b12ec26685a50022001c07484c9001a1c3c3d5876b0fbe040c2a8808d0f36335c03a87eb0f411e5e008800701d2132425d8135001a1e743cb870f0ed61f7c2a8808d0f3601d4594479d826a12ec26685a51b462f123cbc4bb099a169409a80cf16d22d9c73a8b41204d1e3e188828905ca0b3c25d84cd0b4a0a943cb878f099212ec2a58cc28f2f1e943ae8e8d101e1ebc067848d044e34823c7c1211b45090e67c82e51da60b3c12183030f1e0a2426484c30976001c008805100aa0a946c88b250ed61cf43cb81210f4a1f7c3ce80ab016615443cd83e300ea41146654b25897613342d28cf9059e132409a876d164a2dd46d18b41019e15445b34b75826a2f123b6c77d1b261db424682270b223482592c4c90976001c0068b251b4609145bb81ad168215445b2c08d16452d0609087df1d192c9625d84cd0b4a1324592854b18552c9625d84cd0b4a06b40558b648f1f12ec0038011099a04d400680850e1e1c241588d910e0a169473a80cf164a2da40d68b748487001c0068243010a1cc477286ff0c2e1234384870f099212ec26681351fc6152c7e58b411cea1e3a5a0cbb117d606b45a04243899212ec0038011026a090c028854b01d22ec45f58b7d1b2606b40558b408487090c7f1478f98562f0c11f878e8487132425d84cd0a963f2c0288007002203a45cd813502121cf411f824317853b7609b81351de53b4e67c82e5097613342d28007001a026404284c90a963b4c5998c2b00d6372a769c4c90976152c26685a5013e082c6e58b609d4b04e409d82e705993a363d28591101d39d639885910e1d391e2a382ef205939161748cf89c7f036439e4e1f8242047c3e64ac79c3e2b9c0848ac69c3f042c0838b789c1b047c3e94b8f823e1c525c4c11d02461d125c3c0931f292b16028901e95870bcc17a878095832b045618b8f06d62e1a561c36106ca2e22560cac315820d74562429185220a34145874485231cf414887949bf7100c2574df5844606226ecc5350f55372e3b585910ef9368e39e85910ec5364e3b580cf0e6d35e629a8762900b1eac2c988049adf163c3d04d55844e3fca6a5c3e71c8d34a60258149031122161fe888499c7412441b8533108133661f883f9120d32ee35e866c981f0f9c72f4bf59f5e1d3a5d9c34719192e8625083ef16af0d1c1ee4201890608020fdc1fb1b052d4e10b8ccc95d303c42fd400981220022569c5bb0b6e134253dc6050bf529b619283a0903f180417685f09017124c2fd80f10bf91b4e2c882992071187620484ae89fb006401b86d302bd0d3627e834d0c3a010a3fbc04d00290dd600d836b006e0dd23f3c05d00520022078c5070be6148407847df8922101c25647db840e1702004c00919b11ea600490308f0b002478d477b80123d4a3b9c0091aa91d9e0048f288eb300247d441d78012)))) (q (q (ReplayFast.packedGroup 6 0x122c03686750d260fec1d146378c6e19ca343c68707ce0fcc38e46878fd20fec390467386320c5c3f684890a6619ca31bc5d306320c5c24286258cea3da2310c4911a81178e3028e1a88bb14cc72f443186260c642c784851b1a359a216c42d08ba10c22ccc317063218a22c2c293052a0a3c46b44d1876a406a003c2e90932001a266c2151a39132682f86fc8987130c06780d91201130e46c80d113d9001e003878a8977001c3d04009800e00221d4c0070fcd0df600387f6863b001c56940f1800e03c2180c0070ee90a46003831c80f3001c03c41a5800e069212fc0070f51075e00387728367001c2c241ad800e1d6209dc00703ad04e60038754826f001c3a74135800e1ce2097c0070e3503be003870c81bb001c06e40eb800e1662074c0070e0d02360038624810f001c1d44041800e134200ac0070029004623f849f07d614aa006c4050175001e003800d002203bc09c808d0e6e021c38a40118e6e03bc09c808d0e2a2d043ae400d800e004409d80ef098612ec09b81350d0e1d148018c5d0f9a00343d686870e8a0abc3ca82270fa60abc3ca8591097613342d28289091a03bc2618137026a399472887c50192169c2208dbf02260632008c0ef0ea2001c3e982e3002203a4020874503661eb414a878f020616bc3cb8e150f89010625187d301de026425d84cd020a2b1402882af025e1e542d286370b2218840d680ef026e04d45708baf1796006401b804081d303bc3ae8087958a0abc15480e8800f001c07782f9010e097c07581270eba203c56282af091a3a3414481ad0e3d097e04381b3010e0be467c82ed01d303bc04984c9098613343ab855d20d20aca043c73105f20a42003c0ef01d20234003825f001a021c148c7370e1d021e043874084bf03a400381b381de1e3c13f8756801b1c5407b8b88800f03bc04684bb000e00340d98faf04be1dbc0498715010a021c692837d00d61f4c29a8b3284bf0bcc3b6871283672b0c2f140e981d204ee077875081d306cc09c84c30976001c00884cd02761f4c1488b890e0a1d143a0878305ee1eb43c787850b4a09fc12f80e90b221daa148c0f7036603bc09c87d3098612ec0038011099a04ec3d682f70f06024c5fa80f91b1e1cac3e4825f0b4a17042da8591185d06ce09c82f901d61d74093829081df0c041108b4b0f820c0426484c3026a33e40778093016a02b42ae87830aae1eec3e683f1177a2d4410e876f036618242f58ca08f772d2c18080ef0c021f4c04987c10f06155c05a81f9043a1dbc22d83e71cf21eea5b3c53516c92d2e5a583010992130c266809301f203dc2ae8f9896cb0fc423f8cd496970c043ae80eb16831804077473d88fe38ec71b470985d6081a1e9c441076e12a2180c301010e0f4c38481230fa50f4e38483d306022e2439e80f716810f4e10883d2968303e426184cd1f311cf626484c30ab90f4e3848087097613242a5830103f2130c003800d010a1cf430480eb0ede14d403586bf0dfa2e2431386dd01f21f0469d83f31e8e02a45a58b4f0af61eec1b383d28e7b1cf4387c0eb0e1d1cf625d84c90a961dbc29a806b16c51c26006809719f20c147df43018e121cc438a830119f11cc6043873c8e13021c3a08709060a33e2384cea7010e1cc426484bb0436152c3848535097613342d28e7519852cee14c871e965712642fa477b829e1dea594c191004a062a140c28105991a362f2868c964b07d477546eb88fe164437586828bbb0a6c2c88e110bb92c7e002810295eb087472e4687823a2e3a190c0d90641007600e868695d30da457a47eb83fe1faa571c03703bd0c7e247831e85470bb41514acf89323a12405c4e51b4d14b629f852c86f30de46ef467785ee33b211ec2d9047904ce0d98676800304cc000427985ee09e22eec2d90bb9201614a84b08fe70b8c75c47eb85c23d3a3d7c2ef1f1d1e86174878b8c062ba42604781883a10f23bac6011015077617785471c7106b60d6813903b91d0638a873d81d61d02382c75d1712024c075871483bb07740d68cf905ce0bac38280930e571cf4387872b024e1c5239ec25f098612ec00884cd01d61c543e985a501462e242c880f701f21cf43d687c90b822b742da8b1e8e0b1e0c09380eb0f1507760d681dd01de3a9438241dd9d4a0774382c1d904061c1438a41dd83f23a940ec84c9098612ec09b84cd02721dd416782eb04be15743c080eb0fa61f042d285d30aae33ac2c8878f17ca1bd40ed81dd0eae19c413f82270f591e060fc81390eea3a947fd4139827204ec7fe477d851e12c20d6c1f9011a06b40fc808d01260df23bac4c9097604e409a81cd1a5640b23b1c40909511d763ae8e1f0e891d5e26184bb1fc61df480f47519d4a0232077c4c909862e1a043c7371c8a021c38a8cf905de0bb407786010e83049c39540ef800e00340428715002217f47ea8b3b0232049c5bb872b1c3603ba39dc28b044e402239bce451cb21c3a394c21103991c3e6168099025a3172382c20d040a1e0a148c2f301ee1eba043c007001a07e4148837d1c8e021a2f1c7ad05ee1e0a148c139026a07e4148837d05de0732148c139026a0ba40e6808c84bf1e5407587748487123436940eb8e521c3c39b824301d6047c09187970e0903ae25d80070022133409a80eb1e7d090e12182f905e233e2121c7290e1e) (q (ReplayFast.packedGroup 6 0x374a151c50d1a7503ee07d8121024e120418c8315062e0a8c3a38753093e0c4c3ad82a70d4218a42e987650c061c3a189c0fb02420a8c3a9849f024e1d1c1ef87330c061d92151c0fb024e120407c82a30f861f2c24f85b90d8e1c2a151c0f901f6120418c831705461fec24f82a70d4218a42e986b510190a9e07d83f10e2d0a8e07d848106320c5424e859908921ccc35b86cb094a1ad41f887fe81f70e8439888110546200422887cf05d2180c18680fb0ebe0ab415387a7085e1ec207dc3a10546200424380fb10120c4c18c80d10ffa10a42dc86aa88a30e8408f875f01ee1ff43d882930d610f7e2508319062a0c5c2fd85fd0b5e15541ef845085470e843988811092e0a8c25d87ce85470e843fe873110220a8c33787b10d630e8407d88090b6a1cb435886788e5b0b541d08efb02461cdc3c646b1874203ec40484a106320c5435284508cdf0e8408f80f70ebd16e62508319062a1a9422442a387420a64149829d0f4e1ec4151875e8b1316e42ff441f80ea3a4a097c41f0b1103ee1d0873110221ac42fd83a10b7e1ec407d87a70e622044217880107de1ce207dc45507421cc4408812f01f6200424b8fc31dae375c18e412f87421cc440882ed0b6e16ec16a82df0f9e1de4301859d025e1e142f78ab50066087c39640fb87421cc440882ed08ae16ec07d866f063a03ac3a085ef0d63180c39c466f87421cc4408874d0d620e843988811062617dc29085ef0b163e743a240fb87421cc440882ed0b7e1ec42d7866f01f61d3c2fb85590a5200cc3c682cd0e5a0bdc112827305260a543e78e190ebd1d3e1d0873110221d3626087398e721f3a3a2c0f90ebd03ee337868107421cc440882ed08ae16fc3d885bb0b5e0c7407587410bde17dc30187cf01f60bcc77d812304ea3b043c6872d02aa13343bc474186260c542768c52885f121c16d82270b260a3c06c8e69085d1cde049872c8e630e8439887cf0e6e202439cc0f9023e1d7a39bc3a10e6d1cc61d0873110121cde3fe84a10e6712342e985988e630e8439887fc885f0c4c18c80d9085d1cc61d080f90ebe0474396809302021e343d880ff052a0bdc24683a10e6238bc3d34731812200541d08315062e155c39886f51a6a0f641f083ed07ce1f8c3f8804900f202ec0fc821f0f561de2398c2e3091a0e847138ce90bc21afc400858b0a5e1de4073821f029e38b2308c0cf05361842395c609006503c62fb80f087930cb42028473079103ee1d08293053a1ec407d875e88bf127c22f4717862a0c5c24f83d68e1f17ec22b8c8e8e170fc425246b58c062aca05fc695017d10c6048801487df125c25d43a18d6a0e841f7848706260c64387870a874310c41f783a101a203643ad8ebf0f451c2e35a83a1086235ac2aa870b0d421fec18a831707b11ad621883ef062a1c2c18b8ef5090e0c4c18c8a7b0b5e113435a85250852034406c87531d7e1e7a385c4310d731814343c3e1095d10c634384310faa394c1f083ef07421f2c18a83171dea1f0a218c3ef090a174c34383a10f96166425087c287df1a1c39587c30d0e1cac21887b707de1c5c1f6872b0d0e1f1c72c85a70faa101c38587bc87df1a1c218872b0f6e0fbc1d087cb09420c6418a83170d711cae2f18087100e181425584af09220f8438587ec8e4b033c5604721872201021d0c7210d0e10c41d087b70f7a0fdc72c870b0fa90e8639084310c0a386c1d04721892212ac25484070d0e181438b811d01f21d1a2ccc319062a1662343c6870a2e10c438a8313062a3214629871d89ce1c6e770851c8e2b377c8104713880e169a343c4310d0e1f64383c49120a612a21efc1bf07bd1c1606e8015066e10f2213c0810a8e41721d0c313062a31cc6478de9067501be1d0806f084d0dc628b83708d0f048c1cb87050d0e1c8438587070e651c160498e59023e122c18c8315062e1c1438587910eca1ffc17a82030aae03e41ec880d0d42128431482c30cb51c1621883f70e091c2e189831708b91c161f387dc8ce7080c16b863787ce1c6a218c7050812394c048870b0e0a024c20485a70ce61884218805302763b24018872705120b5438987910f0e1e2425086368e270b5418a83171df619e433d8d3519a21c4c3ff87150fe91c4e6e887128e37155c36f470b8e0a10242d38e5301f21884218c6730e1610c438947158aae0f9c1ec471386260c5c3f687f90a66303a385c11f0ec91c16382840307c219cc18983170e261c8438e87070e660b5c24487148e0f0c4c18a8317092618043d785fd0e16155438347058e0a1c4c72987328e2b14cc73047058e0a1c4e09186728e0b19cc2d384310e4919ce38280870ce61c543998313062e1c4c1f0840308ba1c722ccc5990d6a112238ac4090e273674382c6730e2e10243828e530fa91c1633987170812169c3e3848706260c642c78d8d1ba119ce3828d9d1ca61f5431086728e1f1494214470d8b1e3632382c40307c20c4c18b870d0e1e1c143ff845d0fd11c166b5855508060f8418a83170e0a1fd42e9848d07b21a842cc84a10fde03e408e874c8e0b35ac2aa83e106260c5418b848b00da1c141d1470f8e1a1f54339c7bd0f86174c339811d09421d1c07c87ca8e1b0c4c18a83170926180404387bd0f8617f43d785550ee21c1e245853707421c163498d3507b119ce1898319062e) (ReplayFast.packedGroup 6 0x7442718e0681970a343b44083819603e404a80ff01de049425180831b09035605f8e4a81070484411821305ce06745a982910292206429781cd00ce020c4108e4b0d321bf46758ebb1055032e080876d01f20b9c10d8ccd061203fc144812504360b9c09088191036205c75d882b044e3ee406580d50ba60bdc16d8ceb0dea1bf433286710dba09cc13881950332066c0f081db0b620a44000852f0a2a15d23b6c0f920250b2e1658e4d04c91dae3ac860301511d663b6869f9cb202a2314c601077d132e34f8d4a8633155c6d942a78b06031421042498a8614f4020412d8aae352a054c153015204b4124820b12f1092609686290492054c05484cb040a2732124c249025b054c31480a9063204b4153875783f21dfa153c20b054d04b618c80a903f238f40968319015218a40a9820d0146027c04a813b009607e452d81e914a618847f080830eae151428b81630a3a2aea3abc20d149104b60a9812d01510c6605481530eae0c6410589768eaf1d5c054862902a60c6410284cb13951d5e0548153041a1d62153c20d12b104b6102820d134902a605481530c5204b44bc82a70ed629a43ab89cd1d7e282c302806b0f32386c7df84910aa62a6c0458593166d1d5e0358ebf141629ec2d78d6b0aaa03dc0da8a3e854f02a418c8a9e825b18a4096875705ce35ac3028a7b1c9238041534757815209263b58a68825b02a431481531a722a7c0968a68815309243ab80a90c52085c3bfc60520011de625b8de48eeb124423b4757849202a43148d6b1e7a29ea124c0a90c521d5c1244773866e11023abc1530246097c002800314b60fcc24681e914a6124438385170eae298419b80e30e0a110423a858b1c9e14bc29a83cf010625623abc5170b1e1d5c6e841e985c6123429981e91d591dc619283a284931dac124475b8d02189e1498efa8493054c4d282e30492256403586bf0a6a3a52124c0a902a626941248a53092212a4383862707c2145c52d89e50aae33ac66985788eaf1bec37e86130dba172c7b0857884930b8c124462785d602a424882e3091a269425483e114b63d0c04b855700c233542978cfc84931d5c72040a98c52054c3b682f90eb60c6454a83f305c6123407b8a3d16a628242c88683044e0a3c37d86fd1ca219843138119049202a409e803d099625dc29a8e4f0a260ac410b81928edf16442c78a048edb1d643b5c12302a51d9619783ca8e5b0bd4396475b82a61d6418c89cb0eb625dc0cb806b0ebf1afc3aecdb90d991d6e17382e3091a272c0a98a951e86025c2ab83f300c23354297821b03a51d660a9812514cd1d5e2ab8a5a8eab0ffc7ad4753893e296a3a7c6fb044e3aca3a6c4bf098a1f5a314c62902a6047448e462982a6048c31443df9e12363a07dc3df0681000607d80008e8f0cc422047398aae0ae2314c62902a61ce447c87470e9e12443a888bb04161d323a8c19d05ce0fd46b0474f8e72242c24481530a6601b477286fd0d323c1448847478e72054c31488f9119e1d1c24882050e9b35ac3028e9f0aaa0f8436a8d9911751d1e467815312163a8415c47458a2e173a3a0c5331f110ae629983fb040a1b7c2bb82b9056a337239cc11d02a51cde271871a8e6732543468c988e63155c6d7423d99a2174c11e8d808e5b0bcc4cb47179d9a3e2c791470f9e963414081468f840e3c5a314c1530632047448d45df893e2442228c2e116cd0c660928152862b172c2af8d7e86273c7c3ed415386320c4c4138315114e054c2ef43138632048408f8451114d054e3148121104e0c640a9855110fe0c4c111455185d213043018eb103e61a3c2fd43198aa221fc18c85df0aa318a42a845998b1e38446e845518b3221fc0938319914e0c642a846b585261ac6242877e8d0f164459d4599907a22a42cc883d1152054c4538687060a1ac407b88711a46213c0a981f905ee1eac44d46b1914e04844134687915220f4170853502a607e42fe855516ca226a314c21b02a516666b586050aaa054c0fc86870da9054e314815310fe0c642cc466f8d7e33fc760462982a621fc2a8c11f104d054e2cc860506220ac42cc8e2905ca218430283111c7a20f404388a91ad629ec2838827019e16446ae827f1e3a2c7c6a98d2502a636a42a88ba48b33229c2cc85df824e21fa2cccebb1152229c09088270c66218407b8871051e0b6c1138599107a33ac37e8fb90c96032408c82b10a6a3a4c427825f0b73012c08b4599914e048441382e719f514367098e4a88a3021c43f442f85de0c021efc00508410e862838ee91b1e08a47db43198626213c07b8871062a22a414982d71df619ec33f8cd10dba3ab4449870711360c5e28b83ed19890c5607b80870926180443f8dbd0bf60c4c2838fb71e3a025c03181b286270c54454812706250c5612f8319062a162c2c8815710c10c5616a80f710e2097c18a85df0df619840258317022d0c6607b887105260b5444d8d530632228471386fb0cc20abc43082270fe50c6607b88710526097c18c858b08820c8c19b8331112622241c783e308b90c6608985d901ee21c417983150bbe1c7c37a86fb03f2199433082af10e20bcc17c8861044e1b0412482710b5e04f40aa85fb0bfe063479a8609091e169c6df843d0882106c7e543178192038439d8860862b123445484810627396445342a78a0e))) (q (q (ReplayFast.packedGroup 6 0x1674326c80d043224344898801123e1224299821f05ce0c241448e81199a23b44708fe50b221bf472b86990232092a10cc80d121a22f410c88290066180c5a842198c9a203410c890d117a14dc75d891f091201d4489824b0d321bf435f464d917a2344486853709160b7c03a8e930c9a1a6c5614b4b87ce3e6a406cd850126361447d88d104062d2c486880d123e0b5c31b8912901b23ec46889130aae0f9c16a82ef05ea080c5b28577101a14bc470821d05323bec33c8cdb03ce06547fe80c305212d9636b86e31a6a1a040968efb09423de479d4b4b969636125a8c9131e8e247a5a5c09311a222f448688fb05ea08240cb89130aae33743fd4743891e10fa2cec74310510e862fe85fb0b3a1d2c12a83a0901b234472a85130a2e20344814b41842a33ca59dc1350bfd2cde104820d102916c60ce85b096670f9c1fd8822960323dc06c88d695c323ac14988f48ff31fe44624ad395a62314106881695a7080c102881c958b12840964ac38496244a55dc06d00ea20523f0c7e111e1233e04988ce8e230bac3884ab59f3e1b1a375c5b50dd52ace33c8a0599b636ca4f6cef907e9278e1a38b9091b31abc7ce47cd8f9a3b7a075c2ef045203aa368c21d0da1067e04b819f0e123c5a1fac2e90982312c0f983f490c335342ff484b8452167c0b282668f973bf43048f1482cb039c0d640eb9ea20a846ff80eb0b7a05946ab422f81d208bc6ba47298a0e0c4a25dc4bb12591c460a3872889773a3c4e6445f8a2e30f2095c12108be04ac04981251041117e25d812102561c443b0845f1e8e128c6c284cf1125117e09084bb0ec204ac3889013099e117c4154761824a208a388c0831135143647a881d1e8e23f2267c4c103de3aea199c333009e146c1c344bb812604aa0e6c32518d505ae6b082e7033a073438887cb0a9205ac29084ce833314dc725412b8f6614340cc80830e6a04ac4648821121e22d439889068257020c39a812b1096218425d889705c2338c0ff825b0ec2223a46ac5911cf922a62ab81ff08a1066628687b3020222240cc8121119223a4483890f0ffb22d42f7c2f70f5514363d9850d01061cd42f787d78242049440b45ef8106048444d85ef11251cd607f82e90c06312c26085fb03e616dc39a45ef88fa0b8429c85e10d9e1bf434c80751c96208a286c7d70f6622240cc812111a6232c2f788ad0a6614323ebc7b311121ecc0808199024233643eb88ef122a1ff445f47d78a661f5c20fc2e120aa1bf4325841e8faf22dc3eb9056914f0fe43fec2f7093e0e3c2ab87fc8faf155c3eb86f4833303fc218810102d20b9c10f8811008e05240cc446585be01d429b83f908ca1934749446588fa1af434d84649143049440c489b824a2052449c1251055143603a850c9113088475d4885808e063225dc4790976409243fc5570d8e1f5e69a87908da3051c074905d0fae1b42438c5330a6e22fa0e9c0e90492074c0e881a10c8a054402048018c063be2187c0b5061d1fee1f38800879312541e4474189121d023e6c20d0ff51ea62b787cc88031004442461185b6184212dc4010f51094e12d825289bb038c3b9401d89ba00723d5c1ff0f5504ce2e9813290c3020c41b47b3824e1eca427c12111e11ece3d9883d87e20fe45274827833e06841ca45efa0ae234a12ac5fb0b6e16ec2fe82ef10221ebc12485ef1e2a125c2948df31ea209540ea48018aae2002408c07d00ee03ba407c0d113c5203610e80550e2d200629b880083f70b4c0fd48098b22163c46f47b3824e1eca403c2e103fe1b7a3d9c1210f65132e2528557099520060ff85768f671ecc46247ff8d2634d409647b391ea155c3d947fd832e07fc32d47b391ea127c479838f08fa1ecc1ed4201840226723fdc2050416248a3fcc2931185114e17982f513350d3e1a7845308ae11dc2ff85270ab900960c58191004a0162281c50308b11fde12b8caa83b7313c0ed47f585ce3a023f8c7f10ab9135600d84d48f2b17ec3ca85fc8fe70cbc1c243df85ce0c347a183de8fe3068479c47ef8bd214f470747ed89c63f423d1cdc90f451fa67ab8ca48fcf106402c8027004610f23d1c7a30ab91f8e77087bc8597051c16547dd87060e24016851b06851ef60c887bd0311146628c808c8297052c0c647db876e07423ecc7bf183d1f5e27587ca8fab12cc6b647d39eae11623e7cc110f9a32742b38ca08f9b158c2b68c9e8f9738240e846d1828e3ccc3da44ef88fe11f448741cd83a613bc0e646198c321b421c0c381004e0e22238c4711e010a1e11482a1050d1f2617982f510891f1e06f8fb28f8717dc3e145a18b421db23e2c2f305ea264a3e1c52d06391f0623a822c8f7f2dc42128bf88f7b13a428e47bb833a3ff23dbc331070d1ec601386e48f5b3bbc41280cf10bd1ea61f883f9111d1e9e1c4838309ce0d0a3d1c1a103a51e862c8885c8f3f402c40e4797853a3ffa3cac5b70f1e08cc7a8831c8f23127c6a5478f896612dc25a82331aed1e2e293878980c60e522c2c78b0b0a1e223c6c98d051e25fa3c5c585053a0a6446a478991ca0a6c4e847879b6e27a42c789e28f0b22441f288988a7f151429f80408e53067439447838b1e10aa3bfcb0115d21efc628476d866a32923b4c14903a116c61178ffc8a2b03fc09b41db8c8a0b320cdc49f07ca1cf20ccc18d039a) (ReplayFast.packedGroup 6 0x15ee28b83ed0af518961fb8a6c842b085452a80c105aa024c4dc820305ea03e407b8a8b150628b42ab829319e111be0cb855703ce195c33f8626862304b46a38fe4842b030410a846f14ba0f9c1c780f714320c4414482af13ce189404989a68c4b089c30580f914cd182e2da84a105ee155c1ed86079a5a09ca188c0930621168e16d8fda8a2b0b6c70e85930c5d11be049846e899b0abc663446f92b6269c0cb81ff01ee286417b80f914ce193452e445785163fc21efc09305850c4610e80f702d202440798310842b024c10a434387ce396a10ac21501820b0e3048fd2842b085416143119a52005210ac0930621059e10a819d05de16c46ad81d302ce156c266431181820c4410e805102d20244079813b01d234a40a480bb0222063401a837b08150c4607b80c082d703640b542c381820c4404980f901ee024416a82c3125e25dc4a684a1025a1d6c35442c385aa122c07c838f00ea082429b824b0d261a7434c8d350c9e3a4c7d189cb05861284305846f1a96271c20a8555092e11dc2ff8cc907290c4604980c101ee25bc4e08a351e4201d429b8ec70c9219ec34d42b985323bea06dc0db01c200520b5c5930e7504be18e812e818305ac060860705720c4441080ff010e35ac53d8605121e15542dd89071b6a36b445a8e4906850c4615c8605062235ac53d83df0b6e115c28a8139095e0ccc20643df9e8603fc6b58a7b1e2a16ec2908343157614cc5b143439e2a148408083de8623021c31286051c3624646b58a7b00da16ec2db8457095e10341888515066604e2188c0ff02023d0c2f68f151b92023c25a85a306860c441efc2e707be1e52188c87106222d842128b468c4b021c4158b331ad6181429982e30aaa189436f81f91b2d0ae62f182b91212021c48780a914f618142d782e31c4e163c37d8ea30d5e0a24190830d05ca236a15cc5e305710c462a7808b16450ae60438605015235ac53d85550b5e0c44244853305723924312c54f01162aec5b14311923224542508d4b037e343a15ccd6b14f615542d78311104a0ae446643118a66163c2ed86fb0d5e184c68b8e8705120c4418681f9059e0b9472087ac8c0f19dc060816b061e04040498607120e2324474890f1c621ff2303ce31061e153c18780911ad618143cd8624861f0ba42498607061e12b2312c8710c0a38a470d82e50aa61b4c2a98871122a246431288e307ce10242c98ca28da720246614677818218c40b546258c4a2412318c0931ad629ec30285071be21704110872e8c4b245445f891911c60f9c43886308bc3105c3c143f5882e18920b2c2f50d0d03060b583f5018223cc39c80931192241c2ab82f504060244217890f091a1a1c46d82eb02ca23a4149871f0b1617842c780ef1212039c66b45e191d20a4c175890b163e040c2da8767018a1e4c4138477091e24220b2c2f50406123434388db05aa081c0ca81e70ca6195c668867f1ba233a477d89090b160a240b28e70818305ac1fa80c10bc2207421788fd03d223d22f0c0c102d60fd42458093118a10bc47a88fd071e0f9c2ab853305c6397c2f083230dea1bf469a86dd07b215cc28683450a261f822e3cd830cf2336c3328676898b149419040c182d60fd42e3842f0e6a167459986e30e82123c299848905ae3ab437e86991cb60c8c36987590202106418f8ed108ee03044138063072a0b3426284b505d61692369c2d71d5a1bd469a86730912111c2508d4b0aaa17fc2d78123102e1c3c36988188e83048c41246e38a66122416b8ead0dfa1a6412580670e021a0437d86610dea19cc2e9858f0dc61d6408081230232205c40d873b033a1454179829310320bfc175814f0f491c5e149871e8dc70e3c30546d18f1617fa305c4a11d89171e0b583f5012610bc30582d70a663ab437d86fd0e02184c36e86810b8e1b4433988c70a2e3f7428682fd0aaa17fc2d785ce8da305ac1fa84090b4e182c16b8ead0e021a0437e86990df61abc29984890122024c21785c70ce6092c46680670232163c68b88cf020203bc46187f900920bcc38f81f90175171e16b88cb04060bd477d85c705122b8446e80fd05d61b42305c093085e234c48a82d50aae0f9c30589050a2e331436b86e31a6a1a041098efb123a0a4c08088ee8c170f9c049842f11a6155c10182d506b610242d3860b1caa15dc289852f043a01543e78c170e2e17dc2a98c148c170f9c1c7855704061b5c3718cdb1a6a1a040f2812d07b23bec25082930c1514361fb85170ae50fd60b5874107ea1dc4458850d11e51dc639c83f505ae3ab437e86990a66122455d824b0b391d060b5809307ea1d0447988b1118a0f5404988c5169623d23a0c16b07ea1d0445a809311920bd43d589068e8305ac1fa80930e8222b433988b68e83024c16b8ead0dfa1a6429984890e82232c03a824a8e830b5c75686fd0c9614cc03a8ec68e73048c41043f587ea396447e8735824620aa2cec12310450fd62ce83f48d370a4c760459d8b3a396447e464d89420e3c1f3879c8b3b024c72c88bf11a6082417a89150aae1fec50286d68a1b176428643e389060e3c1f1877087eb396448743d5840607fc458430185da0c0210cc73507e9084e250838f07c60f520b5c219101a243432688291226167448f873911a2084c1c78b5311c205ac7f280670dfa1a643a0459d901a)) (q (ReplayFast.packedGroup 6 0x174c16c8075037a3a3c37a86ff0ce2185c11d4247844e0bdc80283d0847b16442e686e70dd21a946688fbc8473125438241bd8a7201d40de8e8e80cb088403241339b9212cc6924065843a04cc032895b0126024405a80b1015a008c52e81f914d6269c2ab845b07da292c29a86bf04721bf417b86dd143215d40d68513065e0f2c1c28ee31df908e653587ab14b908de19682371ae104ce10e8093026624fc4c482f5004628343d58a0082670a6410e8093004604cc4bd82d103f2273c17a8d830cf2336c18c8a98846f0e441e58fb1079104ce10e809303f208dc1458297026622f407b894c82670bec14b82d1026608f211bc023046e24bc17a8d490d0d08de168823905ea360c11b867a847319bc08f82391e4108f6803823981ee2342099c1970a6a174c09942378a6a065c11e4133847208dc099850a8473174c74e8239048d095624283f4848f3eb40db42158796356419a872083bb07cc37b40658442087403241cf9afa2bfa097c031067d039e6f88dcf0b5501960118f2b00ca182465b40a580920052034c21d0a9d019610e854f0047008c032872300460194040854720ba008c03288350102151c07381d109e607740d082ef168201a408280a5025e02347708fe10c8a03f41598169032202cc5f48c3b0ade3112097cecb0b521e8c2be85fe817b01f4787406580ca02f41d08022817b008c034810500ca03ac10e814705de02f482e8ef7039e0ea4074882704ce179c6cf40bd812208740a3853d0a8617942f483951b3e3cbc218812f063a011c1248f350bfd01fe58f85ac80cb008c4008093017a01fc4d38a5500d2008c50c810513ce033c113828d05de2974048838f07ce182c533881104aa03fc10a84970832039c23b87ef00c908564d38a5d0aae0acc4f380ed14c62dfc2c98df10f1e16a45c041d3904e11da05ec069020a008c052807f134e279c52a8a5d0aae1624067810114ce03f425084311a961a8c315810d007a0bbc10e814903a63b84767407f823e01a605e807f004602042a383bf0c0623ec82e80f700d1039e10e8022817b008c400821480ff02f403f80e70046151c040905d00d303cc218802301f20bbc2a380811682126441a85811ea2059c7658069016a3f820b3c55d10c1039e16a802305f220d42c582ef0a8e02045a08499122623444768f7f1df619fc33e86dd0c260c5c48184051bce0f3419783931fee03bc48d40bd80fe008c2a3808105f203dc0b388d105aa02f477d905d014902f601180f702ce234424c85470102244c33f86dd062e240c2028de7079a0cbc1c981ac80ff0be410a406980f219da020c2ab1895008e44480930082098c4ad8023020a08544d3806914320bdc0ff80f914ba299c18c84a10b6a195435b8e251a1e292c7b18a6280d303dc01140418126098c4ad8023134e07fc4f380f901ee29745338a191fae0bdc11383190b6a347c32a402384c623ec4ad8093134e024452e81ff032e155c01182ed0082286417b8db30ca6195466d86490a4a18ac30986d700d203bc7bf807114aa126403f80e714c60344243810d007a02f42978b2b0b1610ac2e884690ad6118c32d40bd934e29742ab85770af615d41f08a4b0a260cbc1a7838480e30b7c75a406985da269c4ad8a6702062c7c25080c50ece1aa47898a550722126423b404184c6008c52e8093134e256c020810114aa299c25086a88047024c4d38a5d0aae256c0cb81ff05be23ec4f380cf0046286417b828d044e36cc16286530caa118423585d50bae18b432f8669017a046c308824704e201c403484df0001008e4f38093134e29742ab895b03fe024447d8101035a299c14d84a10a76298c3548a5500fe0cdc14083cb0a8217ec29785eb00450a065338a5d080a02d452587151eb9008e04881ad00fe256c4d389e714ce23ec14d853b14c6125c07e80cf0d5607cc2fb82cd050234240118677016a2faa011cd270bca008c5c18b7b0b862e02011c02f0046063a355c5ff0a82191c62646a985be14dc03a812d1a6e3a4a29dc3210c5e1aac15d8a048a1707fc7554287844e0a1a073cfc31f4a0eb407342878b6a2014333866d0c1a1aec235844a8083126417682071e4a162423b810101fa10847e18acf0a76150402085ff0a160a1a34dc2211d01186e15b861a84c7024c131869b0d52098c4a6892f04060bd416a80f912ee25bc0488557027601142da86d3127e036c3718cee8da725dc2da828b0d8219a433e8efa8d53098c07b869b823e22f2073c4990b3e039c19b86ec84c7047c131469387da2d5a131c09304c518be1908e670b45098e17c821504120b541318f210d2603e4317469385f2085435480910276011479086d301b61b8c76086790cfa1a4c66d86a50c26272c4cc869b0b6a3d8c3a289ae8dc70a2408b46938cf219f466d86130d251b4e790820905f23f5c760867919b6199436983191396266473589888da72a5451a8e6b14011aa679082090c5f2344489846f11d9098e04884990412040407b81ad11a2244c17a83190cae19fc17f82890c5e0bb4114814d040e098c4258f2508711a6e7908693139627044cc8d11138d1a4e1048319152a28d41498ff70b16055a2c4cdf10b1119de1e583cd066e193e1c980148c9b166c3b643b1959e12642ac855b0272023420d8b2b0762110a317c29911c1150629d85410269) (ReplayFast.packedGroup 6 0x12042a28089024a049c07b80f902a6165442f887d10de154426288a48b2b0224092812701f2054c07b85450caa15062a88417093a165406c83b90bbe15022cac5450b2a16dc71d465582a6215c2ef88668b6f0fc442e459590ca1afc417442d851e3fda044c5b701f202242a8842d0b2a2a6c4b988a91521165624e842d012204ec02280f301ee024c04480eb0b2a10a42628949062a28822cac55101ee2a4c1338a3a885b024409d804501f203cc07b80930aa2022407580d90caa01e40758545084e165471b83b90df6118c357873d085a0f8419180bb07961de40e0813304661ab42fe4427947e25e42138a968cab024c07580d9012204ec02280f9059603cc2a880f70a8a105c1dc85530852177c51b8a270b260d1c6454267893a099a262c28f0dd5022604980eb01f21544262892b139227144de849d07e20222262c4c5139a26fc2ca849f0c5f0fc469944c581b2127420b83b913860fc425284c50d91179e2ff830b9be20c2a2dbc09301d6151409380f701f216dc2f3849d0ea5179e30585e714b2099c50a460b942e296c17b855707e20f4432c831912b1179e2ef83210d5e1b2c3858a128bbf089c147862e8b6f26344d189a50f1a15ee113862e8a8b15142bd85a9202516ae09083f111e916a611a8587812603aa2bdc23501d6150e12f804b055e150a2a2c2350a89152e092883a8a8b2d4c0754543812a0c4a2a0c12510e914fe20e87c68a7b10146b8453b9e3a152a29cc365190905360a68f7a8a17307428585630ace329a285ccb10ada32a226fc5af1d45132e20c8d3c88d3011400a4451832e07fc3ae905488970484485441f80ba00521cec08103a10036029800c869f0144739431588fe41541fe8e3a8627036c08b40eb86260d3c048813b024e03ac1ce897f01f2261c07b897d0b6a260c24f8fd307e2180c4c5847f094a1b1c36486cb0d4a3e7c66886131a1e389418a89851302162c0718746873b1f941ce43d587e226821cec09101b603e44d280f7131a16d424e89a10902128c16183f1094a1b1c3528eaf0896268c20a859f092e10fa1a7c12701d60c4c1a7812510850d3e1ce8d391d6e03e43b582ad01ee312c1a7812510590d3e240849d024a214c42285b50d7e0d3c37f884d0d7a40ac25283fd10910e760928846862703ac0938313073a0484460439d8fca0e721dfce7f0b9d0e7609088c486271f5c075c12701d60efc18983d51fa6180c69c80f7073a107c4fd89db114e250220fc3f1093e11fc45484cb126d0e761ce89391406107c4f943d581ee03e41ea431983fe0c62189c3bf062603dc07c80eb024e0f5469c80f901e6024409d80450852001c07b848108a2280c50589db13e2155c1f8846888a311442ab83f1115224f4499893508d316d455a83cc885301e4202881287ab27944e889e1093a16d42ab83f109021ee21dfc31301d60f54214812b08d20efc30189ec88d304ac23f812111ba0a3446d8cd9099510a618983d501d6001c214821f05ce12fc09088dd11c60a341f8905b11be3a0423444bf8102087c048810101de05a47f080470292151405d818d080a1c6a234c49500fe3cbc200839102ce118625f8fce885303ac1ea8007024210a446e4451927227ac0ff90550a6a0ff428b8d0a8853238c45488ae8803125481b8f2e87ab03ac093812111ad0c4e075812707aa0c4c0928d3910ad0c4e1ea80eb024e049442b882f0aa20c4c43243eb8b0e08ca1eac0eb033d0c4e454885c847717b402c419f82422282075c0eb0476067a165c2a31a0e17fa11dc2af012204ec06d8045022d086678981f3199217fa0cfc19f1efa067c093821901d5071e6b980e505d6071a10cc2eb0432039407c84a3062608ec0e3c2af038e0b2a11dc2eb0c120c4a10cc0f90eb2127407b812510ce21ec43e85b507e211ec36386a51d5d067e07580f9033e3adc3b5863303f2154407b8f43012e018c10c84a32056104420080e5093a07e424084a50d8e1a94092823b0b6a112c20a8477092a153c6718b4f02322e5210cc481093a049411d85b5085212941f88899069e227a0cfc0eb024e1f3407c80f70eb2120424e81251066219c43d82f707e212943638cdb063103ae093819f0fca03aa103c5570f7103ae103821905d6128c090828d11ea23e4189855707e2182424084a501d61b1c47285b51f3d0d3e6988dd084331f9410c42078fca0d3c090828d012223d445888f909020f54354855707e20fac47984a505da114436382071f3e07cc7af434f82421f9408088f51162239424f83d505ee155c1f8834e88a312641768b1f1e5e3c943b3442783fe155c1f8849f05ee0d3e18c83d10cb10866251812b084e18241a7419fa0260864041819e843308640928121105620544548822847721d4418823b10d910a636386c90d4a3344757883b0d7e2292189c5fd0bf63ba428381a106250fae47e823b11610f8e19283e3023210a21e8c6bd0d4e333c25241c78b3e3f0c0e38f6e879b127c1f584a485030a4c14043c9866e03ba1dfc12111c50e866f8878b1f010d3e04085fb0bfa141c2db853f20b90cbe02380ba865b0f942524297880a10c403c8764851b12742ef42818b6a1e4a13dc0f90eb1099e1f885570b6a1ee2131c0211b5108ee2ab845083bb09ec13f8303059a07cc2ff41ab8bfa07742fd41a9835206ac59641bd891a))))) (q (q (q (ReplayFast.packedGroup 6 0x34d4292832104b600d40938207025a296201ac0dd0069096e24e8481094a1b242928321046a096a01ac05306621c9c3db817d0069096e0b38053024e081c4d089a30f1a26341d885130f6d059e04980891a72096c04484a30586059c04880f30276102c0748045077f087405d43b98fde17d21d8c5b5077e02fa0b2c20302c90dc62418624869f1284349433f890a178205fc47d017d0ce6168845682ef0b440bb432d8256112a18ac2af069d0ae616882b885473364060427189de0302133c0eb1311096e11a80ea818f031c1f542078902049c12d8093133e03e407b8a53149e20f450885b5093a081a12dc4a30b520f7c0b3c0890a8e02041778b41106a059c048813b01ba0cdc0228eda82cf37cc76580f901ee059a125c34706e1091e20d85a48363091c59881b1164d091e5e09071183508e661a8c49084a2de2119c3a9022d06661588e6c82ef0bcc80c40f5893e1c2a05fc49f0659022604480bf03321544251840f04b604942a78ce3192902260448199017e096c251840f04461f346054089847202240bb80f50662097a07ac0f90112066424b8177046617fc1658247004e04dc19f80f51e39091e05f81990946103c12d85ff01ee3c7468d901d204508ce3c58477083a106c09b8339027105de04480bf0332128c207825b092e022c04a80dd088210f42cd8597083a04e409b804b0bfe17f42a280890882413408b803502ee2afa0ccc19901e603dc2a880f9011202fc2a284a3059608cc23a824704be36a47fa81330bfe332429d4247883611d4071833708823f2c69f8f57048e3e5a116cf431fe9066607c81988347182460b4199834608b42a2819905e202fc1418f70834708b42a2819905e2022407b82831e3a0b346d381a301ba1dcc09d424780422cba11cc54505e2128c30481aa845b0664116423181ee3f32116cd870bf5066605f8231054602242a284a301ee0a0c7db8f1d045a125479b80970366141c0cc85fc845b03cc251825f01c60cdc119844108ea106c04681391dc217f42f28ff5045a00843db84108463022405f8545094608c2119c49508ee0e4c11c42318bf617fc07b80f30462025c6f88233033108c62fd85ff092a097c2ad855901c60cdc04683b11e1a110c2f584110f8106de2da874483330e4c7a1806119be3fd206acc3f035e2f9a05fc0bf012603dc07c80d5132e28cc4a5849f1152049c3548a3f142e001c51540d5817e024c07580f701f2089c06a828f03320bdc0db8551084e0b6c2e98ebd0dea34d4332867104e2065c0f089670f2225b20dbc1b7024e19545294199812603e405f80d5090224b44db89bf00ea14dc093824b134a1a642a886fd0975035604980eb011202fc048813b008a037407c80f301ee01e419b8035027a0a3c06a81990aa20b6c21385910e9e3af20dbc12712b106660cc849f024e296a0ccc1270c15035605f80910276011407c80f3012624b44df849f024e26942a88429139a0c544d640bf8112024c0db849d01d603dc05f80d5048e15440cc84810462099c295894e84cf12742958465145d091e12381271285091e09384651421035605f8093036e127407580f7090224844c9899107ca14ac09380d50aa2263205fc09301d602fc1dc85510902091c26282668773091c09383c4817f024c0db80eb017e154426280d51261066604880dd05621c9a06ac481093a26ec4e183f90a6e01d406a40bf817e049c49140bf89021274093883d017e06620dbc49d012204ec022809301d603cc2518079036e176423f82c3044202ec1f0852a836f06dc07b81270772250c2a8894e8773022407b80f30126024406e813b008a0cdc03c8035036e0ee4093848101f20b2c1e685510852088451b8a270aae07fc1a38ad51af6301a1e6c49d142607fc1f88557094a0f4436386e11a6a15dc349852f052e283a1dcc99b000e049c4c641b7812603ac262809301d6049c24081b707720f142a8826784ce25c21e2c2f7044e12744aa828f0b6a155c1f8827307a219b21dcc931000e248a0dbc09301d606dc123c2f7044e127414785b5048e09cc2358d2e836f120404480f7012603cc0758091027603742a28045066e01e401a8127027a06dc2a88429138626c414785b5079a39fc3a241b781d60b6c2408227093a1e344d085b507aa129436386c90d9619947cf86490c2609cc2e782bd0abe159c0db41bd87ca14aa0ccc99f134201d40cc419b8b2610b2044c19b037a152c044808b0946049409388910f0a21f403a8551081e153c6718b4e837b03e407b819b01121204092812702a6150424e88790b2a21ea0cdc0890902024c07b80f901d6066c09383b9078a28e44b98a61138a0bdc2a88197037a2a6a1e2c0eb077203dc24e85150aa219dc24e83c5098a28c21e2c3e5078919de24e8a93147627241f2822705ee0a3c2da85b7894a32ec139451592ae268c3548a58877303dc5288a87145215442628a888337024c07580f901ee02242408127077216dc33b85510a2a3a440cd896c8a2b25e451f8075044e0a3c28a467792b2269432aca5b093e1aa22dbc0f714a628ac2a88227151a0a3c73243b9812603ac06c80f7093a105c1dc85b70b2a19542a885df146d19562ef8a128b6f03ac06c8417077203dc2db85510bbe28ba2dbc0eb0bbe28422cac3e5071e12943638d350d4a0f6c7b08eae8113) (q (ReplayFast.packedGroup 6 0x147412884b50fda3c4a115ca651aca357c0688b98838f00440918a188067004469c80f905d6051c04c80330c12071c2f28f931b35071e0e382eb028e0abc41a815704c23ccc6ca813b03aa018c2f4822a8087128420b83470891006e00d83610086187c359834d094213541938483082e0e3c6fe8d4a84b7024c00880230585095e04989b282d703dc049821901e605aa01ac011006a008c1ef4035806a069c07b8093043203cc0b58e5905e105ae1668c4f0bcd048606e8149024100d612483df051a09c4168824901ee024c12d8979147e27343138a97059603cc04884310cf6095c074865f14fe05ac01a8a9a84b70924138828d012603dc39682990b22123467586870df607e4101866104b6265c19c873b091e169c0b48051027a03243b18120851b09241ef828d04e2092407b809302d20b2c07980910862011415c848f0b4e03743b18407016a045c0908d4f029205f456b896285730c7415c89c90bbe266a18ec6790cf619942928e6b064228ea18bced504e50a3612483df04e2164414c8ceb0dea1bec38086650d5e184c340832105723dac07b80931cd6265408a898e84e309241388a0b05aa03dc04989db08a6262c50185b50526189c10185570ca109c6138848d01ee024c4eb872d130e27fc07984310526080c339871f13ee162c26e876e84e309241ef824901ee024c138840708120d4c1468553062e163c1408c8b13aa0d1c4e9431793fa261433989f4851b1024203809301ee05a405a80f3012210c405980dd022e04840be8d4f02922b5c49a4121831a048413fcee11b7d09c607b85a701e610c4022827112760a04499427181d20efa12dc9c5139a3d9c4cb4257862e3cb415c425580a22bd2124c0111cb2008a11bc7f70b161b0c12b8cac846300444ad8a6b14aa1b3c4d341cf839e08c4649836b18d108c61b7902e82b300440ac4207983e028c58941db8b922fa20e0c20310a506f60088032833f0044395419b94ae299452f8a4d068e0c94629416592ba14dc52b412b8ba60952093c609017d04966c5833e8243110468c818c81d714d42998952817f004401988808153004452e40a58b161002008c545002202a40758093024e049442b408d90ea1f4443540899e3e0bac0a3816304923e4a008c121024e02a411a8089017e00440de82710202161409588e50b5623d4113849f040e023447b4089824e02a480980f90eb21274079801101120bbc07b8235202e089c2da828f014a125c3d78165106a16043dd81da82cb405c809808905de059404a87bb0b02031c1dc41658902049443c884707f20bdc2db40f58b6a343c377819a814b04942ef887c811b10647d2864d07220e4c18e83c90bfe0f0423985090119020e09688468023048407a808308fe02a480980a5012609c41d8810102ca08d42c29013014a09c4095847f11ea23942c880111cae23c40648fb50659020e05480bf033e020c07a8759015202fc07b8127098a405a07ac0f5024e02a405f81251105067e04480f5033e0704049808901523af4380868105720ec20e0c19f0126022407a80a91162231445488f4833f0224054901281eb096c054c0a9012603d404180a905ce070207ac0890a8a067c05480f505ce020c0e0cd611aea34e468440f58242049404480a9099e224c75e86ff0d7a120407a88228357085c1528e9b1d0106960b081a4815303ac054860305d208d426080070bf604ac2838c4b1d7606ac13f8283010635347fe81c1207d02a6090823701d60f44054812b014a12fc48e828d1222164431740a9824a0f4407582371056020c05482e7098a3f9c40d41db81e63d042f682cd03b61d3411843d19a7208da16cc5250dd2172a11bc08909020b6411b88ad20aa1bfc35e80f5119508de04482d905c603ac1e8812b014a0f5445d88b701fe127c1f880790022416c45988b9080a08da1eac0a50ba641540cb88a907a90f4616c8089113622a4044876085b303ac04488bf11a6224c16c819703fe029448e89150202127c1f8855707a223ba1eac6f51c42244408088ea83fb07f475543d1844e0bdc32d846d05890f363c58476878b2c04067880e865b048458042a3837e0f72052c587024e0a8c05f832d11ea029426288ea814b0244151847f093a04ac05f80fd0a560ff405288fe865b0cb415140a5814a10a2196c47f093a0fc429542a3837a02fc240812b04b6024c46989150aae0fc407a86c71a6a3e7c1a785b5120a23bc02a80fd085106f605f812b000e024c1d88499093a049c47a85ab0902155c07a86c70d9234d429283db069e0c841c6884f11ee367c03c853c825704ac11081bc84b7049c47e41bd81260f12095c09301d602fc0958121078a0a3475d825b037a24741968311122106f675d80bf090204ac090828d054606f4295890e837b02fc09082a302560a342408ebb04b606f4173830905121fd4295891511de04b411382f70b6a181a0dec12b02420a340de80750d52114448a425b9d7602fc240812b02420a34151825a878b02fc3d94271824e23e20dec12b02420a3413888b5116e06f445f43b1824e231212dc1210a56234a05fc093017d059e1f080ba817f03ac0448d3902ce02fa103c47b0c32168a05fc0f9024e081c4d28a5b10fe02fa0b3c089043a1274223816700a6120404480f7012204ec165807d01760f8425286c70d92) (ReplayFast.packedGroup 6 0xa2429d834713421f1401a866f029e24a229dc9a5132e00d4179814f0cde24b2295c9c5068e26f228ac7d51b9217fc6648f1d0a9101be04980f907ee092428a8533064a03dc7e986050a4a26944d0858f082e0e3c03745258a66120c3e886fd0d32396c4c98281137d14564e68f591385136670a861b0dcd1356055823285f70df408b429d9a163b92005c1f9042e086c110800b094a06f4183829d094612741708535094a01ac246811d0d7e127c37e86ff0dba185c3aa811b0e7e050214ec00b0442085c25282298c0606f2005c087042e086c110800b053a1ddc11489bb0a9e022c65f429d8016086c10b80871261002e10b821b00160884302882d125207a4821892680171814110821b042e178c2ec8f43001617b4825829d2086153a14ec53516c604645d3425389663eaa118c5350a66249a114c85300d624c2050c4ef0a9e02642078da50142026c5a741fd8b1e0cba050cabd01422c0a0e3c227019e3fa20acc4d5053a0fe414c83d5045203c401183a705f6084c30480931e223bf424f84bd1b1e1eac26040f19b0a03dc14484d509b2071c019c47f006603cc129823108a207f423f803302d203c41118da081e311fc019831d01f2100403584510b6a36a4054847f02b208bc09382230aae0bb424c8b3901e22cd2129c0e1021e097c7a0816904a637d20fec47f01e600cc0fe813701c211fc079803303fa08c62dc813683fb11fc1f5808b063a01ac16f822f0462056410c82f705da0b3411182250a6e2a8c0fe41c78526071c25d429d820a135414e829b0782149428a80230c1217ec2de80231dfa0024114810b0126363c07e8dc9063a10c429a8047163914960828d688a2b0a7423f42c785d60b343b3877b00fa0b1a284c07d17f513ee3d487cf0ad215c465e414f85d602f40a78e0b17f50b1e1638f8689f30b5c73140b981720e6a21cd0351f8610e2037c48300dd01962d78a7a8023004403240238022008a060c011018113be0088f2a89b300447eb44d580223dfa267c0111e4113160088a3c8983004445e44bb802221ca252c01110a1128e008892e893f0044468449d8022273a240c011151d11fe008888088fb0044541447b80222252239c011133111ae00889d888cb0044516445780222892228c0111431112e0088a408893004445144438022245a216c01114c5109e0088a9c884b004453e44018022299a1fec011153d0fe600888fa87e3004453543eb802229521f2c01114950f8e008893e87bb00444fc43db8022218a1eac01111c10f460088a06879b004450443c18022279a1dfc01114190ee6008891a8763004447643a78022247a1c8c01112050cfe008883e867300444a6432f802225ea196c01112dd0c9e0088968863b00444ad431b802225d2168c01115310b0e0088a348573004444e428d802220a2130c0111155092e00889c0845f00444d342138022244a0e5c011140107260088a80834b004453b417d8022222a0b0c01113dd050600889ae826b00444b0404f9c663c7468d8c848053092c0e8401780523fbc10880170fda08ac0e8817d0349005e0148fef0422084c1738161002e072407b81cb02820634027813480d31bc403441cb8126131a0e4cfef042205841ad8ddf081a02cc0c68d4f15ad005e00b8141829204d604a81ac802f00a47f7821104260b9c16781a703a2377426984ed012600440b0818b055203040c6855503b2025408081ad0596005c02784c70636050431e865d026a047408f888310f2083c36f4135823e04741fb887880d31eb45d54029812600440d38fef045e0b9c17581cb039208440b08271031a062401482a9023e0302014c1271b2a00a401682a904e21e2c0b0826104d6156409c813500d2123c7e34069878a1e1c2a9806916de2e945658b691752136427d84fc84c300446ca8029005a0aa406082710a36377c2068261051a033c56084c6851b278442b81e913bd09c602e80ab1fbd09864f487251499094608f8008845f08447f78161033a08bc02e8fed1b2a3f7c148814904973774271818c842706747fc8cf2833708741974165889216bc20a83cd0bfd05467aa811a80270d4c63b4009802229ac73d8a5702a22994241800914d2105c0098a5f012626a452685570426066c3504151802229ac73d8a57012626a40048a690026293452f83470b4e155c10986a31a6a1a4436b8715015e092c286839f169101a607687870aa62e32004c01114d639ec52b801300d2002407c88fc80d3004c03485bb011f1c546f040698022004c5268a6b0b4e145c73d8a57091e297c1c783e10832122c034895d180a05942a78075074e1a7431a811b0192335c21e8ce109e213e45ae40698126297c4d485570022004c5268a6b0b4e145c20c848f1cf6204405a8477207602443c585ff03a203bc65481511a35004e0088a6b0812169c0088a6b0c42004412888fd14ca0344535840914ae004c52f83e71725004e008825114ae29ac204808f1baa0124014801300d202ea128c01114d6102412880f914d203dc50d848f14ca014c52f8ec90942024409d80f5006213344f4424b87da092a128c0110ec629aa115c4e31bb9066e34a852507c500265268517072e08ac0048a690e2a066a004ca4d14ca0c9428b8397045631a41fb8c5b020a03445c580ed001204040498169016a00a40238ee10f7a))) (q (ReplayFast.packedGroup 6 0x1b6436d8cdb0cca197c31583191aaa071c086832f0b5e04f401e82e70bfe3cd43f841eb80460fc406d81ea84a70b0415b854d03cd08c612986f2843f0fc4101849c84030fc40f5c11f074d078e10181bf823e127a0d2c1ff041208ba0cdc02d13b9036e06d8121812203cc234825b02420ab4189412181e60244234813b012603dc0b480110242045c017818882430ac412d40db81ce036c090416b9f222b6a06dc09101e611a407c803501b63a220a7cadb18060d9c60c41219cf6039c0908249001203ac2a78141029e325405a80e7049204840488093027603dc0b48da105e205aa090c121080e0952090c12101e603a40488093027603e47e981a5094e066a0d2c0f3034a0e842ff41a599923aa4707414f87da0fdc52741218b4e03dc049824902d202d4048813b016602bc0a781208283050473d814101ce069472c8a4d009e29142ab80910126290c1f3838f100e25440df86f51a6a3f642508a49020203fc077816903c603a40cd41e3829202d405780f51109069612481a5023e050402782f50406039c10081e30c462414358890083c705040f1840704020b5404981a502d2047c02782f50406024407380f901e611a401a821f0aae08c451381eb12c62acc313423185ea080c12b84850462163c38b8a2284af0bd43d58af512bd08c617a82810f560c544a241e38402069408f80c101f2078c10fca1f14f229d41408a7283c7050408f80c101f2039c01a809102760384079846904020b54027821f040612a408b84790512360c33c867b1a6a33440f186731eea163c537421f823e03040488093027606940b480b51b4108060a0811f0122039c10080c101f203cc2348ce70069080673d8140834b047c0a0804f05ea03dc47f8905034a1eac45941eb8282024c0b480e7040224120f1ca7914fe2b1453841cd8942352a0d2c14101fa03a404881ad01ee047c0608407033505060d280930281069601181eb0392078c0e681a483c7008c0e482e303d6115c17b85d307ca080c10f8135032e19bc35f86f519b619c413681e2843f0f9401181eb03b205a408f8391040303e418a803483d709ac0e4820102c2164416e8ceb0dea1bec66d862b0cc2184c08081a5084a155c25080f707220a6c067823d049a04347dc85d10b66135c16082bb063213f40f5420181ee0e4408f87e507c9073622b82f70f5604d4173821f06120a240e687e502c1073624682270d063ee437a80cf0cca0e4407c82730b6a10920dfca4d20ae290a073c1bf0a2e1f9418780930c0a35ac70d8fd301ce03b430e839909862eaa0dfc7e501220c3c049863101f203bc02386051ad629ec78887df1c36039c2838359096a03b430e833b0a3a2b5c26183991745032e10f876880df14dc0ff8075185202b45af404f80de181470d806f061e032c3ef8ef90a9e024c0278231196d05966b58dc714f5032e302806e809f01bc187804f01262724469848701a21814049806f061e270c3ef8ef9137624c41f3838f05be01d429b8e1680df032c0378093037e047c4d189a1134a123c08a899d07da0d1c73d84a1133e0e3c1eb86a30d6e059422741bf809e06de73d80c081eb3b8428e821d0fd9032e037804f0196047c04880931cb201bc4d1848f0b4e10642048407016a11dc38a903b1ac60e5422c850b096a346a065c09301821c4c466406f80de013c73d80788087010c0df834e80f3047c060406f812601bc4d08101134a128403c847909261244004899f0ba60e3c17183f480f301bc07e81010846024c4d08589084211dc73d878b0bfa180403c800880df01bc004809301961f7c4cf8533084617f478884b50a4212bc204899d06760732065c06f0012024c4d080798126163c24284231cf6267c29983e70bb61ccc37d86fd08121abc34c820080df01bc17686010126124c02788c50fbe17cc2f884ad133e2684297858b08120e3c4ce832506e2236434b406f812626344bf806f1cb20022037c04f0126032c462404f812603e404880f3027611a40378fd30c0a013c20485a71d92268c01884cd0069013e049804f00de3f4c30280f3012211a409d824901f203dc4c789b11356267414985a7006a33dc20380b5015e053c337892480df01bc02780f3012211a4049813b049203e407b80791362266c4e184091d92128407a8031099a262a03cc0931fa61814211806f009e092407b82570c4201e40db4257933a0a044c7407980f2095c4d040798a6612142e9841700f21bd471a42578502264a03cc4a1071e19d2037c04f01e60244234824901f203dc04989bf139a26b420486210b4e367476489b7138a269419183e70a49013e079809108d2092407c80f7012601bc02782570922101c03c8e9f0b4e02ec29581f9054626944cb89cd05e61ad2151c3471342264c14089c284af024c12b8347136d013e03780f90126013c3ef8e1b0bfa095c4db89b50aaa0fb425082a30085013e037824901f21814027809306b639ec4db435b81ee024c73d81b7932226ec4cf82811369013e037835b01f20b2c07b80930b4e101c12b8991136e145c2da804f176501be079809108d2092407c80f701260fdc0378515133627344e189c909420d1c1c780dd07ae045c35182890c2606da28ac06f072e03cc0488469012604ec12480f9059603dc2998fd30c0a1454643852b0b4e037405a80af022e) (q (ReplayFast.packedGroup 6 0x10e42da81b5078100360088043015202940088093008608bc006831d009204042f78450814b010c00880a9080212841658093045e003418e86a907d602440088093008608bc2ab8049001a0c7429a81a508b61afc3d583e107da1bf417b83e50dba11442ba81ad0a26011c3f940438092029417a8043023e04843d5821280870034008802307be010a052c093001a128c02480a5023e19bc24f80f7052611ca052c093099e03dc0df4043823e1302006c00d0022008c02183df0181010e08f80430022008c77e800d00461f540498dc8808700440218067001a0fac024848900220adc0544043a0ba0044049822f04b60fe4021806f8aae02a2021c04900220f0416e821d03a204f400683eb008611440e386610df6415a021c049002200341f58fe50dea34d4008810101520734200400d8022008c77e821d0102010c00880930122012400683f900461f2c10e85270a5214841638fe1078200540778d9f080212540694043843a0204006809300920b5c0f18091091a047c24f82130aae02bc1f0840519aa050438a852f01960ee402183470886301c052806e81973f8407740af81260874040800d023e084c0f18011004602ec02a814107da068a037c0931be2020410e8dc900de08540a0835507c202cc12a81ea814b008c0088093097a1f2a039c2a11ced003600680da80df020420282148093024c01180110c1217f42fd850707be0564024821f17e601bc2ae8dc90c8e0684127406f8022008c1ef81590c12087c1f8849d05ea17f42aa832f156607ea024c01100460fc40fc821d065e0b4c024844b0c120f7c0ac80930b8e1272024c02301ee0044100401b891a01d415b40118046024c099801102d20a1407b85890d360a942ff87e504420b9c6e78b250b4a006c02483e30982164414d8c48809314d40ff8cb517d61714615401b8022024c0b482850bfe2c9434d82e701fa0404099802305a202bc1fe832f052e128435484808023008c00d8049002201bc19780af00aa01ca037c01b009200443f2813301260b8c03782e71a7207b425f8d09051201fc166819501960f3423585b51c2a3a8c05283d081970b8c2e98ceb0b221bd437d8e210c56184c1d88f6b019e04340a0803d00e7101457a406f8fca0ce41f1822719d6164437d8661051e18447dc84c101920662024c221012206b4152804700921f8c594401b8fca032c2ff82830b5e0884099802300de006c277854f025a155c0398c291b4e202c27d84f301660632096c1dd0659006e09980cb0bfe16bc3f2828300de0b8c2e9822105ce1a6c1668195025a415c37a801b058638840e5401b8aae006a096c48d05c6174c18986f505c1006e2e980990a66415c1f3838f0dea092c22e8d350a260f641af814100aa06340e28b1900362f82037c7e500460b4424083bf0aae0b6c03782e71a721a6c16680c10896065417b82271aaa199c335860d0c2a119c096406f804612042a7806f065d032e11087e50266024c01185551b9e37c46ee85a5019601cc168832f09020044354810109420ff2039c02309de3b9437e864b02ce01c4039832c82cf0c9c1ee81ff0b2230aa039c38f07ce123404c8ee5100e0adc12586f507c601cc28b8d350b220c4409a83d917c6128402a834d1635032e17380230126373c6ee80cb03da34e468482cd032a030434d87e50266059c168844b07fa0efc17b84a105b60a1a0b3c2e30ba6024c17380231b9e377406581ed1a7234247a8855d1dc21e2c34d8f2f0936108c166819508f2354c0608ef90bee069c3f28df10b4a1554110813305c21bd437d86fd1a6a198434c86dd062614cc2868cb5028201540c683150386059a18ac53305c6092c2e18315174a033c0e54315825a396c2508329079a3a64262431388ca38841ee42e1a0ae1a0c1ee424b89923b92024c005009210a20f6c21d1a1904ce0f685130126008c24e87e504ce04cc07b869b093e0b9c2ee84a283db024c0058023093a02443f282670b2204cc07b8589035a0a9424f80470326033c14d8d89005e2e02099c0930022128c00582e706120a242398023093a089c7dc80cf19f6127a008c0930046004424e84730d7e092c37d82270cc216441478fb90c2203240cc849e80231f9417080af00460b4422582f70632194c3248071090210142ab81ff034e024c0b4809900220efc1139005154a2aac557813300aa0a5c55680bb1542031429881ed06ea2aa2170c7e503ba155c008853505c207fc22d83e107da050435f86fd0c9601546e18e9284971f9404981dd08d617bc13341dd84960774161424b85c6174c049824b2022065c71087e5039507760ee8093049507760d381ff044203dc1098ccd0e5e072c0ee829b17d1014e029840901750c3e1b18b0c85e30dbc29c42a385461dfc5748802856f14cc38c905685471dfc151836b06ba2be2151caef06ca3152136c147201e1c2212bc493103d09561bb8ee11b7e05aa0d2c1a5063a080c25141eb829e02cc60540d381a610b2057c1eb0282008c16883ed0126040438a849d07fa155c28b8347008632246428c77084e3b846938ce11db2102c05787e883d7050401182d107da036c1d3844b03d6024c38a849d0aae145c14a82210fca0efc06782551f0615cc0ff852f065e032c1fe807f13c5032e04880ef1022032a12ac0cf05b6127417b82d10dae) (ReplayFast.packedGroup 6 0x2b3458781af02462552074c2331571029e04c81f90eb21dac800408b8132022c053809f169a028c04f80990116025412f8005081a0df455c40bd875e0e52022c11f01820564022825b0b4e40ac2064045823e030407b812305f201144358891050209ea022c11f01820564153821d01e610c407480bd008a014c80d425b822a036a0acc15905f20aac01e811f04b60302155c2f90bb2067a0acc2f9090209240ac803c854f0a9c0918836854f047c060832701ee03e406d8249128e259c08a896b05022592151c0d1024905c60b8817301f904960928e26853f075c64942979cb200f2146c58b0b26163c42b81ed03f50a1e3868d6684e31ca42fe42699916326410d8c6e824f075c65540eb81d60022019c033024d031e1b680c6807f00fc063426387da031a130c3ff018d095e1b580c684ab0da4063424f86ce031a126c365018d092e1b180c684870d84063421f86be031a10dc35d018d08561a580c684230d2406342018a2234ea022c0450a1100d617c8034815702ac13141ff843a0e720fdc009110507c622a82a68067008c01940e781ce00320f6c2570391013e027800c838f0c040e4416b838e40d20a7c0c702d6357c0a7417784e2100c05b40a19742031a037c06f0132022c0bb8057014101be04c8177018e01bc04c808b0a9e13bc20983ff169d02be27d87cf015e1f3c2b2856b185107ae08b8ac70181078e063851d04d22b5a0eec1071621075e28b80c6839f073c1c580c6839b0fdc06341c9804605da0e3c0a5092605da0e2c347018d070e30183be837f033c068893a83773c5c58f8084802b367c00a41b5963e01620d5c7970f3d03f61c480fd018d068e1c282a3018d05f656b80c682ef00f401982291ad100ce07b8177007a0abc091803282ef08a401e4151864a031a0a0c44f08c6113206cc6490c5a0542063c0c702ee0f9406c870714850366063817701b205f40a08a4c82fb05dc0638e5907c9058677383b2828307a452240c7818e05841c8811d028205f20b0c1410c0a068a09ac6052029031e07c8135018e18c40d14135818e04d40de817c826b3864063c6030356181406340bd843a02f2063c2e301f203dc06381350282109429a86bf007a1bd437e806b041619943258e930376002c15e82c10c661df40b041359a7204d20d5c6050391069620c903a81ff3e9407f84cb0c9d068e3838e4282ef050417c84c7028205dc07b80c701f20be43ac81230346223414088870b4e3b0c70d41a381ee031c30083011c3621642ef888682ef0504091817c81b3050443b404980920f5406c84428093033c024410d852a163c26c85cc818f050406340ed8922101c74f40c788ae1c1c67a8a0f10d204744738d3919ea283c22b8869010e289c50e853307f601b42a7808b081a2d3a05fc2b1060634240f840418562069c29a820b17dd00f600780bf001e361401e800f097603e40a985b501e611fc17980f1008217fc2fd8dbb0c12031c33c867d0cca184c735827307b6089417682cd03e63fdc7b28644818f11fc25d82f305aa0bfc3138ec103f2129419f8d2904bd010625d80f902a616d4079847f05e603c46648f1d00820984304866f0bfa0cfc28381d70b8215f41218f4907b5010625d80f902a616d4079847f05e6010433c867d0cca184c735827307b6089417682cd00c23fdc819813a808311fc25d82f305aa189c76084a5067e1eec0b18749189d00f601e84bb001e11fc6c280f9055e054c6a980f307b6177c73584490cce19a4668867d008217ec2fe85070b8235342c1843f08f2125c341826080830abc1ed84bb08fe33ac0bb826104060824252833f012a031c3dd403d801e0aa46c2400f801e0104130800f16a6003c155800f05ca00f47b984ba807b003c1728309094a0bdc10d833f0f560ae2007c00f051a0f6c16d80cf053603b4130848d19d616447dc86f50df6395c16082bb19b618ac330861309760934061813d094a3a8c2e8810d0b5e144c01e82a50bfe064c2aa81f903cd03b6007828d07b6033c003860307de11ec07682b9081e0f9c5cb400f801e3454130400f81ee12ec07c815303420f6c172863300160bdc69c81d905c6174c19f8219032e003c35f41a18b6a0276147809c8333123415b416785b60b541e0406f813201ba0acc12307d501be036806f064d030e04981d90186002c07b81ab037a0a7c2fd8261051a0f6c2d7829b0139030e04980bf81ee3612044c04301ee0034008831d02b202fc06182ef0f76067404a8089018f0bbc0ce8581018e20d43f782110521030e008831d02b2030c3dd4159801a049a099c58f1d4504b61c783e90745048607c8d6881fb4074178830f15ed034e0c985050311032e26a805280eb01d41f140af984a158461340a58926008a03ac535077d01be035807508f501a62a980ed00d1012606883d080230044021c00d1b090046006847f0416069c05f80f901ee1d6422880111faa17dc2da8c208023003407c8759002208bc054847f07e60b2c04a80f3026e03dc22880bf0bfe010c1e0860901e2332478e85df085a03740248add00de0f942088d1b203901be19887b70a321102024c00d05f611fc05483f307ca104468d845e808700341578032802301bc07b845105ee065c0ec800d08fe03e43ac806b05be082c0f386530c9201c43668e9307d60fc429784991e6e)))) (q (q (ReplayFast.packedGroup 6 0x13a404280090966146c27184e7004607fc03b84b506aa4114038407787c20f2c1aa80ab035901c62b7856103c5008e01180ed010a146c13181cd09ce138c527807907c201440a081ad0ad2377c0388b18804703b404280090046146c0e684e70a6a15bc2b081610fda01f403b8009096a12cc077904506a6078a0a0c00900a205020b0c2a712a503b628d8263039a1ae423e40858a36098c0e68261111e146c130803d07c21244254803c8047146c131826109ca0214011803d207a227a011c51b039a03b40b080230901058607680850a36098c0e684e5207a2a12076c0850a36098c0768160810b146c1318261010a00f40b0c02305a1021628d8263039a09841f084e709c6139425981bb03da11c45db83cb0726227c41a816b010a058442e802106aa22642c9803483db138c27281e5112d06ee28d8263039a138c27281ed1a2606ea0f6c51b04c6139c271860103da0144128891483db0024259835503da024e0498dce83db06b42b7856117fa095c56f41e58c02344a0f1cbfd0436301a0ddc7df150906b60d6821b049a2bc20d6cc5704ae2bea0a8c24304ae31f2074c59f03d900d601a8c7f160e090c63140e18912054420b8286818f13442f28e04816b2c3c63580c7194d02c658780ad98d602461218c8680e3095c635404f977a3c6400f8aea806b00d462c824d15e500d612b80e88013003473d8009006a013c0604035812203e409d803501c23a2a027c11f001302d400680ad0c42003405681150442394c004848d043a3014058804f03f202642a781ad1dca06ec37a86fd19b6192c36e807112a6294452787eb0b1e155c3d5813d09c233540f2857505ee0dd40aa851314222c6c0c782a10aa501c6038863712a906ee2468221043a3b9437d86fd0d5e192c34c81bb12a60d0c4aa41bb809e01c45288a4f0b1e1eac7ce82f7018203dc50841a39cf60032056c0b10e2a02b438e80fc815b003438a82211ca6002405680b103f2068c2898737079606b414e8263039a293a0d6c221043a03aa0cfc2710bf506465cd8109188905065fc8c0b04ae2b6a081c1d70b9d01260e28140801f003c06080131b82012439b8d190e360cd407fc7e90752110207ac1d71831012600980c109221e646e087150092003c07f82b3020203d43ac40ff802603046e0871509221e64024800f01ea075c3ac81010b0a310a024c1b70025003e06080131cf603040098491009211dc20e80ff001e1d6431084a90e2a3cbc081833704fe10dc21a8059026e09b411182a103220a1411b4103818203d439b871b079e0a841d48fba81eb075c64281c50b3a23d2040cb0b0486320a024c0c1002611d469e84750b420e4c07f8491059606b408180df0f0214fc1d580590e3603f2009c0810182003401e819f000e01247d2810107260ec41e480f500260f5207ac419092a12342c8828f1cae032421e40498102003401e819f000e04041d8804900272d4c7be80128093110c2c7848d07aa012473e40e7801a00f2040c1bb074e0304080808103c620aa040c8ef074e020445f82df018203b40498009122a234c229820308dd02061d380c10eee23f4102882b080e0874040804f122a188407a80e6840b0e9c06081e38eee048c47e41bb800e06a647e8735018239ec1d340e784c6075c1018c0c8027127c10980130981030e1058f0280271cc401e4007801e0ee40038212801f181482180c0800f003c301800f001a00f41f980070ea20e9c0ec800b007a130410585350daa01ac35f85550ebe1bf40ca864b018607dc0dc8b53076206ec05f81a9051e0f52003c00d007a030424f801309821cc400383a68027030439182e7001a0e9c00983d5012e3d043474013807a0fcc24f8205091a155c1718cd50a5e12840608ceb0dea1bec69a86af1fb20c841c6822d0885003e00980c101ce37ec0074013838a078c07382630026181420841e3838a0d4c647400f837a003a0d0c3ab0869062e0ce854705de16c4148417195b6058e1218bf882b330640a4cbf9043e300a09ccb37103a082c458411196aa2d1410f8b48817b319464082431611017e02f80bc81d32bf410d8b0681bb3c7468d40a7805a1b12014c0290222043c051809f01d100a604c80291e86029c08980a3013e2ae2053c02901ba02640fc80a70f9a04e404b8063091e11dc20d8f411e861ed421780f702d2045c663814902fe362404f8b3c8293062c39b81d0827300a406e80a703f202643e68f411e861ed4217809f0116154c5ac40dd8eae029e01480a71a720834102822e814f00a4102820b094500a60fc8029041608340448d3901f218cc05383e31a460ba407b832f03420ce2015c48f01ba0cc421e8247088100a60ac854303f203e4015819d0402097c19986211a720524025809501ee028c0b1842f00523edc6d383950a9206cc0e8848f0fba022c2538b20805310bc199814903f217ec2ff8dbb005237dc09c802d0706129c23b857f0836022c103415983f203e4015819d0402097c0a4804b01ee02640b181591e3a346c2e080d3031a160c2be811102e21d0c0f1840d09a23f820acc02b085e07e407c819d0402097c0a48d39009603dc04c85ff1b7634a46d0818d02221cdc68c870308823f842068269011708343c3402b84be1d5c02580f9014e022c3108353092212a404f80a315722bdc01583bd038a) (q (ReplayFast.packedGroup 6 0x10bc44b811f018203e402280850d3d01de03b885b038e020403c404581d2225c0408039008a21e2042c281112100e601e8e59010220dc07c80f710d61a7c17386051d7e00e470d885b051215ec4484081807a03e407b886b0d3e020443c86051d7e386c42d85df1121020644b80f710d60bcc149866e80ef01dc14b8897023e19bc060828b01ee21aa03bc2f300e321ac07b807880cb00b405d403f80ca205401f80f902a50196032811f1065019601e8065010e2102032c03f02a601c441d803d020203e41718831102a0a540328e1480e3178c01e403f807e20cc03b882f05ca111c01e86051ad607cc0cf405f802a1c6a01fc05f01022104038882f01ee20c414985b5050220ec01f86fb0c2640ac081403f807a020442080f710620a0441d85a700e220bc0728ce91dca162c67184410c4209fc0eb8715007e20e2040c071038e20ba038c071052e2102038c077106601c4675883100fb1bd43328e6a80ef00f403b884119d61bec35783210bc620ea03bc087007901c607b805f823e205202ec4df14f5013e035803c8087302410f8bfe801b03dc021800d007a047408080f7000d00fe0e28c84807731cc0a68b1680731814186401180220c7201bc04b04bd00d624780590fce2c7a011cc9518d6086c643401980320dfc00fc4ff003b005428e401980aa0de46358ca7043e321a00ac023002a139c28d801f1a8a05d4271807702de00fc00c801d017a17dc2b1814116090076011801509ca139c28d801f1a8a05d401a804f0b8a007200fc51b09660d540278023002a138c01b8c3f09ca328c2748bbd09ce317c00f8ded0c72190c5ea851b00ee31ec0c2803b1a02302c0ef8038806f00dc00a851b09660d5401184e70a36302c0c28150806f00642748023002a2ef402784e709c6139428d84b309a607e40d7818906aa00dc31c864300be026402e807103b200a411d407183f206bc01b86390c8601c202ec4b306aa373c2fb81d900ba2f345ec85c517b5017e26984e509c6139c011804f002a13a45de81f9035e00dc31e865d0c72190c259851b06aa00642b1805f192d01c62b18c7d1a022f5a02fcdcf0bee0764107805d05fa2f3202ecd01190230dc2e28c7e806f00dc09f9047186500e60ec8dcf19410066011801509ce146c00c81751a8a00e201fc07d17ed00e60408c668033005402780230a36006201bc01f1de203546f68c13035e328a00ecc33186e090c572401989d22ef427384e50966134c6338bdd1882007c0a186390c8617f46e781d91a020d546414015896a00e402f801d006e146c00c84e709c6005401e40398032061427484e30362146c01b840d003a00f427384e309ca1fa400c81850fda013c41d877710660e6c11c82fd0fb1005620684910042017400a40378166006628d80371a8a05bc00e804f09d2139c27184e5003200dc0fa8dce803300fc03880ad0032158c01c8c88807f2b6c5878563162100de1bb84b3009e146c3de80090822103400e84e909ce139401b84b3009e146c3de800909d2139c27184e5007d00de00c8039006e2f4200cc0ef02b6042c00c8bb504862ee200cc0190c7637b201fc49100ba2bb407780b7007e056a038c1631805007600e851b013210442068491072e013c27484e709c6139425984d306aa0174055808b01de056c03880b7156e05bc0428acd15ee2b6c5888131048206bc83a851f028a18e42c684f6810b028c04240b797a2090c568408b803a06140ba808b179102ae00e84e701562bb45e780a302de2fe2055c01d09ce06140ba808b178d007628d804f09ce139425980ed016e05741aa801d01de061460f401d89c6139c04c840d0822124402e84b306aa05541cb84e909ca134c00e8185175a2fa404b81d903ca0e6c07f82650f0e0a4c5fc8c030f7e00ec055401d89ce026420884b306aa138c206849100ba13a40ad801d15da00fe5668af7003e37b431c86431a02076404b401d81321044206839709d2139c27184e5096a00fc01b809b003a2d145da805f1bda419431c864304de31c407f81f0803b12cc1aa84e904862ee45a48ded0c7e1a2400e83a91721057628d80990822181405b405d80c601741e740b78a3602da0adcae7186a090c61c414d8486323a077cc6f1916090c58940ed82aa022a05bc0990822410c206408b8132146c02784e903f2062427184e7081a10442488029088a02dc27280ed0f32079409c805901fe06c40a6808b037e2e7a076c51b0822103424884e3096a1fb47f0807b00be0052027c04f06ee03b4273815b18a503b6273818702b62bb40ad84e709c631ac27384e901da056c0ae8bb50032158c26d8c6d0c72190c077415d82e62f3a0adc51b02b6090c0768173030e13a4271807117a22ee483a80370c72190c5718c89191e373c2fb81d902ba32320adc18715ee05cc0c3816102b62b420b0c63901da061c27484e302c241d45874161830e2b320adc0ed0076190c68081df03b2061c6e78b10809f13a4011818709ce013c5de80ed02e6138c28d8aff02a22f4c64a84db0c72190c5718ddf192d054662d8aff048631da03bc07718bd05060a88c6081df34040ec8dce81db060c0c3851b09ce37a404840ab803e0cac342868b0c86183c0ad8143179609145b6409182e2300a042c243180501f656c8243180101de63d8243160501c60488b0e8047) (ReplayFast.packedGroup 6 0xcc03a8011018e0582021c085003e056c0048081010a010c0fa818d1a9e0032021c15b00120204042800d1a9e3cd40a14019810a006400f80430102013c042801d0031010e00c83770032021404080930676010c05880510066061c05880b5188e158c62240b5821202d42b18ddb173902d66ed819080870064042808101260cec0048091030e01445f4803300a200240848ddb16e1006602180190012056c2854043810a0204049833b0166003200cc0850102004465780850102024c19d80090032004402780b5024e010c2b3815c816b02041248ddc803302140b18149003202d20a4c56d010a00240ad814882c70024285415d98ea087c64840938966024c2fe8081010a0024008801d0a15056e0428dde828706340c9827d1a85049e042835481b702646a840b18162158c644814318d9031e2aa850a808f021406d40118112004400e80a50fa900460ad868d018e011c008815d06ae049a0aec0470819056e02380ed881a0282063c047018e10340774047818e013c0ad815d008e03b20aec35501dd031e6a7901b0dca0574002816302ce00240ad888504fa031c06d8fa682cf10340b1416598322b6c1278c0282c7028480d415d9c061ec40f5413f8f9a088c0ac40d3827e30e2063c06b09a2031c81d404781660024027815b008e00041aa80db001a3bb42688e0309da096421980d3031a09f40ae416183ba2e720aecf770565049e0938c9b0b86324a0adc04f003905466af833b067a12cc1aa80fc829b02643f3414182a20504576821b15ed050e1218b1082830544126825718a504fe621821f186904f602d80e6826b028420c840d017f0eac05f41318ae215bc653412197222e2c10f8b988237046c01c83f3149d046e1fd83e710f5045600e803d0a05042e20c80e881ff02640d240f19806302c10d8bf881df03bc62d8c53049631a2077c0ef18ee087c64940ef8436095464240ed814a153a000d065000100d601a8000805700ac00040e997760002073c79900010376314800081b305dc00040cb8196000206bc1150001014e029800081ab059400040cd87a60002061cd9d000102fe3ba8000817b188400040b7863e0002056d04f000102ae75f8000815336c400040a59cb20002051cdc1000102862d38000810f021c0004099891e0002045c601000102263028000810b10240004081880e000203ec403000101de257800080eb12ac000406f89520002035c4a700010196249800080b71244000404f84921f52023c5230f11010600f85fe806706dc0004013820e2c3a008c261039a00e2006c38702f9002e004804700c900060738001001a04740de86030025000607b804f0002003469c804100160044147804f037a003469c8041042e002c1838305000208d404c803300d63a5c07982d11e860c2c2ab8b42809f08a40064041801a06f4301800d005200040de8099006601ac020844b05a20a3c1f980f90ed616d407c82b119f62f9c5968bf10592103c1dd83af1e863edc78e850f03650106035800d0052000411a848d0d7e14d437e86ff0c96185c0dc84b9047e09140204033801a06f469c800101320cbc19c832d051e03e43b585b5094208f2008c44b1d2e0ce2006c123001a0224117400d824602a40de8609001a00cc24b812300220bbc22882f70002089c11a811d07f2059c01483f30aae03cc02785770a5e17d42c08ffd032a079c162865908da119c711404f801a048c04c80f1037a114417b8001044e1b5c3328099024212c43b5403382461144000842d0bbe048420040018246047404c804f000200cc1fc4001823a016c00085d90025016e02780010bb2026469c806f00b6076474b8f3700ee14bc03a86fd19d2162c0ab81fd1b523fd418d40758c2a013c69c805b00023a5c0de809901f21dac2ec80750dea33a41968557014240ac0fe831a80eb195c0278d3900b6000474b800d06720bdc0de809901f21dac0ec82e300520b942e9866504320b3411285b504f219c40f080751f3e0cb203acd3900e901de0278d3900b6000474b800d06720bdc0de809901f21dac0ec82e300520b942e98ee50dea1bf466d86650dba086416682250b6a09e433881e10aee01d61f9832c80b7002c319404f80021764091811d037a0f041ea80291a720f8c03a8e970d7e01ac07c826700161bf43af864b0dba06540e581b907e6030c09e829d0aaa097c28981f7009602fc0c94001824604740de809900fa07241f88077074e0b940148d3901f218cc197804f0ed6002c16f81d905ee065c10c82cd044a16d4000902b00be075c02d8ab10c19016e69c86330016072402d832e800318cc00581d904d605a417b8d3903920cbc07c82ad084e000402dc65306320b42000c487032e0bdc16f826b0c5a192406c860d02363a4c331846d0baa175c06680d70a622a9c02d800080fb048c0de81c3078101de006844a80e303dc50a80f914c216d40388a59038a1c5464680dd03ae3212038c42d0c422944038887d14b239640f48a6480e32964216800901b618843b1805314a20294033819914c9017610681c0808b31bc645821f195500f600a8d1a807301c442d8039018200f40228879010e225c14d859100b901c601e8045026a21e201cc045007221e2022c071007a01dc41b842f112e011442d811f018203e434f807d19d5011601e8077106e))) (q (q (ReplayFast.packedGroup 6 0x54015401180120a4c14c80f710a9003603c8003817a000c006800501f20024038400d80b601bc0048003066e004401682f900b60eac01f820908ee107438a813700be088c0b2805100b100161a9805f0009000e02f8009005a004400f8353004e00bc02d80fd001a0eac23b80c5084212dc1a08003007e17fc1048de302c900be02d81f1007a00ba013c01f06a6009c0f88037007a001201bc05b0165009e004801f06a601040028351004e01d402c401f8012004438a801f01f201647c28027006e1f4c01d80d5046100ee004802d002200fc10481590bf606046e28236806f00240168011007e082417c803d0b7e05640d5818101a5007e38a805b003e00f422a802f805e03f200fc009005a004401f820905f217fc00f8fd502c90046008803706b217fa01bc011017a377a008c0bd00be002401b80bd00b600ec27a8049002203f2024c05b017a00dc01d80270682002402c806f0276097c6e780528077002401d802d05f202f400280d301f204040d5403b801200b417c80bd00be008c01d8005001a03e408080d904761c44159403b801202f401b802300b602b4008c3ab002211dc0f885ff03de373c2f68340806f02f402f8009006e02f4047815300760d4c002805b00de0ed41db80dd03423bfc0eb8035009232aa03ac113046d00ee05e8037011e016c03782cb000a10cc6f74037806e02f401e805b00ea1f0c19a8357010100de05e8037007a016c71980b5000900de05e803b007a00da01dc0bd1c6602dc06d83350f8500de0048023017a016c03a85f70a5a00ec01b800d066a04d41d58b3b1e5d00de004814d006e001201dc05b004601d42fb852d005a16bc05e84dd05aa02ac03d80f9021e044c01d807f001200d40a9407f801200b417c86f903ae2cfa03dc009005a003419a83b503422cec285811703f20a2412f87c905fe19f4309810280e7002416a8e6f108900b601681010012054c09e887b017a00d60eb803480931e8444f402d827a00b2017cdef001900b6004886700e6207414a802f005a07ec04581c710ae0acc03f80cf170900b6004802f02a6219c2da8073103a0a54016887d10f6028c02486ef020500b614a802c805f02f4004807303ae06ac05281fb005e166443e407381f2002405e81d710f6054c01ac1c50596017c642402f801200d409a802e80e3053401740658fba024202ac2e30545005600a814a809f031c038404b81124052023c0990875011615d825280770264066402d821a0ad470a4019814a004e0048a57020a03e407b8007142216d400c8a511ba2163c00986fb03ae3e8200cc00901ee284408280f9000e16d452b80ab013a277a009c00901ee284408280f9000e16d452b82e3024a04cc0648289198d00461da87da801700b420f400983460064061801100aa0114032803b01820064004800b01760b2c1d488110a9e004c04981071735004e02280650a9e00ec060809300262b22022c01900dd002e00c80a90022035c0d1800b0f4d001e3ac80c7000d00de0138058804315fc2788477086e03ea002c005009e003402581f901de0064090802101ee001c09c80c115a601cc7c2818b03ae0444642809f001e0112010c04b001a03bc00c81b5018e04640888021006e04ec03d87cc800b013c006804b03f203bc00c81050172034c7c280590222001404f8add024200340828f850172034c0bd82a1054a011c042844101d202942758246809703bc0ac800d0302034c025800d021e0064222404b81de00640578759001a05640eb8b99190a31a410a821101be2efc6f586390c8605b45ef815f04d606d4025811916aa03cc20f40df82f2003203dc07b081902be0068159018e001c0c080d3015e02e60848120815f056407780b9001902a61c1814080a3015c02840538bfe17f40f880630001014607a805700bd00ee00c806f00b6014406f81cf01ce37e4008800900a603f41e180a906e600ec05740e78032028206fc019014203e400c80110012014c02881a318f21f7206ac08b01a9036e02d807481ab00f400f85f88197075c65640c7818e022480040c781ee03e410b80d4808b0d142a986f1008902fe04c80e6815740ac05540b19426286c0f48a10815702fc05880ab066e00440728ce7055e02841d583b7076a10dc7b78eff02f218cc12f87cd1832076c60f40bf855e02ac05880e5013233940bf8265016b10cc059c0bf00dd02ae02f8ce701ca042c058835300220e5c2118235009602ac12f813f034e051c0eb8bbf028a31a2058c01101d902a600480cb002100be20c8115005d024e08f80ea810b074404240918282066c07e4085836200fa040c10b009f00441cd800c808f0f1409487ac8087048c47a402f839e01f408580430832026423b83ad021602dc0068d4506aa118405485ad005e0404159818e8087106404c80df0996193c23b403b855236ea019c0190819004600881a3003202840a8402380b601ba008c01900ee00cc00481a3002200ec07880230ade007c523403b8c8200ce00c80ef001200cc6058c931bbe00ea019c019006601dc0d18011026100ee2b38c968067002460c825517f100660598081010a002402180330032024401d80110161006600c8081010a049c1a984bd0f12036a019c043001200cc27384ed0a1500ce0408085025e017c0408043003202640428009008e) (ReplayFast.packedGroup 5 0x32a00ac0f7000d003e0148007802e0016052802300fa001c07c805f000a0edc00781d716aa00b4586400f804601f402d80f9000a0eac01083b700be044c0878b3d03ae41ca003c015001e00d400a801b008206a4011807d03ae163c018900d003a33a437d86fd0c261b742e885cb051216bc00a802300fa075c1f085ff0aaa001c2bc827703f20092020c035002a0102018c02300fa075c02f8caa801700240378057017a02642ff8d0701e603f405487a7001600c401b8183198d002602f80088083007c47b4035802a031c09e80c0800f00d4003400980820a7a003c009000d000e05880028087002405340298052000a020c261000500fe0968002804b0024012403d801217b201dc0090eb100e60048fd4806f0f1c001402f80da000a016c09b0005009e0048096803f048c001401b8086000a00bc0c1002b04740014001809a1edc1c081f1000100463688cc90f11003602f81648007000c05f804b0012000c0438089018e01a2001c009001a000c01c887b071e02940fd85d3091200440a984a1002a030400f801b00aa19d4419887d082a0024001809908ee1b443c480631f6e005c04b401f8012000c01c800d03f61bd482b40158012003443d801102a612840018039014a07ec24485d3071e046c171905708ba04ac37a832310fa19d420a80e90192039442b88d501ee219a008c009000600e400680a503f6122443d838f0236117400a801110ae23540808866802b0024191800d0192042c43e80d100290046004800d0022005607c881c8023002400680a503f6000c01c887b003620cc175819900ce0e3c08d845d0646004404c8419016e042c0e9825d01fe0752008c009001a02940fd80030072415c37d86af0dea34d443d819900ce006c419848910fa0a34068842b08c61c44041400d801a00240018039091603dc00882bf05e61f2407c825f02a60294436801f011a0e3c01a84a101c60cc437a8675082a03a2008c009000600e424580f7002a029407c8875011a054c29987010d02007c05580a1002219bc27c8073007e07e412f8095033a08040138032803f002407b8003011a1bec357803910ea0b54437832101c2049442a80c909990056004829305aa029407c81530b6a005400f88650d82177c3348665114a19f43738efb0206214c165825f012a009e199802a803f002400a80f902a616d4052829305aa150c429801f062e189a00fc0090526214c02e80450aae227a00ac00901f2054c2da8293000600e424585330fa219bc27c82810dea1bec01f81f904061994309827304ea39ac081822502aa005468180ab1099005600480a51086217c12f809500ae)) (q (ReplayFast.packedGroup 4 0x8a006c015000e0004055800b01e63aa47db8007003a150c788400b8002006c2fd4001800e001400780a5000217fc00580171a0e004c02b800d04563b6465a801116b637346104011873e00b4576400d800e015c1c38043162a00b45ad4001800a000401980088003001c00a8005001a029478e8da700ae00042898501030617040f585830192006400f8010803b001c002801c803302841bd804680230014003803500760064052804f0f0e120c16c8d168003001400a80351f6e029478e85491b4e00842fb8001003e1e1c65c8cb30abe32aa000c007000a015c141802101420f84165801100020e1c09d825f0646018416682cf006a029401d8013003e00bc24583a514be26a425087ff007d004e0028035000e029400f8012801b005400380051f6e029478e8549004217dc0068099002206cc280850a801b001c007800500a2003438a814e801b001c0078021001a01442fb8023800a0b2c01e802700a61e9a006c015000e003c00280511f6e3c74052825f012a0b2c008800d000200ac28081b300d6019401b4021802a17ec7db8f111f7e003c611401d80d6004423b401b802a001400380a50156006c03580090016015c33182cb02ae1e9a00dc007000a003c01a80ab01e6004423b8ea9084217fc61084b71be21d2c01c401780be) (ReplayFast.packedGroup 1 0x407c8006800300d400a8005000200ec2da80a5003e000a000c007000202ac005800d001201dc02b85f70a86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24865 : (runProg 6 (evenMask 217) (s24865,get4 s24865 0) p24865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h44 h56 h60 h64 h78 h79 h80 h84 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s24865 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4655,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1209,(R Z5627 u103 103),Z1209,Z1209⟩,⟨(R u56 Z2050 56),Z7652,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u127 Z3293 127)⟩,⟨⟨Z289,Z4854,Z289,Z289⟩,⟨(R u75 Z1400 75),Z5781,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7774,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3619⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z5014,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨Z1643,Z6857,Z1643,Z1643⟩,(R u113 Z2603 113),Z3879⟩,⟨⟨(R u84 Z1032 84),Z5511,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1865 u108 108),Z7245,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2928 113),Z4374⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4742,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1244 84),Z5665,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2133,(R (R Z7671 u44 44) u108 108),Z2133,Z2133⟩,Z3353⟩,⟨⟨(R u16 Z368 16),Z4883,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u84 Z1441 84),Z5983,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2393 45),Z7808,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3682⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z5419,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6882 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2708 113),(R Z4019 u103 103)⟩,⟨⟨(R u93 Z1077 93),(R Z5534 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,(R (R Z7276 u44 44) u108 108),Z1945,Z1945⟩,Z2992,Z4442⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4811,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1322,Z5700,Z1322,Z1322⟩,⟨(R Z2186 u108 108),(R Z7711 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3496⟩,⟨⟨(R u65 Z440 65),Z4966,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z6754,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),(R Z7841 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3738⟩,⟨⟨(R Z906 u20 20),Z5441,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1762,Z6987,Z1762,Z1762⟩,Z2777,Z4074⟩,⟨⟨Z1125,(R Z5561 u103 103),Z1125,Z1125⟩,⟨Z1968,(R (R Z7547 u44 44) u108 108),Z1968,Z1968⟩,(R Z3049 u124 124),(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4832,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1355,Z5732,Z1355,Z1355⟩,⟨(R u45 Z2300 45),Z7744,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3566⟩,⟨⟨Z499,Z4986,Z499,Z499⟩,⟨(R u29 Z1509 29),Z6826,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2532 49),Z3831⟩,⟨⟨(R u84 Z967 84),Z5468,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1822,Z7028,Z1822,Z1822⟩,(R u56 Z2843 56),Z4104⟩,⟨⟨Z1161,(R Z5600 u103 103),Z1161,Z1161⟩,⟨Z2030,Z7623,Z2030,Z2030⟩,(R Z3182 u64 64),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 Z1216 56),Z5638,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2074,(R Z7659 u64 64),Z2074,Z2074⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z296,Z4862,Z296,Z296⟩,⟨Z1413,Z5800,Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R (R Z7778 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3639⟩,⟨⟨(R u16 Z577 16),Z5022,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1653 u80 80) u95 95),Z6861,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,(R u113 Z2613 113),Z3990⟩,⟨⟨(R u84 Z1036 84),Z5516,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1869 u108 108),Z7249,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2942 u125 125),Z4399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),Z5673,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),Z7678,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3405⟩,⟨⟨(R Z376 u7 7),Z4892,(R Z376 u7 7),(R Z376 u7 7)⟩,⟨(R u84 Z1447 84),Z6455,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R Z7819 u44 44) u108 108),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,Z3688⟩,⟨⟨(R u16 Z794 16),(R Z5423 u103 103),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1736,Z6954,Z1736,Z1736⟩,(R u113 Z2720 113),Z4026⟩,⟨⟨Z1096,Z5540,Z1096,Z1096⟩,⟨Z1950,Z7290,Z1950,Z1950⟩,(R Z2996 u124 124),Z4452⟩⟩,⟨⟨⟨Z180,Z4816,Z180,Z180⟩,⟨Z1329,Z5711,Z1329,Z1329⟩,⟨(R (R Z2211 u11 11) u44 44),(R (R Z7715 u44 44) u108 108),(R (R Z2211 u11 11) u44 44),(R (R Z2211 u11 11) u44 44)⟩,Z3528⟩,⟨⟨Z459,Z4970,Z459,Z459⟩,⟨(R u93 Z1486 93),Z6759,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2517 113),Z3759⟩,⟨⟨(R u84 Z921 84),Z5447,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1773,(R (R Z7002 u44 44) u108 108),Z1773,Z1773⟩,(R Z2781 u120 120),Z4080⟩,⟨⟨Z1138,Z5570,Z1138,Z1138⟩,⟨Z1972,(R (R Z7571 u44 44) u108 108),Z1972,Z1972⟩,(R u60 Z3067 60),Z4530⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4839,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1359,Z5741,Z1359,Z1359⟩,⟨(R u45 Z2306 45),(R (R Z7748 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3575⟩,⟨⟨(R Z506 u78 78),Z4993,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1530 93),Z6839,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2552 113),Z3859⟩,⟨⟨(R Z988 u67 67),Z5476,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1830,Z7212,Z1830,Z1830⟩,(R u56 Z2850 56),Z4314⟩,⟨⟨(R Z1173 u7 7),Z5606,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2034,(R (R Z7636 u44 44) u108 108),Z2034,Z2034⟩,Z3198,(R Z4591 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1228 84),Z5654,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2081 u103 103) u120 120),Z7663,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3331⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z4869,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1419,(R Z5817 u103 103),Z1419,Z1419⟩,⟨(R u109 Z2357 109),(R Z7793 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3654⟩,⟨⟨(R u75 Z594 75),(R Z5030 u103 103),(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R Z6865 u44 44) u108 108),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,(R u113 Z2617 113),Z4000⟩,⟨⟨(R u84 Z1040 84),Z5523,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1905 109),(R (R Z7258 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2959 60),Z4415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),(R Z5680 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2162 u44 44),(R Z7686 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3455⟩,⟨⟨(R u71 Z385 71),Z4955,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u84 Z1456 84),(R (R Z6631 u44 44) u108 108),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2505 49),(R (R Z7823 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5429,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R (R Z6975 u44 44) u108 108),Z1753,Z1753⟩,(R u56 Z2747 56),Z4042⟩,⟨⟨Z1111,Z5549,Z1111,Z1111⟩,⟨Z1956,Z7517,Z1956,Z1956⟩,(R u60 Z3003 60),Z4495⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4821,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1336,Z5718,Z1336,Z1336⟩,⟨(R Z2215 u11 11),Z7733,(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3536⟩,⟨⟨(R u14 Z472 14),Z4974,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1501 29),(R (R Z6811 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2521 113),Z3764⟩,⟨⟨Z928,Z5454,Z928,Z928⟩,⟨(R Z1812 u103 103),Z7012,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2785,(R Z4090 u103 103)⟩,⟨⟨Z1144,Z5587,Z1144,Z1144⟩,⟨Z1976,(R (R Z7598 u44 44) u108 108),Z1976,Z1976⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),Z4536⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4843,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1381 u11 11),Z5759,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u109 Z2314 109),(R (R Z7752 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3589⟩,⟨⟨(R Z511 u78 78),Z5002,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1552 u78 78),Z6843,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2556 113),Z3866⟩,⟨⟨(R u84 Z1023 84),(R Z5486 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1839 u44 44),(R (R Z7231 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u56 Z2859 56),Z4327⟩,⟨⟨(R u71 Z1186 71),Z5615,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u56 Z2038 56),Z7641,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3207 u125 125),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,Z5658,Z1235,Z1235⟩,⟨(R u109 Z2110 109),(R (R Z7667 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3339⟩,⟨⟨Z353,(R Z4876 u103 103),Z353,Z353⟩,⟨(R u60 Z1426 60),(R Z5830 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2363 109),(R (R Z7800 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3675⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5040,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6874,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u84 Z2664 84),Z4008⟩,⟨⟨(R u29 Z1056 29),Z5527,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1936,(R (R Z7272 u44 44) u108 108),Z1936,Z1936⟩,Z2979,Z4432⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4805 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1311,Z5687,Z1311,Z1311⟩,⟨Z2180,(R (R Z7698 u44 44) u108 108),Z2180,Z2180⟩,Z3488⟩,⟨⟨Z398,Z4959,Z398,Z398⟩,⟨(R u29 Z1470 29),(R (R Z6724 u44 44) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2509 113),(R (R Z7827 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3721⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1758,Z6980,Z1758,Z1758⟩,Z2754,Z4064⟩,⟨⟨Z1118,Z5554,Z1118,Z1118⟩,⟨Z1964,(R (R Z7532 u44 44) u108 108),Z1964,Z1964⟩,(R u127 Z3038 127),Z4516⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4828,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1345,(R Z5725 u103 103),Z1345,Z1345⟩,⟨(R (R Z2236 u108 108) u111 111),Z7738,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3542⟩,⟨⟨(R u14 Z478 14),Z4981,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1505 29),Z6821,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2528 49),Z3827⟩,⟨⟨Z954,Z5458,Z954,Z954⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z7019 u44 44) u108 108),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u127 Z2828 127),Z4096⟩,⟨⟨Z1148,Z5593,Z1148,Z1148⟩,⟨(R Z2000 u7 7),Z7609,(R Z2000 u7 7),(R Z2000 u7 7)⟩,Z3158,Z4555⟩⟩,⟨⟨⟨Z277,Z4850,Z277,Z277⟩,⟨(R Z1386 u11 11),(R Z5766 u103 103),(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨Z2329,Z7770,Z2329,Z2329⟩,Z3614⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z5006,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨Z1606,Z6850,Z1606,Z1606⟩,(R u49 Z2588 49),Z3875⟩,⟨⟨(R u84 Z1027 84),Z5497,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1851,(R (R Z7241 u44 44) u108 108),Z1851,Z1851⟩,(R (R u56 Z2865 56) u64 64),Z4351⟩,⟨⟨Z1201,Z5620,Z1201,Z1201⟩,⟨(R u56 Z2044 56),(R (R Z7645 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z4623 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u56 Z1210 56),(R Z5630 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2067,(R (R Z7653 u44 44) u108 108),Z2067,Z2067⟩,(R u127 Z3294 127)⟩,⟨⟨Z292,Z4857,Z292,Z292⟩,⟨(R u75 Z1402 75),(R Z5791 u103 103),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u45 Z2334 45),(R Z7775 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3620⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5016,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1645,Z6858,Z1645,Z1645⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨(R u84 Z1033 84),(R Z5513 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1866 u108 108),Z7246,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2933 113),Z4378⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4743 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1251 u120 120),Z5666,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2136,(R (R (R Z7672 u44 44) u64 64) u108 108),Z2136,Z2136⟩,Z3363⟩,⟨⟨(R u16 Z370 16),Z4884,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1442,Z6055,Z1442,Z1442⟩,⟨Z2435,Z7809,Z2435,Z2435⟩,Z3683⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z5420,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1712,Z6912,Z1712,Z1712⟩,(R u113 Z2713 113),(R Z4020 u103 103)⟩,⟨⟨(R u93 Z1082 93),Z5535,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z7280,Z1946,Z1946⟩,(R Z2993 u124 124),Z4447⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4813,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1323,Z5708,Z1323,Z1323⟩,⟨Z2187,(R (R Z7712 u44 44) u108 108),Z2187,Z2187⟩,Z3498⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4967,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u29 Z1481 29),Z6755,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2514 113),(R Z7847 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩,⟨⟨(R Z907 u20 20),Z5443,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1763,Z6988,Z1763,Z1763⟩,Z2778,Z4076⟩,⟨⟨Z1127,(R Z5564 u103 103),Z1127,Z1127⟩,⟨Z1969,Z7558,Z1969,Z1969⟩,(R u60 Z3054 60),(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4833,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1356,Z5733,Z1356,Z1356⟩,⟨(R u45 Z2302 45),Z7745,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3570⟩,⟨⟨Z500,Z4989,Z500,Z500⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6828 u64 64),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2549 113),Z3832⟩,⟨⟨(R u84 Z969 84),Z5471,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1824,(R Z7030 u64 64),Z1824,Z1824⟩,(R u56 Z2844 56),Z4114⟩,⟨⟨(R Z1169 u7 7),Z5601,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z2031,Z7624,Z2031,Z2031⟩,Z3183,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4676,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 Z1217 56),Z5641,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7660 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3318⟩,⟨⟨(R Z297 u78 78),Z4863,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1414,Z5802,Z1414,Z1414⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7779 u44 44) u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3641⟩,⟨⟨(R u16 Z582 16),Z5023,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1654 u95 95),(R Z6862 u64 64),(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u113 Z2614 113),Z3991⟩,⟨⟨(R u84 Z1037 84),Z5519,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1870 u108 108),(R (R Z7250 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2946,Z4402⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4749,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),Z5674,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),Z7679,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3434⟩,⟨⟨(R u71 Z380 71),Z4896,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u84 Z1450 84),Z6463,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R Z7820 u44 44) u108 108),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,Z3707⟩,⟨⟨(R u16 Z795 16),Z5424,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1737,Z6956,Z1737,Z1737⟩,(R u113 Z2726 113),Z4030⟩,⟨⟨Z1101,Z5544,Z1101,Z1101⟩,⟨Z1951,(R Z7291 u64 64),Z1951,Z1951⟩,Z2997,Z4462⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4817,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1330,Z5712,Z1330,Z1330⟩,⟨(R (R Z2212 u11 11) u44 44),(R (R Z7716 u44 44) u108 108),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,Z3531⟩,⟨⟨(R u14 Z465 14),(R Z4971 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1493 93),Z6761,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨(R u84 Z922 84),Z5448,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1774,Z7004,Z1774,Z1774⟩,(R Z2782 u120 120),Z4084⟩,⟨⟨Z1141,Z5572,Z1141,Z1141⟩,⟨Z1973,Z7575,Z1973,Z1973⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),Z4531⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4840,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1360,Z5745,Z1360,Z1360⟩,⟨(R u45 Z2307 45),(R (R Z7749 u44 44) u108 108),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3577⟩,⟨⟨(R Z507 u78 78),(R Z4994 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1531 93),Z6840,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2553 113),Z3860⟩,⟨⟨(R u84 Z1017 84),Z5479,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R Z7214 u64 64),Z1831,Z1831⟩,(R u56 Z2852 56),Z4318⟩,⟨⟨(R Z1174 u7 7),(R Z5609 u103 103),(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z2035,Z7638,Z2035,Z2035⟩,Z3199,(R Z4592 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4704,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1229,(R Z5655 u103 103),Z1229,Z1229⟩,⟨(R Z2082 u120 120),Z7664,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3333⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z4870,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨(R u60 Z1420 60),(R Z5821 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2358 109),(R (R Z7797 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3671⟩,⟨⟨(R u75 Z599 75),(R Z5031 u103 103),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6866 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2628,Z4002⟩,⟨⟨(R u84 Z1041 84),(R Z5524 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1906 109),(R (R Z7265 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2962 60),Z4422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4802,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,(R Z5681 u103 103),Z1304,Z1304⟩,⟨Z2170,Z7689,Z2170,Z2170⟩,Z3456⟩,⟨⟨(R u71 Z386 71),Z4956,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R Z1462 u124 124),(R (R (R Z6651 u44 44) u64 64) u108 108),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2506 113),(R (R Z7824 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5431,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z6977,Z1754,Z1754⟩,(R u56 Z2748 56),Z4043⟩,⟨⟨Z1114,(R Z5551 u103 103),Z1114,Z1114⟩,⟨Z1957,Z7522,Z1957,Z1957⟩,(R u60 Z3007 60),Z4496⟩⟩,⟨⟨⟨Z185,Z4824,Z185,Z185⟩,⟨Z1341,Z5719,Z1341,Z1341⟩,⟨(R u75 Z2230 75),(R (R Z7734 u44 44) u108 108),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3538⟩,⟨⟨Z475,Z4977,Z475,Z475⟩,⟨(R u29 Z1502 29),Z6818,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2522,Z3765⟩,⟨⟨Z934,Z5455,Z934,Z934⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z7015 u64 64),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R Z2786 u120 120),(R Z4091 u103 103)⟩,⟨⟨Z1145,Z5588,Z1145,Z1145⟩,⟨Z1989,(R (R Z7605 u44 44) u108 108),Z1989,Z1989⟩,(R u45 (R u29 Z3115 29) 45),Z4546⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4844,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1383 u11 11),(R Z5761 u103 103),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u109 Z2315 109),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3591⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z5003,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨(R u29 Z1554 29),Z6845,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2557 113),Z3868⟩,⟨⟨(R u84 Z1024 84),Z5488,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1847,Z7233,Z1847,Z1847⟩,(R (R u56 Z2861 56) u64 64),Z4332⟩,⟨⟨(R u71 Z1190 71),(R Z5617 u103 103),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u56 Z2040 56),(R Z7642 u64 64),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R Z3208 u125 125),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1238 84),Z5661,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2115 109),(R (R Z7668 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3341⟩,⟨⟨(R u16 Z364 16),(R Z4877 u103 103),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u60 Z1429 60),Z5841,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2381 u78 78),(R (R Z7801 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3677⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5042,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6875,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u84 Z2670 84),Z4012⟩,⟨⟨(R u29 Z1057 29),Z5530,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1937,(R (R Z7273 u44 44) u108 108),Z1937,Z1937⟩,Z2989,Z4434⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4806,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1315,Z5691,Z1315,Z1315⟩,⟨(R Z2183 u108 108),(R (R Z7705 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3489⟩,⟨⟨(R Z405 u80 80),Z4960,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1473 29),Z6725,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),(R (R Z7830 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5436,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,(R Z6981 u64 64),Z1759,Z1759⟩,Z2768,Z4066⟩,⟨⟨Z1119,Z5557,Z1119,Z1119⟩,⟨Z1965,Z7533,Z1965,Z1965⟩,(R u127 Z3042 127),Z4518⟩⟩,⟨⟨⟨(R (R Z218 u7 7) u13 13),Z4829,(R (R Z218 u7 7) u13 13),(R (R Z218 u7 7) u13 13)⟩,⟨Z1350,(R Z5726 u103 103),Z1350,Z1350⟩,⟨(R u45 Z2297 45),(R (R Z7741 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3543⟩,⟨⟨Z488,Z4982,Z488,Z488⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6822 u44 44) u108 108),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2529 49),Z3828⟩,⟨⟨(R Z957 u20 20),Z5459,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,(R (R Z7020 u44 44) u108 108),Z1818,Z1818⟩,(R u127 Z2831 127),Z4099⟩,⟨⟨Z1149,Z5596,Z1149,Z1149⟩,⟨(R Z2001 u7 7),Z7610,(R Z2001 u7 7),(R Z2001 u7 7)⟩,(R Z3179 u64 64),Z4556⟩⟩,⟨⟨⟨Z283,(R Z4851 u103 103),Z283,Z283⟩,⟨(R u75 Z1389 75),Z5772,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u45 Z2330 45),Z7771,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3615⟩,⟨⟨(R u75 Z548 75),Z5007,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u16 Z1612 16),Z6851,(R u16 Z1612 16),(R u16 Z1612 16)⟩,(R u49 Z2590 49),Z3876⟩,⟨⟨(R u84 Z1029 84),Z5501,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1856,Z7242,Z1856,Z1856⟩,(R (R u56 Z2866 56) u64 64),Z4352⟩,⟨⟨Z1203,Z5623,Z1203,Z1203⟩,⟨(R u56 Z2046 56),Z7646,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R Z4627 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1211 56),Z5632,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2069,Z7654,Z2069,Z2069⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z294 u78 78),(R Z4860 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u75 Z1406 75),(R Z5794 u103 103),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u45 Z2335 45),(R (R Z7776 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3632⟩,⟨⟨Z565,Z5019,Z565,Z565⟩,⟨Z1647,Z6859,Z1647,Z1647⟩,(R u113 Z2605 113),Z3974⟩,⟨⟨(R u84 Z1034 84),Z5514,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1867,(R Z7247 u64 64),Z1867,Z1867⟩,(R u113 Z2934 113),Z4384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4744,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z5667,Z1254,Z1254⟩,⟨Z2156,Z7673,Z2156,Z2156⟩,Z3393⟩,⟨⟨(R u16 Z371 16),Z4887,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u84 Z1444 84),Z6403,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7816 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3684⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z5421,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1723,Z6914,Z1723,Z1723⟩,(R u113 Z2714 113),Z4023⟩,⟨⟨Z1091,Z5536,Z1091,Z1091⟩,⟨Z1947,Z7284,Z1947,Z1947⟩,(R Z2994 u124 124),Z4450⟩⟩,⟨⟨⟨Z178,Z4814,Z178,Z178⟩,⟨Z1327,(R Z5709 u103 103),Z1327,Z1327⟩,⟨(R Z2188 u108 108),(R (R Z7713 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3505⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4968,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6756,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨Z908,Z5444,Z908,Z908⟩,⟨Z1765,(R (R Z6994 u44 44) u108 108),Z1765,Z1765⟩,Z2779,Z4078⟩,⟨⟨Z1128,Z5566,Z1128,Z1128⟩,⟨Z1970,(R Z7565 u64 64),Z1970,Z1970⟩,(R u60 Z3056 60),Z4526⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4836,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1357,Z5736,Z1357,Z1357⟩,⟨(R u45 Z2303 45),Z7746,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3572⟩,⟨⟨Z501,Z4991,Z501,Z501⟩,⟨(R u93 Z1527 93),Z6831,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2550 113),Z3854⟩,⟨⟨(R u84 Z971 84),Z5474,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1825,(R Z7035 u64 64),Z1825,Z1825⟩,(R u56 Z2846 56),Z4115⟩,⟨⟨(R Z1171 u7 7),Z5602,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z2032,Z7627,Z2032,Z2032⟩,Z3195,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4687,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 Z1221 56),Z5645,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7661,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3325⟩,⟨⟨(R Z298 u78 78),Z4866,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1416,Z5805,Z1416,Z1416⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7780 u44 44) u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3642⟩,⟨⟨(R (R Z589 u11 11) u44 44),Z5024,(R (R Z589 u11 11) u44 44),(R (R Z589 u11 11) u44 44)⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z6863 u44 44) u108 108),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,(R u113 Z2615 113),Z3992⟩,⟨⟨(R u84 Z1038 84),Z5521,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1871,Z7254,Z1871,Z1871⟩,(R u60 Z2949 60),Z4403⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),Z5675,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2160 u44 44),(R Z7681 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3452⟩,⟨⟨(R u71 Z382 71),Z4952,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1451,Z6475,Z1451,Z1451⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7821 u44 44) u108 108),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3708⟩,⟨⟨(R u16 Z797 16),Z5425,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1749,Z6971,Z1749,Z1749⟩,(R Z2731 u125 125),Z4031⟩,⟨⟨Z1107,Z5545,Z1107,Z1107⟩,⟨Z1953,(R (R Z7505 u44 44) u108 108),Z1953,Z1953⟩,(R Z2998 u124 124),Z4470⟩⟩,⟨⟨⟨Z182,Z4819,Z182,Z182⟩,⟨Z1333,Z5715,Z1333,Z1333⟩,⟨(R (R Z2213 u11 11) u44 44),Z7723,(R (R Z2213 u11 11) u44 44),(R (R Z2213 u11 11) u44 44)⟩,Z3533⟩,⟨⟨(R u14 Z466 14),Z4972,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z6799 u44 44) u108 108),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,(R u113 Z2519 113),Z3762⟩,⟨⟨(R u84 Z923 84),Z5449,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1789,(R (R Z7009 u44 44) u108 108),Z1789,Z1789⟩,(R Z2783 u120 120),Z4087⟩,⟨⟨Z1142,Z5575,Z1142,Z1142⟩,⟨Z1974,Z7580,Z1974,Z1974⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4534⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z4841 u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1362,(R Z5753 u103 103),Z1362,Z1362⟩,⟨(R u45 Z2309 45),(R (R Z7750 u44 44) u108 108),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3578⟩,⟨⟨(R Z508 u78 78),Z4997,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1533 93),(R (R Z6841 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2554 113),Z3861⟩,⟨⟨(R u84 Z1021 84),(R Z5482 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1834,Z7215,Z1834,Z1834⟩,(R u56 Z2853 56),Z4322⟩,⟨⟨(R u71 Z1177 71),Z5610,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u56 Z2036 56),Z7639,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R Z3205 u125 125),Z4595⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4736,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1230,Z5656,Z1230,Z1230⟩,⟨Z2083,Z7665,Z2083,Z2083⟩,Z3335⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z4871,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨(R u60 Z1423 60),(R Z5823 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2360 109),(R (R Z7798 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3672⟩,⟨⟨Z605,(R Z5034 u103 103),Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6867 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 (R u56 Z2639 56) 60),Z4006⟩,⟨⟨Z1042,Z5525,Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z7267,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2965,Z4426⟩⟩,⟨⟨⟨Z87,Z4803,Z87,Z87⟩,⟨Z1307,(R Z5682 u103 103),Z1307,Z1307⟩,⟨Z2171,(R (R Z7690 u44 44) u108 108),Z2171,Z2171⟩,Z3458⟩,⟨⟨(R u71 Z389 71),Z4957,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u29 Z1468 29),Z6719,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5433,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z6978,Z1755,Z1755⟩,(R u56 Z2749 56),Z4044⟩,⟨⟨Z1116,Z5552,Z1116,Z1116⟩,⟨Z1962,(R (R Z7524 u44 44) u108 108),Z1962,Z1962⟩,(R u60 Z3009 60),Z4514⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4826,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1342,Z5720,Z1342,Z1342⟩,⟨(R u75 Z2231 75),Z7735,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3539⟩,⟨⟨(R u14 Z476 14),Z4979,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6819,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u49 Z2525 49),Z3773⟩,⟨⟨Z936,(R Z5456 u103 103),Z936,Z936⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z7016 u44 44) u108 108),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z2787,(R Z4092 u103 103)⟩,⟨⟨Z1146,(R Z5590 u103 103),Z1146,Z1146⟩,⟨Z1998,Z7607,Z1998,Z1998⟩,(R u45 (R u29 Z3124 29) 45),Z4547⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4847,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1384 u11 11),(R Z5762 u103 103),(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u109 Z2322 109),(R Z7765 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3594⟩,⟨⟨(R u75 Z541 75),(R Z5004 u103 103),(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u29 Z1555 29),Z6848,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2558 113),Z3873⟩,⟨⟨(R u84 Z1025 84),Z5489,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1848,Z7235,Z1848,Z1848⟩,(R (R u56 Z2862 56) u64 64),Z4334⟩,⟨⟨(R u71 Z1193 71),Z5618,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2041,Z7643,Z2041,Z2041⟩,(R Z3209 u125 125),Z4615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4740,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1239 84),Z5663,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2116 109),(R (R Z7669 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3351⟩,⟨⟨Z366,(R Z4878 u103 103),Z366,Z366⟩,⟨(R u60 Z1432 60),Z5845,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2383 45),Z7803,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3679⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z5045,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6877 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2675 u120 120) u124 124),Z4015⟩,⟨⟨(R u93 Z1070 93),Z5532,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R (R Z7274 u44 44) u108 108),Z1940,Z1940⟩,Z2990,(R Z4438 u103 103)⟩⟩,⟨⟨⟨Z141,Z4807,Z141,Z141⟩,⟨Z1316,Z5693,Z1316,Z1316⟩,⟨(R Z2184 u108 108),Z7706,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3491⟩,⟨⟨(R (R Z429 u11 11) u13 13),Z4961,(R (R Z429 u11 11) u13 13),(R (R Z429 u11 11) u13 13)⟩,⟨(R u29 Z1474 29),Z6726,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2511 113),Z7833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩,⟨⟨Z883,Z5437,Z883,Z883⟩,⟨Z1760,(R (R Z6985 u44 44) u108 108),Z1760,Z1760⟩,Z2769,Z4070⟩,⟨⟨Z1120,(R Z5559 u103 103),Z1120,Z1120⟩,⟨Z1966,(R (R Z7539 u44 44) u108 108),Z1966,Z1966⟩,(R u127 Z3043 127),Z4519⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4830 u103 103),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1353,(R Z5727 u103 103),Z1353,Z1353⟩,⟨(R u45 Z2298 45),Z7742,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3547⟩,⟨⟨Z489,(R Z4983 u103 103),Z489,Z489⟩,⟨(R u29 Z1507 29),Z6823,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2530 49),Z3829⟩,⟨⟨(R Z959 u20 20),Z5462,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1819,Z7022,Z1819,Z1819⟩,(R (R Z2836 u103 103) u120 120),Z4102⟩,⟨⟨Z1153,Z5598,Z1153,Z1153⟩,⟨(R Z2002 u7 7),(R Z7611 u64 64),(R Z2002 u7 7),(R Z2002 u7 7)⟩,(R Z3180 u64 64),(R Z4559 u103 103)⟩⟩,⟨⟨⟨Z285,Z4852,Z285,Z285⟩,⟨(R u75 Z1394 75),Z5774,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u45 Z2331 45),Z7772,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3616⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z5010,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u16 Z1623 16),Z6853,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 Z2591 49),Z3877⟩,⟨⟨(R u84 Z1030 84),Z5509,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1860,Z7243,Z1860,Z1860⟩,(R u113 Z2921 113),Z4362⟩,⟨⟨Z1204,(R Z5625 u103 103),Z1204,Z1204⟩,⟨(R u56 Z2047 56),Z7648,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R Z4631 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4667,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1215,Z5633,Z1215,Z1215⟩,⟨Z2071,Z7656,Z2071,Z2071⟩,Z3306⟩,⟨⟨(R Z295 u78 78),Z4861,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1408 u95 95),Z5796,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7777 u44 44) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3633⟩,⟨⟨(R u16 Z576 16),(R Z5021 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1650,Z6860,Z1650,Z1650⟩,(R u113 Z2612 113),Z3976⟩,⟨⟨(R u84 Z1035 84),Z5515,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1868 u108 108),Z7248,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2939 113),(R Z4391 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z5670,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u44 44),Z7674,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3395⟩,⟨⟨(R u16 Z373 16),Z4889,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1445,Z6443,Z1445,Z1445⟩,⟨Z2475,(R (R Z7818 u44 44) u108 108),Z2475,Z2475⟩,Z3686⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z5422,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1735,(R (R Z6952 u44 44) u108 108),Z1735,Z1735⟩,(R u113 Z2719 113),Z4024⟩,⟨⟨Z1095,Z5537,Z1095,Z1095⟩,⟨Z1948,(R Z7286 u64 64),Z1948,Z1948⟩,(R Z2995 u124 124),Z4451⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4815,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1328,Z5710,Z1328,Z1328⟩,⟨Z2189,(R (R Z7714 u44 44) u108 108),Z2189,Z2189⟩,Z3527⟩,⟨⟨(R u65 Z452 65),Z4969,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),(R (R Z6757 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2516 113),Z3758⟩,⟨⟨(R u84 Z920 84),Z5445,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1770,Z6996,Z1770,Z1770⟩,Z2780,Z4079⟩,⟨⟨Z1134,Z5567,Z1134,Z1134⟩,⟨Z1971,Z7568,Z1971,Z1971⟩,(R u60 Z3061 60),Z4527⟩⟩,⟨⟨⟨Z247,Z4838,Z247,Z247⟩,⟨Z1358,Z5738,Z1358,Z1358⟩,⟨(R u45 Z2304 45),(R Z7747 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3574⟩,⟨⟨Z505,Z4992,Z505,Z505⟩,⟨(R u93 Z1528 93),(R (R Z6832 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2551 113),Z3858⟩,⟨⟨Z980,Z5475,Z980,Z980⟩,⟨Z1828,Z7210,Z1828,Z1828⟩,(R u56 Z2847 56),Z4116⟩,⟨⟨(R Z1172 u7 7),Z5603,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u56 Z2033 56),Z7635,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3196,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4702,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1222 u20 20),Z5653,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7662,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3328⟩,⟨⟨(R Z299 u78 78),(R Z4868 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u60 Z1417 60),Z5809,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2356 109),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3649⟩,⟨⟨(R u75 Z593 75),Z5027,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R Z6864 u44 44) u108 108),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,(R u113 Z2616 113),Z3998⟩,⟨⟨(R u84 Z1039 84),Z5522,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 Z1873 45),Z7257,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 Z2958 60),Z4404⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),Z5678,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z7685,Z2161,Z2161⟩,Z3454⟩,⟨⟨(R u71 Z383 71),Z4953,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u84 Z1453 84),Z6479,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z7822 u44 44) u64 64) u108 108),(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩,Z3710⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z5426,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨Z1751,Z6974,Z1751,Z1751⟩,Z2734,Z4032⟩,⟨⟨Z1108,Z5546,Z1108,Z1108⟩,⟨Z1954,Z7509,Z1954,Z1954⟩,Z2999,Z4494⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4820,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1335,(R Z5717 u103 103),Z1335,Z1335⟩,⟨(R (R Z2214 u11 11) u44 44),(R Z7731 u64 64),(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,Z3534⟩,⟨⟨(R u14 Z471 14),Z4973,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1500,(R Z6805 u64 64),Z1500,Z1500⟩,(R u113 Z2520 113),Z3763⟩,⟨⟨Z926,Z5452,Z926,Z926⟩,⟨Z1799,Z7011,Z1799,Z1799⟩,(R Z2784 u120 120),Z4088⟩,⟨⟨Z1143,Z5579,Z1143,Z1143⟩,⟨Z1975,(R (R Z7590 u44 44) u108 108),Z1975,Z1975⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),Z4535⟩⟩,⟨⟨⟨Z263,Z4842,Z263,Z263⟩,⟨Z1369,Z5754,Z1369,Z1369⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7751 u44 44) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3579⟩,⟨⟨(R Z510 u78 78),Z5000,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1535 93),Z6842,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2555 113),Z3863⟩,⟨⟨(R u84 Z1022 84),(R Z5483 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1837,Z7224,Z1837,Z1837⟩,(R u56 Z2856 56),Z4326⟩,⟨⟨(R u71 Z1184 71),Z5612,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2037,Z7640,Z2037,Z2037⟩,(R Z3206 u125 125),Z4599⟩⟩⟩,⟨⟨⟨⟨Z35,Z4737,Z35,Z35⟩,⟨(R u84 Z1232 84),Z5657,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2084 45),(R Z7666 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3337⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z4874,(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨Z1425,(R Z5826 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2361 109),(R (R Z7799 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3674⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5037,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u60 (R u56 Z2645 56) 60),Z4007⟩,⟨⟨(R u29 Z1044 29),Z5526,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z7271 u64 64),Z1924,Z1924⟩,Z2978,Z4430⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4804,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1309,(R Z5685 u103 103),Z1309,Z1309⟩,⟨Z2179,Z7697,Z2179,Z2179⟩,Z3471⟩,⟨⟨Z392,(R Z4958 u103 103),Z392,Z392⟩,⟨(R u29 Z1469 29),Z6723,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5434,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z6979,Z1756,Z1756⟩,(R u56 Z2750 56),Z4062⟩,⟨⟨Z1117,Z5553,Z1117,Z1117⟩,⟨Z1963,Z7525,Z1963,Z1963⟩,(R u127 Z3037 127),Z4515⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4827,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1343,Z5723,Z1343,Z1343⟩,⟨(R u75 Z2235 75),Z7736,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3540⟩,⟨⟨(R u14 Z477 14),Z4980,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1504 29),Z6820,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2526 49),Z3826⟩,⟨⟨Z953,Z5457,Z953,Z953⟩,⟨(R Z1815 u67 67),(R (R Z7017 u44 44) u108 108),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u56 Z2797 56),Z4094⟩,⟨⟨Z1147,Z5592,Z1147,Z1147⟩,⟨(R Z1999 u7 7),Z7608,(R Z1999 u7 7),(R Z1999 u7 7)⟩,(R u45 (R u29 Z3125 29) 45),Z4548⟩⟩,⟨⟨⟨Z276,Z4849,Z276,Z276⟩,⟨(R Z1385 u11 11),(R Z5763 u103 103),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R Z7769 u44 44) u108 108),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3596⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z5005,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R u29 Z1564 29),(R (R Z6849 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2587 49),Z3874⟩,⟨⟨(R u84 Z1026 84),Z5494,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1850,(R Z7237 u64 64),Z1850,Z1850⟩,(R (R u56 Z2864 56) u64 64),Z4336⟩,⟨⟨(R Z1196 u95 95),Z5619,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u56 Z2042 56),Z7644,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 Z3242 127),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1241,(R Z5664 u103 103),Z1241,Z1241⟩,⟨(R u109 Z2121 109),(R (R Z7670 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3352⟩,⟨⟨(R u16 Z367 16),(R Z4881 u103 103),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1440,Z5855,Z1440,Z1440⟩,⟨(R u45 Z2384 45),Z7804,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3680⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z5049,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6881,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2682 49),Z4016⟩,⟨⟨(R u93 Z1076 93),Z5533,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z7275 u44 44) u108 108),Z1943,Z1943⟩,Z2991,(R Z4439 u103 103)⟩⟩,⟨⟨⟨Z154,Z4808,Z154,Z154⟩,⟨Z1321,Z5696,Z1321,Z1321⟩,⟨(R Z2185 u108 108),Z7707,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3495⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4964,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u29 Z1476 29),(R Z6730 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2512 113),Z7834,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩,⟨⟨(R Z905 u20 20),Z5438,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1761,Z6986,Z1761,Z1761⟩,Z2770,Z4072⟩,⟨⟨Z1121,(R Z5560 u103 103),Z1121,Z1121⟩,⟨Z1967,(R (R Z7546 u44 44) u108 108),Z1967,Z1967⟩,(R u127 Z3044 127),Z4520⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,(R Z5730 u103 103),Z1354,Z1354⟩,⟨(R u45 Z2299 45),Z7743,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3564⟩,⟨⟨Z495,Z4984,Z495,Z495⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6825,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2531 49),Z3830⟩,⟨⟨(R Z960 u20 20),Z5466,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,Z7027,Z1821,Z1821⟩,(R u56 Z2841 56),Z4103⟩,⟨⟨Z1155,Z5599,Z1155,Z1155⟩,⟨(R Z2003 u7 7),(R (R Z7612 u44 44) u108 108),(R Z2003 u7 7),(R Z2003 u7 7)⟩,(R Z3181 u64 64),(R Z4560 u103 103)⟩⟩,⟨⟨⟨Z286,Z4853,Z286,Z286⟩,⟨(R u75 Z1396 75),Z5777,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u45 Z2332 45),Z7773,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3617⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z5013 u103 103),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨(R Z1628 u64 64),(R (R Z6856 u44 44) u108 108),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2602 113),Z3878⟩,⟨⟨(R u84 Z1031 84),Z5510,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,Z7244,Z1863,Z1863⟩,(R u113 Z2927 113),Z4364⟩,⟨⟨(R u56 Z1205 56),(R Z5626 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2049 56),(R Z7651 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z4643 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24865 ok24865)
